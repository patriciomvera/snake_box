import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s37738 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 103363622961166) (lf 90117)) (node (lf 55528894275619) (lf 6040485893) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 9150512901047276126260) (lf 13624729795) (lf 13624729795)) (node (lf 59930430971941) (lf 1022413881831981068) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1138699) (lf 3440987) (lf 127553281785876) (lf 1138699)) (node (lf 12685025421) (lf 138547391594596) (lf 12685025421) (lf 12685025421)) (node (lf 13893214411) (lf 1135009369000984634) (lf 13893214411) (lf 13893214411)) (node (lf 2056431) (lf 1130507970409906202) (lf 2056431) (lf 2056431))) (node (node (lf 3422773267) (lf 98959536390151) (lf 127553684439066) (lf 3422773267)) (node (lf 12550824083) (lf 963882476215304220) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461164236816) (lf 9298122896727891165262) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958547) (lf 15235252284) (lf 958547) (lf 958547))) (node (node (lf 102264984453258) (lf 1008905281503756340) (lf 990895284463042616) (lf 102264984453258)) (node (lf 105016045559979) (lf 7600896323561772761134) (lf 105016045559979) (lf 105016045559979)) (node (lf 103972048137830297449857048) (lf 1135024762163773526) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2089211) (lf 87970325725196) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1204359) (lf 3522869) (lf 82473304375316) (lf 1204359)) (node (lf 127005338443943) (lf 117656804606038) (lf 127005338443943) (lf 127005338443943)) (node (lf 112163609419908) (lf 1144013269855060020) (lf 112163609419908) (lf 112163609419908)) (node (lf 131407143297191) (lf 1022408384407977998) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 3457383) (lf 87970996813846) (lf 1155085)) (node (lf 34637770711055) (lf 1144046255204073479) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793849485) (lf 9372062984415078187066) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177933) (lf 1022425977802244128) (lf 16175177933) (lf 16175177933))) (node (node (lf 83417800140907063963435012) (lf 6711115783) (lf 990895282852429856) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 1135020364117164060) (lf 103916265447573) (lf 103916265447573)) (node (lf 8265082710607389065360) (lf 1117005965339426894) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859763) (lf 16845946950) (lf 1859763) (lf 1859763))) (node (node (lf 2214813719) (lf 102263507550266) (lf 118759872987196) (lf 2214813719)) (node (lf 4094074909) (lf 927837187461464110) (lf 4094074909) (lf 4094074909)) (node (lf 139103322218701) (lf 126450683117658) (lf 139103322218701) (lf 139103322218701)) (node (lf 9335178535360133824700) (lf 127552744914956) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1220741) (lf 3227973) (lf 990879888884105236) (lf 1220741)) (node (lf 7046897705) (lf 9060515930) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 9372026952319524274228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 1022418280415428628) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 113811198713999) (lf 3391859) (lf 7010483408616565243930) (lf 113811198713999)) (node (lf 7010555477762724118670) (lf 1008901980485435420) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465227) (lf 1008918473160212556) (lf 5436465227) (lf 5436465227)) (node (lf 16175194343) (lf 15235055652) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214797335) (lf 918829986595848197) (lf 118757993938976) (lf 2214797335)) (node (lf 12819308711) (lf 123151745499164) (lf 12819308711) (lf 12819308711)) (node (lf 46734814781461) (lf 1117010363385823316) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549813) (lf 16846225512) (lf 16980549813) (lf 16980549813))) (node (node (lf 4228046863) (lf 112159112200268) (lf 8560226107782356140102) (lf 4228046863)) (node (lf 4228341807) (lf 95664223240238) (lf 4228341807) (lf 4228341807)) (node (lf 6107619407) (lf 1080987063388242016) (lf 6107619407) (lf 6107619407)) (node (lf 3211529) (lf 7231799294908138962958) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1106053) (lf 3244369) (lf 7674692292762348781588) (lf 1106053)) (node (lf 1433771) (lf 123152013983751) (lf 1433771) (lf 1433771)) (node (lf 14564270279) (lf 102260621869114) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 1022425977131155478) (lf 909421) (lf 909421))) (node (node (lf 5436088337) (lf 3473789) (lf 990893083426488346) (lf 5436088337)) (node (lf 16174686377) (lf 1080962874132037660) (lf 16174686377) (lf 16174686377)) (node (lf 1071971074416656526) (lf 9150666036628746534988) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577312605488510992432) (lf 1022435874480783408) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12416458905) (lf 1080959577006932014) (lf 114360350015526) (lf 12416458905)) (node (lf 8120639529) (lf 138546787418140) (lf 8120639529) (lf 8120639529)) (node (lf 118761685926086) (lf 138546787418196) (lf 118761685926086) (lf 118761685926086)) (node (lf 13872496542763149099064) (lf 81373255860236) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805772432) (lf 113258758094926) (lf 10805772432) (lf 10805772432)) (node (lf 4094107681) (lf 7600896326860307644468) (lf 4094107681) (lf 4094107681)) (node (lf 123709890961617) (lf 9298240003512342544486) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277077) (lf 6789122473134578204686) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 104463134605326) (lf 155659)) (node (lf 10773348927599102173188) (lf 9060515924) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1613893) (lf 1008905279020630068) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 1022431474018287628) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5033287691) (lf 3318163) (lf 7231817313704694988822) (lf 5033287691)) (node (lf 15906349221) (lf 139646433263623) (lf 15906349221) (lf 15906349221)) (node (lf 13893197963) (lf 8855446063959214129210) (lf 13893197963) (lf 13893197963)) (node (lf 1859755) (lf 124809334964250) (lf 1859755) (lf 1859755))) (node (node (lf 14161191059) (lf 102263641554972) (lf 90170691190816) (lf 14161191059)) (node (lf 29140480991253) (lf 1080976068271767580) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595529) (lf 1035941170838716494) (lf 132505178595529) (lf 132505178595529)) (node (lf 974899) (lf 15235268670) (lf 974899) (lf 974899))) (node (node (lf 15944730714125) (lf 1080962875541815348) (lf 107764488110136) (lf 15944730714125)) (node (lf 105015911276699) (lf 8855274920576303972398) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762043081) (lf 1035945568885309526) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020088513050675347516) (lf 101164465455116) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335435) (lf 3473723) (lf 7674539170375017906196) (lf 1335435)) (node (lf 15503581351) (lf 1117010363385823237) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 9298167918430513791028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 936826794463068174) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 3441003) (lf 103364159832086) (lf 81000833945388945089052676)) (node (lf 91277957943850287122137102) (lf 1144050653854679160) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510062301325) (lf 927853679464792140) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941709) (lf 138003474546720) (lf 1941709) (lf 1941709))) (node (node (lf 83572884127876) (lf 131948911755269) (lf 990896382364074016) (lf 83572884127876)) (node (lf 103915996881045) (lf 123151745450012) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855446076609772716176) (lf 9298194954321929224270) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389599349) (lf 1044959922079203408) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214780943) (lf 102261292744709) (lf 108864402407486) (lf 2214780943)) (node (lf 12685107381) (lf 9371873826633658515502) (lf 12685107381) (lf 12685107381)) (node (lf 138553499295948) (lf 139646433263706) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204511707326) (lf 6493920524759159963662) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 188423) (lf 3211591) (lf 7010501419716539875348) (lf 188423)) (node (lf 15637749927) (lf 131950455947354) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 8265060181606887161914) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404873) (lf 1022435872601735188) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 990879889286758426) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 1116988373152940060) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465167) (lf 1135019264605634636) (lf 5436465167) (lf 5436465167)) (node (lf 17114718439) (lf 1022420480646676518) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410069) (lf 927837185984806919) (lf 96768029491236) (lf 3825410069)) (node (lf 12013854871) (lf 136347495645212) (lf 12013854871) (lf 12013854871)) (node (lf 102762974708232082422267924) (lf 126450683035732) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147479) (lf 7231763265011608305676) (lf 8121147479) (lf 8121147479))) (node (node (lf 10551816850932691550222) (lf 112156897542149) (lf 118761215164496) (lf 10551816850932691550222)) (node (lf 12819325103) (lf 1135002771931217966) (lf 12819325103) (lf 12819325103)) (node (lf 745551) (lf 9298240000213807661152) (lf 745551) (lf 745551)) (node (lf 3326217) (lf 6493947546356924235790) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646727) (lf 3391829) (lf 7231979442191768993812) (lf 1646727)) (node (lf 12550791339) (lf 1135030260460388448) (lf 12550791339) (lf 12550791339)) (node (lf 15638012101) (lf 1135009369000935482) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 1044959918186889238) (lf 909411) (lf 909411))) (node (node (lf 11879456911) (lf 3383707) (lf 8560136011600552755226) (lf 11879456911)) (node (lf 3959857203) (lf 927843783054671900) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412365) (lf 963883575726997582) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507191877809) (lf 16845766704) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 1144009971319816197) (lf 103365904662576) (lf 1269787)) (node (lf 16711622837) (lf 1135033558256893980) (lf 16711622837) (lf 16711622837)) (node (lf 118211594469526) (lf 1144040757645852756) (lf 118211594469526) (lf 118211594469526)) (node (lf 136904835801273) (lf 6936669403027247153164) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 123156108083344) (lf 113258623959118) (lf 123156108083344) (lf 123156108083344)) (node (lf 1441185969646010416) (lf 8855274923874838855732) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 123709823844560) (lf 9372081023002843512934) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326231) (lf 7674566188674247294990) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3522863) (lf 108861181181966) (lf 548883)) (node (lf 1368103) (lf 136348368306260) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 1144013269855010868) (lf 55530505183301) (lf 55530505183301)) (node (lf 65427989127207) (lf 15234859020) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 11476770955) (lf 3391845) (lf 84672461881366) (lf 11476770955)) (node (lf 1062952877965000844) (lf 1135033558861054054) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 42336231399437) (lf 1116994970223149114) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023323630321834) (lf 1022407286104293408) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013756563) (lf 5637373959) (lf 990888685782564896) (lf 12013756563)) (node (lf 33538661720085) (lf 113255335444508) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085556937) (lf 1144027563506221134) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056437) (lf 1022435875822960708) (lf 2056437) (lf 2056437))) (node (node (lf 33537319477269) (lf 1144013269854748677) (lf 14765457464) (lf 33537319477269)) (node (lf 9224227823600260169882) (lf 918829987132964910) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117015867454570696) (lf 9372062999808240975958) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1711436585663037500) (lf 7231979437793722482700) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1597603) (lf 3375425) (lf 6051252713483388846100) (lf 1597603)) (node (lf 3288670247) (lf 1135024762902249558) (lf 3288670247) (lf 3288670247)) (node (lf 118211393167559) (lf 1116991671688265780) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273498665) (lf 1044959917650018318) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13758505101) (lf 3285391) (lf 114359276273686) (lf 13758505101)) (node (lf 131403519221927) (lf 1144052852877934716) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 112156226519116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211023) (lf 1022408385884373028) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237015) (lf 136348368306204) (lf 990899680899006496) (lf 1237015)) (node (lf 6936804533563976614036) (lf 136347495596060) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107619411) (lf 9372026966613175435342) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 1044959922616074328) (lf 8389566565) (lf 8389566565))) (node (node (lf 270351) (lf 1035930177937129530) (lf 127556100358206) (lf 270351)) (node (lf 138551150198964) (lf 1035923578652622894) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510305359) (lf 1144040757645852762) (lf 6510305359) (lf 6510305359)) (node (lf 3195139) (lf 8559955861018387841038) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1237127) (lf 3195211) (lf 90169885884436) (lf 1237127)) (node (lf 12416589993) (lf 138546787336197) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 927843783860142138) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803273) (lf 16845537300) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1140973581) (lf 3449251) (lf 990882088310046746) (lf 1140973581)) (node (lf 7583703087) (lf 918833285130780700) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 9371954907919625748556) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718383) (lf 1044959919260631078) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155865) (lf 95663149137927) (lf 107763145932836) (lf 5973155865)) (node (lf 101167016493206) (lf 1035951066443415580) (lf 101167016493206) (lf 101167016493206)) (node (lf 7986683991) (lf 139646433181780) (lf 7986683991) (lf 7986683991)) (node (lf 2039929) (lf 5682263784414951669772) (lf 2039929) (lf 2039929))) (node (node (lf 270365) (lf 1117004865827602437) (lf 14765719640) (lf 270365)) (node (lf 139650796044462) (lf 9371954891426951331886) (lf 139650796044462) (lf 139650796044462)) (node (lf 1040471) (lf 1117019159478976612) (lf 1040471) (lf 1040471)) (node (lf 3260685) (lf 7231817309306648477710) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646725) (lf 3539285) (lf 8560172037099036901396) (lf 1646725)) (node (lf 11879669925) (lf 126452763508836) (lf 11879669925) (lf 11879669925)) (node (lf 1663051) (lf 963872581550260282) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 1130491477735243802) (lf 614443) (lf 614443))) (node (node (lf 14026940557) (lf 3506559) (lf 990896381961420826) (lf 14026940557)) (node (lf 1482931) (lf 1008908577555300380) (lf 1482931) (lf 1482931)) (node (lf 62127843434513) (lf 1080977167783460942) (lf 62127843434513) (lf 62127843434513)) (node (lf 1085498367919587536) (lf 124809335210040) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6107127827) (lf 837768495663366196) (lf 990899681972748336) (lf 6107127827)) (node (lf 136901614280857) (lf 1144046255204073500) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526963769431) (lf 1135043453861691476) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121530463204868280) (lf 8559982881516640485388) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2885984291) (lf 1135020364117164037) (lf 2885984291) (lf 2885984291)) (node (lf 1441184869865881632) (lf 918833286070501428) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 123709555343520) (lf 9372081032898448162936) (lf 123709555343520) (lf 123709555343520)) (node (lf 3473693) (lf 90169483231246) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 127552879132686) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 139646903238740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 1008905279020679220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214755541699262988326) (lf 1022401787338113038) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 13624270987) (lf 3539301) (lf 7674566193072293806102) (lf 13624270987)) (node (lf 34637904994347) (lf 1144040757645852679) (lf 34637904994347) (lf 34637904994347)) (node (lf 12249124496039062568972) (lf 9371981919621785370682) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501029) (lf 1022420480244023328) (lf 8389501029) (lf 8389501029))) (node (node (lf 29139004465171) (lf 123154228576284) (lf 990893083829141536) (lf 29139004465171)) (node (lf 103916265447603) (lf 113256409186332) (lf 103916265447603) (lf 103916265447603)) (node (lf 132505178579089) (lf 9298167932724164952142) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056419) (lf 1022431477910601798) (lf 2056419) (lf 2056419))) (node (node (lf 10478020867438799962132) (lf 918836583665713157) (lf 990899682778054716) (lf 10478020867438799962132)) (node (lf 8389107771) (lf 927837186387722286) (lf 8389107771) (lf 8389107771)) (node (lf 9150593986187843141784) (lf 1080987063388209242) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1139548161054703836) (lf 107761535320076) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 172037) (lf 3506497) (lf 7010483405318030360596) (lf 172037)) (node (lf 3825541157) (lf 123154228576346) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 9150620987438333214772) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500754985) (lf 1022405086275698708) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5301739535) (lf 3457393) (lf 6125039693076896153626) (lf 5301739535)) (node (lf 105015105904783) (lf 927837185984806940) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854107422429315212) (lf 963882476483821644) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 1022421580024102948) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429642899) (lf 139646432673799) (lf 8560181050895361425440) (lf 14429642899)) (node (lf 9002857884217955877012) (lf 1008923970718318620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 117653784674388) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 1859804) (lf 7852564533) (lf 7852564533))) (node (node (lf 221207) (lf 1135009369605242938) (lf 114362363281476) (lf 221207)) (node (lf 8523341883) (lf 963865983809404974) (lf 8523341883) (lf 8523341883)) (node (lf 794711) (lf 1135043453861691482) (lf 794711) (lf 794711)) (node (lf 3514795) (lf 6493929531958414721038) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335889) (lf 3490125) (lf 6936804515414115024916) (lf 335889)) (node (lf 3959808043) (lf 139646903238746) (lf 3959808043) (lf 3959808043)) (node (lf 7047094345) (lf 8855364999165921312826) (lf 7047094345) (lf 7047094345)) (node (lf 1080992019110232232) (lf 1022407285433204758) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 2214731789) (lf 3375485) (lf 990888685379911706) (lf 2214731789)) (node (lf 11879702697) (lf 98962086723612) (lf 11879702697) (lf 11879702697)) (node (lf 131405532684431) (lf 1144026463994675276) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856913489) (lf 1022420481317765168) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14563877015) (lf 95666437832750) (lf 101166210285606) (lf 14563877015)) (node (lf 3825639465) (lf 1144037459110920220) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 1144037459110920276) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466164312) (lf 7231790286609372577804) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214830097) (lf 1144026464598868044) (lf 2214830097) (lf 2214830097)) (node (lf 4228325425) (lf 9371981913024715604014) (lf 4228325425) (lf 4228325425)) (node (lf 6510288929) (lf 1144046255204073572) (lf 6510288929) (lf 6510288929)) (node (lf 3244303) (lf 8559982882616152113166) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384601) (lf 3277145) (lf 114359142055956) (lf 1384601)) (node (lf 12684976269) (lf 131948912345095) (lf 12684976269) (lf 12684976269)) (node (lf 5167996939) (lf 102261293006906) (lf 5167996939) (lf 5167996939)) (node (lf 2056429) (lf 1022418280818081818) (lf 2056429) (lf 2056429))) (node (node (lf 7674638256168252850316) (lf 95666437472284) (lf 114359544709146) (lf 7674638256168252850316)) (node (lf 1532083) (lf 1135009369000722460) (lf 1532083) (lf 1532083)) (node (lf 62128917192721) (lf 8265105228598277226574) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367650955440) (lf 1022431477239513148) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403070090) (lf 98964972666932) (lf 118759067680816) (lf 10403070090)) (node (lf 94905178124558541550665770) (lf 810743596478529582) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426865689) (lf 117654455795798) (lf 66526426865689) (lf 66526426865689)) (node (lf 1040507) (lf 7010483400919983849484) (lf 1040507) (lf 1040507))) (node (node (lf 12013838499) (lf 1144027563506122759) (lf 12013838499) (lf 12013838499)) (node (lf 5570650179) (lf 927840485325258804) (lf 5570650179) (lf 5570650179)) (node (lf 843875) (lf 1022401787203895308) (lf 843875) (lf 843875)) (node (lf 3178789) (lf 7674638246268285353998) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 7231979438893234110478) (lf 90119)) (node (lf 55528894308389) (lf 8926216276) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161600707) (lf 9371873829932193398836) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 1022418279878557708) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1006739467) (lf 3473755) (lf 5903651740395191353366) (lf 1006739467)) (node (lf 15906349233) (lf 138547525812324) (lf 15906349233) (lf 15906349233)) (node (lf 13758980291) (lf 1144016568389943354) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 1022425977399590938) (lf 1958091) (lf 1958091))) (node (node (lf 10134659219) (lf 98965106622492) (lf 6936714450018637217824) (lf 10134659219)) (node (lf 1482805) (lf 112156226453532) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 9371909873022863589454) (lf 114912858317001) (lf 114912858317001)) (node (lf 958515) (lf 16845865020) (lf 958515) (lf 958515))) (node (node (lf 18143888236565) (lf 98964972798004) (lf 103366441533496) (lf 18143888236565)) (node (lf 105016045559963) (lf 837765193840148526) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709622509769) (lf 1144031961552732246) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056379) (lf 7010501415318493364236) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335431) (lf 3359035) (lf 5903651739295679725588) (lf 1335431)) (node (lf 15503532199) (lf 1008923973335646294) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 1008905279289163828) (lf 1630279) (lf 1630279)) (node (lf 1071984270166999238) (lf 1022413881966198798) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 42333143932939) (lf 3211625) (lf 7305658333195195957270) (lf 42333143932939)) (node (lf 91276186993368266130636814) (lf 1144046255808168048) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510062301381) (lf 9372080998813587701818) (lf 121510062301381) (lf 121510062301381)) (node (lf 1974509) (lf 1022431475360464928) (lf 1974509) (lf 1974509))) (node (node (lf 83418980732527781374738436) (lf 9060515868) (lf 8560136014899087638560) (lf 83418980732527781374738436)) (node (lf 134702859493557) (lf 1144027563506122780) (lf 134702859493557) (lf 134702859493557)) (node (lf 8855378520966094717072) (lf 1135020364117344334) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1728691) (lf 1022435876628267088) (lf 1728691) (lf 1728691))) (node (node (lf 2214813711) (lf 102260621656069) (lf 14765490236) (lf 2214813711)) (node (lf 8389107765) (lf 8855364992568851546158) (lf 8389107765) (lf 8389107765)) (node (lf 138553499295948) (lf 131948912345178) (lf 138553499295948) (lf 138553499295948)) (node (lf 2089087) (lf 5682263785514463297550) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1351813) (lf 3293509) (lf 8560009907512451268628) (lf 1351813)) (node (lf 11342766245) (lf 126452763508826) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 9372062981116543303732) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807751456828358694338600) (lf 1022420479438716948) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113811198697611) (lf 3424627) (lf 7231844337501482516506) (lf 113811198697611)) (node (lf 8781505959783715651750) (lf 95664222879772) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465223) (lf 112156897656908) (lf 5436465223) (lf 5436465223)) (node (lf 17114734831) (lf 16845668388) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410071) (lf 918829990421299246) (lf 14765260832) (lf 3825410071)) (node (lf 12819308695) (lf 6711623708) (lf 12819308695) (lf 12819308695)) (node (lf 48933972254741) (lf 1144031961552699476) (lf 48933972254741) (lf 48933972254741)) (node (lf 138555110105268) (lf 5903597691702104670220) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 188431) (lf 112156226453509) (lf 114362497499206) (lf 188431)) (node (lf 69823216705583) (lf 1035923578652672046) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523571287) (lf 1144037459110953056) (lf 8523571287) (lf 8523571287)) (node (lf 3227913) (lf 990874390923231246) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187975) (lf 3293521) (lf 990895282047123476) (lf 1187975)) (node (lf 1532075) (lf 1035951068523839584) (lf 1532075) (lf 1532075)) (node (lf 15638012103) (lf 102261292957754) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 1022431474689376278) (lf 893027) (lf 893027))) (node (node (lf 5436219409) (lf 3506557) (lf 101165404979226) (lf 5436219409)) (node (lf 16174686353) (lf 1135006070465789980) (lf 16174686353) (lf 16174686353)) (node (lf 1071971074416623758) (lf 9372026965513663807564) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13577312605488510795824) (lf 124809335144496) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563942553) (lf 1116988374025961518) (lf 127554489745446) (lf 14563942553)) (node (lf 8120639513) (lf 139646433263644) (lf 8120639513) (lf 8120639513)) (node (lf 118761685926038) (lf 139646433263700) (lf 118761685926038) (lf 118761685926038)) (node (lf 136905641238745) (lf 5903633720499123699724) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 123156108083344) (lf 1008919575154917454) (lf 123156108083344) (lf 123156108083344)) (node (lf 4094042145) (lf 837768492777685044) (lf 4094042145) (lf 4094042145)) (node (lf 123709890961569) (lf 9372026979807314968678) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293461) (lf 6936696425724523053070) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286731) (lf 3359023) (lf 7305793436785970806798) (lf 286731)) (node (lf 12148056227) (lf 126452763508820) (lf 12148056227) (lf 12148056227)) (node (lf 55530505150531) (lf 98962758074420) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678076773038304280612) (lf 1022435872064864268) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5033385995) (lf 3490145) (lf 7674539171474529533974) (lf 5033385995)) (node (lf 846773498378748044) (lf 139647037456484) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 927853687049044106) (lf 9150593969139103825978) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056395) (lf 1044959918455324698) (lf 2056395) (lf 2056395))) (node (node (lf 10403111059) (lf 112159112134684) (lf 6789149504627947126816) (lf 10403111059)) (node (lf 33538930286629) (lf 1117004865827602460) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353743) (lf 1080977167783510094) (lf 132506252353743) (lf 132506252353743)) (node (lf 811059) (lf 16845881406) (lf 811059) (lf 811059))) (node (node (lf 33537051025429) (lf 1116991672560844852) (lf 114361557975096) (lf 33537051025429)) (node (lf 9224227824150620029098) (lf 9297996778346138517550) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043033) (lf 1144031961552814166) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436586065756220) (lf 7010609501709550452748) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1597579) (lf 3506491) (lf 990876590349172756) (lf 1597579)) (node (lf 8486285992611741450374) (lf 1117010364258517078) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 9371954894725486215220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 1022431474152505358) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887797105876965343236) (lf 3457387) (lf 990896381692985366) (lf 9887797105876965343236)) (node (lf 97318524510351) (lf 1144052852273938437) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 8265069198701746569292) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1044959918857977888) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 131950321729564) (lf 8560145022098342395936) (lf 810731505810817156)) (node (lf 134702859460773) (lf 6711574556) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 9371981930616901648462) (lf 1728595) (lf 1728595)) (node (lf 8121131109) (lf 15235416144) (lf 8121131109) (lf 8121131109))) (node (node (lf 4228128791) (lf 102263507681338) (lf 114361960628286) (lf 4228128791)) (node (lf 139100906021045) (lf 963865983540953134) (lf 139100906021045) (lf 139100906021045)) (node (lf 16913244364) (lf 1080990361923141722) (lf 16913244364) (lf 16913244364)) (node (lf 17114808510) (lf 6936642382528994508814) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 319495) (lf 3227975) (lf 7231862348601457147924) (lf 319495)) (node (lf 11879653541) (lf 136347495645189) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 918836585276473402) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404841) (lf 124809334915092) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 927837190414786694) (lf 3375481) (lf 8560009910810986151962) (lf 927837190414786694)) (node (lf 8781505959233624260750) (lf 1135002771930857500) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302181903) (lf 1144026463994593356) (lf 5302181903) (lf 5302181903)) (node (lf 16040911055) (lf 1022421580158320678) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972893717) (lf 927837189810274350) (lf 101166076067876) (lf 5972893717)) (node (lf 12819161239) (lf 138546787336220) (lf 12819161239) (lf 12819161239)) (node (lf 12544308434414017740820) (lf 131948912263252) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800679) (lf 7305550241306580729868) (lf 8523800679) (lf 8523800679))) (node (node (lf 1318945) (lf 112159112331340) (lf 14765654096) (lf 1318945)) (node (lf 17114325179) (lf 1144009971320176686) (lf 17114325179) (lf 17114325179)) (node (lf 1040475) (lf 9372026976508780085344) (lf 1040475) (lf 1040475)) (node (lf 3178765) (lf 6789095451536813932558) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187973) (lf 3424597) (lf 990896381558767636) (lf 1187973)) (node (lf 11745452171) (lf 1144037459580928096) (lf 11745452171) (lf 11745452171)) (node (lf 14564335817) (lf 1144016568389894202) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 15234940950) (lf 909387) (lf 909387))) (node (node (lf 14026940559) (lf 3408255) (lf 103364428267546) (lf 14026940559)) (node (lf 3959840803) (lf 102260219002908) (lf 3959840803) (lf 3959840803)) (node (lf 62127843434573) (lf 113255738146894) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057856721) (lf 1022420481854636088) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3959660571) (lf 1144009971790233646) (lf 104465416306736) (lf 3959660571)) (node (lf 16711622825) (lf 1144040757645852700) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 1117024657037197396) (lf 1777753) (lf 1777753)) (node (lf 136905574121688) (lf 7010456379322219577356) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 123156108083344) (lf 113258758176846) (lf 123156108083344) (lf 123156108083344)) (node (lf 1441185969646010400) (lf 9297996781644673400884) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1013430876934635680) (lf 9298276037806919712880) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375389) (lf 990879888481452046) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 114358739402766) (lf 548899)) (node (lf 56628003282983) (lf 136347495596039) (lf 56628003282983) (lf 56628003282983)) (node (lf 55531042054213) (lf 963869282344288308) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 16845471756) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624254603) (lf 3424613) (lf 6493974572352735019030) (lf 13624254603)) (node (lf 1062952877562298508) (lf 1135033558995271782) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 44535388872717) (lf 1135009369001066554) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 1022408385615937568) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161240211) (lf 117656804573212) (lf 96767761055776) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 963883575726948380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178579145) (lf 1008919572940324942) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007267) (lf 1044959921273897028) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477261) (lf 1144013270325116980) (lf 127555697705016) (lf 33537319477261)) (node (lf 1548349) (lf 8486421103894734667822) (lf 1548349) (lf 1548349)) (node (lf 1008925627905540248) (lf 9372081014206750490710) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 139104664527069) (lf 990896381021896716) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 6493974571253223391252) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1144031962022789206) (lf 3825541159) (lf 3825541159)) (node (lf 127007486189767) (lf 1135006070466183220) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642343) (lf 15234875406) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918813498284261508) (lf 3375473) (lf 14765178902) (lf 918813498284261508)) (node (lf 105015240155279) (lf 810743593928343580) (lf 105015240155279) (lf 105015240155279)) (node (lf 8117504253868195217548) (lf 1008918473160163404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584210991) (lf 1022413883442593828) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777027746147745798) (lf 138547391594524) (lf 8560172043696106668064) (lf 10256777027746147745798)) (node (lf 9002857885867424759972) (lf 138546787287068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107586627) (lf 9298276019115222040654) (lf 6107586627) (lf 6107586627)) (node (lf 8389566549) (lf 15235481688) (lf 8389566549) (lf 8389566549))) (node (node (lf 516129) (lf 1080966174076698682) (lf 7674737355146901635140) (lf 516129)) (node (lf 1564735) (lf 1080959575597416494) (lf 1564735) (lf 1564735)) (node (lf 8523620443) (lf 1117024657037197402) (lf 8523620443) (lf 8523620443)) (node (lf 3293443) (lf 81373390077966) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1368199) (lf 3375437) (lf 91269397528596) (lf 1368199)) (node (lf 15637815465) (lf 138547391594586) (lf 15637815465) (lf 15637815465)) (node (lf 5973286981) (lf 8265069188806141919290) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803241) (lf 1022401787874983958) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2214731791) (lf 3473785) (lf 90170288537626) (lf 2214731791)) (node (lf 7583703081) (lf 927840484519739420) (lf 7583703081) (lf 7583703081)) (node (lf 114912858267791) (lf 1035940071327170636) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040714415) (lf 15235072038) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268893333) (lf 963865986695086126) (lf 114360215797796) (lf 10268893333)) (node (lf 104465954029718) (lf 1080987063388209180) (lf 104465954029718) (lf 104465954029718)) (node (lf 5973401623) (lf 123152013983828) (lf 5973401623) (lf 5973401623)) (node (lf 66528440295513) (lf 5903624713299868942348) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6509830173) (lf 1117004866700378188) (lf 15571058792) (lf 6509830173)) (node (lf 4228358201) (lf 1116988373153382446) (lf 4228358201) (lf 4228358201)) (node (lf 1040463) (lf 1135033558256894052) (lf 1040463) (lf 1040463)) (node (lf 3326221) (lf 7674539167076483022862) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253521) (lf 3178841) (lf 107762072190996) (lf 1253521)) (node (lf 12685025451) (lf 126452897726564) (lf 12685025451) (lf 12685025451)) (node (lf 5302231115) (lf 9298122885732774887482) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 1022407285701640218) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879587985) (lf 3539327) (lf 104463939911706) (lf 11879587985)) (node (lf 12550840499) (lf 102261292744732) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192781) (lf 1117005965339295822) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587504) (lf 1044959920468590648) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6107127819) (lf 918833288956182580) (lf 107763951239216) (lf 6107127819)) (node (lf 1116994424494424216) (lf 1135043453861691420) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526426882073) (lf 1144050653250650196) (lf 66526426882073) (lf 66526426882073)) (node (lf 136904768684216) (lf 84671790792716) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 3422855203) (lf 1135020364721520718) (lf 3422855203) (lf 3422855203)) (node (lf 1597507) (lf 8265060178308352278580) (lf 1597507) (lf 1597507)) (node (lf 1013430876934635680) (lf 1022395190134030348) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3490077) (lf 6789149494732342476814) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 5903633724897170210836) (lf 1335429)) (node (lf 10847144904496058220550) (lf 139646433132551) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 918844288368394372) (lf 1080962874132348980) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777095) (lf 1130488178395004942) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476885643) (lf 3359079) (lf 7969714098252183502870) (lf 11476885643)) (node (lf 34637904994343) (lf 1144040758250029158) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082885) (lf 9150666026733141884986) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 1022421579755667488) (lf 7315693645) (lf 7315693645))) (node (node (lf 29139004497941) (lf 123154362794012) (lf 101165807632416) (lf 29139004497941)) (node (lf 101716973740197) (lf 1035941170838618140) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353737) (lf 9371954909019137376334) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056403) (lf 1022435875957178438) (lf 2056403) (lf 2056403))) (node (node (lf 10478020867438799962124) (lf 918836587491065914) (lf 107764756545596) (lf 10478020867438799962124)) (node (lf 33539064504349) (lf 7896134300734210031662) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117015867454455960) (lf 1117015860944044122) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1139548161054703804) (lf 114358605185036) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 303109) (lf 3522881) (lf 7231844334202947633172) (lf 303109)) (node (lf 7046766629) (lf 123154362794074) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 9371981916323250487348) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 1022407285298987028) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5301985295) (lf 3482023) (lf 6493974574551758274586) (lf 5301985295)) (node (lf 105015105872015) (lf 95663149137948) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898083468) (lf 8486466156383682871372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 1022424878559035428) (lf 8523735119) (lf 8523735119))) (node (node (lf 963853893275631750) (lf 139647037456412) (lf 108862389141536) (lf 963853893275631750)) (node (lf 9002857885867424645268) (lf 117654455762972) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117661905731730) (lf 1008923970718318676) (lf 117661905731730) (lf 117661905731730)) (node (lf 7852433461) (lf 2056412) (lf 7852433461) (lf 7852433461))) (node (node (lf 4228079631) (lf 1135009369739460666) (lf 1044956072983199812) (lf 4228079631)) (node (lf 516143) (lf 963865984480493614) (lf 516143) (lf 516143)) (node (lf 8523620431) (lf 1144050653250650202) (lf 8523620431) (lf 8523620431)) (node (lf 3547567) (lf 6789077437138304417806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598033) (lf 3359055) (lf 990893083023835156) (lf 598033)) (node (lf 3959775267) (lf 139646433181703) (lf 3959775267) (lf 3959775267)) (node (lf 7047159881) (lf 9150512904345811009594) (lf 7047159881) (lf 7047159881)) (node (lf 1117020816129196200) (lf 1022408384944848918) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3288473613) (lf 3391869) (lf 8560081968405024210970) (lf 3288473613)) (node (lf 11879702673) (lf 1008905279020367900) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074416656582) (lf 8855473095452583051340) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856716849) (lf 1022424879364341808) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805780629) (lf 95663551791111) (lf 103365233573926) (lf 10805780629)) (node (lf 3825639449) (lf 126450683117596) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 126450683117652) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164280) (lf 7674512144379207122956) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6509830173) (lf 113258623828046) (lf 6509830173) (lf 6509830173)) (node (lf 4228325409) (lf 9372026949020989390894) (lf 4228325409) (lf 4228325409)) (node (lf 6510223393) (lf 1135043453861691492) (lf 6510223393) (lf 6510223393)) (node (lf 3178773) (lf 84671925010446) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646745) (lf 3293529) (lf 118757188632596) (lf 1646745)) (node (lf 12685025445) (lf 136347495727109) (lf 12685025445) (lf 12685025445)) (node (lf 6107553867) (lf 1035930175722438714) (lf 6107553867) (lf 6107553867)) (node (lf 1941707) (lf 1022420479841370138) (lf 1941707) (lf 1941707))) (node (node (lf 1543675923) (lf 95666571690012) (lf 990910675612794906) (lf 1543675923)) (node (lf 1466531) (lf 1144016568389681180) (lf 1466531) (lf 1466531)) (node (lf 101553310987325458780586000) (lf 963883576666538062) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085497268139327664) (lf 1022435875286089788) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12483518610) (lf 98961684070407) (lf 1044956071641022512) (lf 12483518610)) (node (lf 94905178124558541550665754) (lf 8264952088618760306734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103971162662587912732344344) (lf 1035945568885227606) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007707) (lf 7674566187574735667212) (lf 1007707) (lf 1007707))) (node (node (lf 11476983971) (lf 1144027564110495822) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 8265069185507607035956) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 1022405085738827788) (lf 1892579) (lf 1892579)) (node (lf 3195173) (lf 96766553096206) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286727) (lf 3227943) (lf 7674701296663068655630) (lf 286727)) (node (lf 10773132748219717271556) (lf 6711574533) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14161633475) (lf 963869282075836468) (lf 14161633475) (lf 14161633475)) (node (lf 59930162274341) (lf 1022420478901846028) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1812045835) (lf 3490139) (lf 6493947550754970746902) (lf 1812045835)) (node (lf 15906250893) (lf 139646433263621) (lf 15906250893) (lf 15906250893)) (node (lf 13758980235) (lf 1008908577824047162) (lf 13758980235) (lf 13758980235)) (node (lf 1958059) (lf 1022431474957811738) (lf 1958059) (lf 1958059))) (node (node (lf 10403094675) (lf 102258473926661) (lf 7010501426313609642016) (lf 10403094675)) (node (lf 31339638579237) (lf 1008918473160097820) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573325) (lf 1008919572671840334) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 1022431477373730878) (lf 974947) (lf 974947))) (node (node (lf 18143888236557) (lf 98962757812231) (lf 104465953177656) (lf 18143888236557)) (node (lf 103916399648923) (lf 837765194242801710) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930391) (lf 9298167937122211463254) (lf 136904298930391) (lf 136904298930391)) (node (lf 2072701) (lf 90169349013516) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597575) (lf 3391803) (lf 6789095454835348815892) (lf 1597575)) (node (lf 11745419427) (lf 117656804687958) (lf 11745419427) (lf 11745419427)) (node (lf 56630151028807) (lf 8486511179185817124916) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071984270166999206) (lf 1130507969604599822) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 42333143965709) (lf 3309929) (lf 96767089967126) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 1135043454465704056) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 927853679062138956) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484301) (lf 1022435873407041568) (lf 16980484301) (lf 16980484301))) (node (node (lf 83418980840614172431630340) (lf 126452763508764) (lf 103364830920736) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 117653516222492) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855446076609906966672) (lf 1144027563506303054) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1126034062429536434) (lf 124809335406672) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 4228128795) (lf 102263507599418) (lf 127555966140476) (lf 4228128795)) (node (lf 8389107741) (lf 9150512897748741242926) (lf 8389107741) (lf 8389107741)) (node (lf 15034196172) (lf 136347495727194) (lf 15034196172) (lf 15034196172)) (node (lf 14093884496544902529086) (lf 5903624714399380570126) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1613957) (lf 3342661) (lf 87970862596116) (lf 1613957)) (node (lf 11879653543) (lf 131950321729626) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 9372080995515052818484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205353373736) (lf 1022425976996937748) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 783705509597364358) (lf 3473779) (lf 7674566195271317061658) (lf 783705509597364358)) (node (lf 8781442908838841073806) (lf 1035923578652311580) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523106831) (lf 1035940071327088716) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194319) (lf 1022413883576811558) (lf 16175194319) (lf 16175194319))) (node (node (lf 5972893719) (lf 927837185984806917) (lf 127554087092256) (lf 5972893719)) (node (lf 12416508055) (lf 126450683035676) (lf 12416508055) (lf 12416508055)) (node (lf 12544308436063486623812) (lf 123151745499220) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523817079) (lf 6493893502061884063756) (lf 8523817079) (lf 8523817079))) (node (node (lf 516119) (lf 112159112249420) (lf 118760544075846) (lf 516119)) (node (lf 8523341883) (lf 1080959575597465646) (lf 8523341883) (lf 8523341883)) (node (lf 745559) (lf 8855473106447699329120) (lf 745559) (lf 745559)) (node (lf 3260681) (lf 82472901722126) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253511) (lf 3342673) (lf 8560136008302017871892) (lf 1253511)) (node (lf 1400971) (lf 1080987064797626464) (lf 1400971) (lf 1400971)) (node (lf 14027399365) (lf 1080966172667183162) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 1022435872735952918) (lf 893003) (lf 893003))) (node (node (lf 9731956877) (lf 3539325) (lf 7674692296060883664922) (lf 9731956877)) (node (lf 1080961229026295952) (lf 1144013269854748700) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1071970524325265550) (lf 9372062994310682837068) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312604388730732592) (lf 1044959919931719728) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14564139161) (lf 1135002772535476270) (lf 990893084902883376) (lf 14564139161)) (node (lf 12416622761) (lf 1080990361923141660) (lf 12416622761) (lf 12416622761)) (node (lf 972895731106496662) (lf 1080990361923141716) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905641238713) (lf 82472767504396) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15033704600) (lf 1008919575289135182) (lf 15033704600) (lf 15033704600)) (node (lf 3825606689) (lf 8264979113515059462196) (lf 3825606689) (lf 3825606689)) (node (lf 123709890896033) (lf 9298276032309361573990) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162391) (lf 7010483402019495477262) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548875) (lf 3408175) (lf 7674728318260832927758) (lf 548875)) (node (lf 12148088997) (lf 131950321729620) (lf 12148088997) (lf 12148088997)) (node (lf 55531042021443) (lf 1080962874132299828) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076771388835266596) (lf 124809334849548) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9597722763) (lf 3514795) (lf 990876590483390486) (lf 9597722763)) (node (lf 1062952877965000868) (lf 1080990363332509798) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1679437) (lf 9298167921729048674362) (lf 1679437) (lf 1679437)) (node (lf 2056363) (lf 15234973722) (lf 2056363) (lf 2056363))) (node (node (lf 12013723795) (lf 5637373957) (lf 91270202834976) (lf 12013723795)) (node (lf 33538930286613) (lf 1135019264605519900) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573265) (lf 1117005965339344974) (lf 123709085573265) (lf 123709085573265)) (node (lf 679987) (lf 1022425980218163268) (lf 679987) (lf 679987))) (node (node (lf 33537051025421) (lf 1135006071070359604) (lf 990910677626060856) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 9371783754641110941742) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904298930377) (lf 9371981935014948159574) (lf 136904298930377) (lf 136904298930377)) (node (lf 1711436586065690684) (lf 990895281510252556) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1335443) (lf 3522875) (lf 8559982885914686996500) (lf 1335443)) (node (lf 1384489) (lf 1117010364392734806) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 1035926877187637300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 1022435872199081998) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887797112474236461060) (lf 3506539) (lf 104463671476246) (lf 9887797112474236461060)) (node (lf 105015240155303) (lf 1144052852743716988) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793800333) (lf 927853680135880780) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 15235022880) (lf 7584211047) (lf 7584211047))) (node (node (lf 98966046916740) (lf 131948911755271) (lf 104464342564896) (lf 98966046916740)) (node (lf 134702859460757) (lf 126450682986524) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 9150666037728258162766) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 16846028880) (lf 8121131093) (lf 8121131093))) (node (node (lf 270359) (lf 102263641899066) (lf 118760007204926) (lf 270359)) (node (lf 16980091067) (lf 95663552102446) (lf 16980091067) (lf 16980091067)) (node (lf 138553499295948) (lf 1117019159478976602) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204511707326) (lf 7231790287708884205582) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 581639) (lf 3293511) (lf 7305649324896429572116) (lf 581639)) (node (lf 12416524453) (lf 136348368306266) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 9371864826031473524794) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915977) (lf 1044959918052671508) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927837190347636870) (lf 3408249) (lf 87971265249306) (lf 927837190347636870)) (node (lf 1450033) (lf 1144009971319816220) (lf 1450033) (lf 1450033)) (node (lf 100949364581849158054887438) (lf 1008918473428697164) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040911023) (lf 1022425978204897318) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825475609) (lf 95663149137925) (lf 103365099356196) (lf 3825475609)) (node (lf 104465954128038) (lf 139646433181724) (lf 104465954128038) (lf 104465954128038)) (node (lf 1761367) (lf 136347495645268) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 990869992742436876) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214830105) (lf 1035940073407561804) (lf 127557308317776) (lf 2214830105)) (node (lf 140200551866543) (lf 1008901980754280494) (lf 140200551866543) (lf 140200551866543)) (node (lf 8523538511) (lf 9372063005305799114848) (lf 8523538511) (lf 8523538511)) (node (lf 3195149) (lf 6936669404126758780942) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253509) (lf 3473749) (lf 8560145015501272629268) (lf 1253509)) (node (lf 12550758563) (lf 1144037459110920199) (lf 12550758563) (lf 12550758563)) (node (lf 15638077641) (lf 963872580879171642) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 16845553686) (lf 909355) (lf 909355))) (node (node (lf 10805715085) (lf 3441023) (lf 7231979445490303877146) (lf 10805715085)) (node (lf 3959840787) (lf 963872580610506780) (lf 3959840787) (lf 3959840787)) (node (lf 62127843434569) (lf 1008919572671791182) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057660081) (lf 1022425979412856888) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6107144219) (lf 1144009971319816199) (lf 7305793455477668479024) (lf 6107144219)) (node (lf 16711622809) (lf 1117024657037197340) (lf 16711622809) (lf 16711622809)) (node (lf 53332287348821) (lf 1135039055815114836) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905574121656) (lf 7674539165976971395084) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1335331) (lf 1080977169192976462) (lf 1335331) (lf 1335331)) (node (lf 1441185969645944864) (lf 9371783757939645825076) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 123709823844512) (lf 9372063014101892137072) (lf 123709823844512) (lf 123709823844512)) (node (lf 3391773) (lf 87970459942926) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195187) (lf 118756785979406) (lf 77978150488493595035746308)) (node (lf 56628003266595) (lf 138547391594580) (lf 56628003266595) (lf 56628003266595)) (node (lf 55531042086981) (lf 9150548929844295155764) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 1022398488803180558) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403045515) (lf 3457381) (lf 6789122477532624715798) (lf 10403045515)) (node (lf 1062952877964951692) (lf 1144040757645852677) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 12249124497688531386436) (lf 1144016568390025274) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389533805) (lf 1022413883174158368) (lf 8389533805) (lf 8389533805))) (node (node (lf 7748434236364146507923) (lf 6040027141) (lf 6936804522011184791584) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 113255738097692) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353741) (lf 8855446074954330406990) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007251) (lf 15235317828) (lf 2007251) (lf 2007251))) (node (node (lf 33537050976269) (lf 1144013269854748679) (lf 7969849227131725791292) (lf 33537050976269)) (node (lf 4094124085) (lf 9298077843139431333934) (lf 4094124085) (lf 4094124085)) (node (lf 1117015867454570648) (lf 123152013983834) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 139104664395965) (lf 8560145011103226118156) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1089541) (lf 3440961) (lf 6789122476433113088020) (lf 1089541)) (node (lf 7046766631) (lf 1144031961552699399) (lf 7046766631) (lf 7046766631)) (node (lf 127008023060679) (lf 1144013269855141940) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243913) (lf 16845488142) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1171471) (lf 3408241) (lf 127553416003606) (lf 1171471)) (node (lf 131404458762415) (lf 837765192095219740) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707800064226900869260) (lf 112156897607756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 1022418281489170468) (lf 8523735143) (lf 8523735143))) (node (node (lf 118207768879251) (lf 139646432673797) (lf 107762877497376) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 139646433132572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107586579) (lf 9372062995410194464846) (lf 6107586579) (lf 6107586579)) (node (lf 8389566517) (lf 16846094424) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812127759) (lf 1116994970222804997) (lf 8560181070686570725444) (lf 1812127759)) (node (lf 4228341807) (lf 1135002771931168814) (lf 4228341807) (lf 4228341807)) (node (lf 794715) (lf 1135039055815114842) (lf 794715) (lf 794715)) (node (lf 3326211) (lf 5682272792713718054926) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1630343) (lf 3440973) (lf 990888684977258516) (lf 1630343)) (node (lf 15637881001) (lf 138547525812314) (lf 15637881001) (lf 15637881001)) (node (lf 7047028805) (lf 927843784531230778) (lf 7047028805) (lf 7047028805)) (node (lf 1117024664621465800) (lf 1130488178931875862) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3288473615) (lf 3187075) (lf 8560036932408750424090) (lf 3288473615)) (node (lf 7583703057) (lf 98961684070428) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967695) (lf 1080976068271964236) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762097385646) (lf 16845684774) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10805780631) (lf 963865986829303854) (lf 127554355527716) (lf 10805780631)) (node (lf 104465551376534) (lf 1117015860944044060) (lf 104465551376534) (lf 104465551376534)) (node (lf 48934106488855) (lf 1035951066443415636) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440164409) (lf 6936642381429482881036) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 794657) (lf 1135019265209892940) (lf 794657) (lf 794657)) (node (lf 4228358193) (lf 1144009971320258606) (lf 4228358193) (lf 4228358193)) (node (lf 1843297) (lf 1144040757645852772) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 7969687072256372719630) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384593) (lf 3211609) (lf 990906277163565076) (lf 1384593)) (node (lf 11879669901) (lf 131948912345093) (lf 11879669901) (lf 11879669901)) (node (lf 5167996995) (lf 9371909862027747311674) (lf 5167996995) (lf 5167996995)) (node (lf 1958125) (lf 1022408385213284378) (lf 1958125) (lf 1958125))) (node (node (lf 14027071633) (lf 98964972404743) (lf 990899680496353306) (lf 14027071633)) (node (lf 12148170915) (lf 1080966172666970140) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418129) (lf 1144027563506171982) (lf 62127843418129) (lf 62127843418129)) (node (lf 8892402629997261095088) (lf 15235219512) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 6107389979) (lf 927840488210939956) (lf 108863462883376) (lf 6107389979)) (node (lf 1531963) (lf 1144050653250650140) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 1144052852273938516) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056315) (lf 6493974566855176880140) (lf 2056315) (lf 2056315))) (node (node (lf 11208532131) (lf 1135020364855738446) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 9371864822732938641460) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 1022398488668962828) (lf 1859683) (lf 1859683)) (node (lf 3522845) (lf 7305658328797149446158) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 6789077440436839301140) (lf 1597573)) (node (lf 10847144907794660253702) (lf 139647037456468) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 109964384813188) (lf 1116991671688183860) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407277777063) (lf 1022405085873045518) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624369291) (lf 3408231) (lf 990879889018322966) (lf 13624369291)) (node (lf 26941189316623) (lf 1135039056419192944) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301387) (lf 9298239979323086733370) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389501005) (lf 1022424878290599968) (lf 8389501005) (lf 8389501005))) (node (node (lf 46731190542357) (lf 6711115781) (lf 7010609512704666730528) (lf 46731190542357)) (node (lf 103915996995749) (lf 1080977167783411740) (lf 103915996995749) (lf 103915996995749)) (node (lf 132506252353681) (lf 1035941170838798414) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056371) (lf 1044959921408114758) (lf 2056371) (lf 2056371))) (node (node (lf 10478020865789331144716) (lf 927843786745823290) (lf 108864268189756) (lf 10478020865789331144716)) (node (lf 68723570860085) (lf 927837186790375470) (lf 68723570860085) (lf 68723570860085)) (node (lf 6107521051) (lf 1135030259721961562) (lf 6107521051) (lf 6107521051)) (node (lf 1139548161054572732) (lf 118756651761676) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 565253) (lf 3547567) (lf 7674566191972782178324) (lf 565253)) (node (lf 3825606697) (lf 6711623685) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 9150666023434607001652) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227529) (lf 1022408384810631188) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81605370723237347941498886) (lf 3539313) (lf 6789122479731647971354) (lf 81605370723237347941498886)) (node (lf 131404458746023) (lf 963865983540641820) (lf 131404458746023) (lf 131404458746023)) (node (lf 1695823) (lf 9150548943038434689100) (lf 1695823) (lf 1695823)) (node (lf 8523735087) (lf 1022435873675477028) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253401) (lf 810743599364210734) (lf 990906277968871456) (lf 1253401)) (node (lf 12819308723) (lf 1080981565829988380) (lf 12819308723) (lf 12819308723)) (node (lf 48933972369477) (lf 117654455763028) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980582645) (lf 15570108515) (lf 16980582645) (lf 16980582645))) (node (node (lf 221199) (lf 1144016568860000314) (lf 14765555780) (lf 221199)) (node (lf 8523341871) (lf 9371909855430677545006) (lf 8523341871) (lf 8523341871)) (node (lf 794703) (lf 1144052852273938522) (lf 794703) (lf 794703)) (node (lf 3383707) (lf 6936651389728249266190) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598041) (lf 3457359) (lf 101165002326036) (lf 598041)) (node (lf 3959775243) (lf 139647037456474) (lf 3959775243) (lf 3959775243)) (node (lf 13490512069) (lf 9298086856935755857978) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579047833768) (lf 1022413882503069718) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5435957261) (lf 3416479) (lf 96767358402586) (lf 5435957261)) (node (lf 16174686383) (lf 98962757812252) (lf 16174686383) (lf 16174686383)) (node (lf 936862535504150670) (lf 9150621000632472748108) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129454063665) (lf 1022425978875985968) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416393365) (lf 95666437914670) (lf 104464745218086) (lf 12416393365)) (node (lf 8120639541) (lf 131948912345116) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 131948912345172) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 990873291277369356) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6509830169) (lf 963883579015348302) (lf 6509830169) (lf 6509830169)) (node (lf 4228259873) (lf 9372062977818008420398) (lf 4228259873) (lf 4228259873)) (node (lf 53332287299617) (lf 1144050653250650212) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 6051252710184853962766) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646761) (lf 3359067) (lf 1044956069761974292) (lf 1646761)) (node (lf 11879620749) (lf 136348368306276) (lf 11879620749) (lf 11879620749)) (node (lf 6107521035) (lf 1080966172667232314) (lf 6107521035) (lf 6107521035)) (node (lf 1941675) (lf 1130506870898262042) (lf 1941675) (lf 1941675))) (node (node (lf 1812111379) (lf 98959536390149) (lf 118757591285786) (lf 1812111379)) (node (lf 1466515) (lf 927853678659469340) (lf 1466515) (lf 1466515)) (node (lf 101553901283135817486237712) (lf 8486466157483194499150) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974965) (lf 124809335242812) (lf 974965) (lf 974965))) (node (node (lf 12483518602) (lf 98962086723589) (lf 14765391920) (lf 12483518602)) (node (lf 94905178124558541550600218) (lf 9371756733043346669614) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048106303450790821912) (lf 1080981565830021206) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007675) (lf 990879888347234316) (lf 1007675) (lf 1007675))) (node (node (lf 8338730055520019054755) (lf 117656670355540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 927840485996347444) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 1022407284762116108) (lf 1859779) (lf 1859779)) (node (lf 3227941) (lf 101164599672846) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 548871) (lf 3309863) (lf 990896381156114446) (lf 548871)) (node (lf 10773348921001831055364) (lf 8926298196) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8338874188302428700867) (lf 98962086985780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 64328208785445) (lf 1022425976460066828) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 2885787659) (lf 3539291) (lf 7010456384819777716246) (lf 2885787659)) (node (lf 12684927117) (lf 139646903238756) (lf 12684927117) (lf 12684927117)) (node (lf 13893198019) (lf 8486511182484352008250) (lf 13893198019) (lf 13893198019)) (node (lf 1859787) (lf 1022435873004388378) (lf 1859787) (lf 1859787))) (node (node (lf 12013707411) (lf 102263507337244) (lf 990882088712699936) (lf 12013707411)) (node (lf 31339638579221) (lf 112156897542172) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178595533) (lf 113256409284686) (lf 132505178595533) (lf 132505178595533)) (node (lf 974931) (lf 1044959920871243838) (lf 974931) (lf 974931))) (node (node (lf 33537319477275) (lf 1035926879268028468) (lf 990899682509619256) (lf 33537319477275)) (node (lf 103916399583387) (lf 8264979110216524578862) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622509721) (lf 9371954913417183887446) (lf 123709622509721) (lf 123709622509721)) (node (lf 1711436586065756268) (lf 96766418878476) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1204363) (lf 3440955) (lf 6936669407425293664276) (lf 1204363)) (node (lf 15503515811) (lf 1035945571099918422) (lf 15503515811) (lf 15503515811)) (node (lf 56630687948871) (lf 8855446060660679245876) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071983720075411622) (lf 1022425976594284558) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9887580933094851559428) (lf 3359083) (lf 990895282181341206) (lf 9887580933094851559428)) (node (lf 91277957943850287122169870) (lf 1144050653720461432) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960662733) (lf 7896134317226884448332) (lf 130306960662733) (lf 130306960662733)) (node (lf 2072813) (lf 124809335013408) (lf 2072813) (lf 2072813))) (node (node (lf 810731505810817156) (lf 126452897726492) (lf 7231979448788838760480) (lf 810731505810817156)) (node (lf 134702591025301) (lf 6040485916) (lf 134702591025301) (lf 134702591025301)) (node (lf 8855446076609906933904) (lf 9150621001731984375886) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007157) (lf 138003474939984) (lf 2007157) (lf 2007157))) (node (node (lf 270363) (lf 1008908580038639674) (lf 107764890763326) (lf 270363)) (node (lf 68723570810909) (lf 9298086850338686091310) (lf 68723570810909) (lf 68723570810909)) (node (lf 16913268957) (lf 138546787418202) (lf 16913268957) (lf 16913268957)) (node (lf 17114808558) (lf 6051198666989325418510) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 122887) (lf 3162439) (lf 6125057704176870785044) (lf 122887)) (node (lf 12416524455) (lf 131948912263175) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 918836584605384762) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 1022431474555158548) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 927820697673220230) (lf 3539315) (lf 7969714100451206758426) (lf 927820697673220230)) (node (lf 8781505959783715651726) (lf 1080959575597105180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7449747535) (lf 1117004865827717196) (lf 7449747535) (lf 7449747535)) (node (lf 16175194287) (lf 1022418281623388198) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214797333) (lf 927837189676056622) (lf 990888686051000356) (lf 2214797333)) (node (lf 12819259543) (lf 131948912263196) (lf 12819259543) (lf 12819259543)) (node (lf 12544308436063486623764) (lf 6711623764) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147495) (lf 7010402336126691033100) (lf 8121147495) (lf 8121147495))) (node (node (lf 516111) (lf 112156226453511) (lf 127556637229126) (lf 516111)) (node (lf 8523341871) (lf 1116988373153300526) (lf 8523341871) (lf 8523341871)) (node (lf 8523571279) (lf 9371981940512506298464) (lf 8523571279) (lf 8523571279)) (node (lf 3293449) (lf 5903651735997144842254) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384583) (lf 3375445) (lf 103364025614356) (lf 1384583)) (node (lf 11745452195) (lf 1135030260326170720) (lf 11745452195) (lf 11745452195)) (node (lf 14564270277) (lf 1116994970223018042) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 124809334931478) (lf 892971) (lf 892971))) (node (node (lf 10805715087) (lf 3359103) (lf 990895282449776666) (lf 10805715087)) (node (lf 1466419) (lf 918836583665713180) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 9372081008709192351820) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 15235153968) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7969822190145161576596) (lf 1135002772669693998) (lf 101166881374256) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 1117019159478976540) (lf 12416622745) (lf 12416622745)) (node (lf 118761685827734) (lf 1117019159478976596) (lf 118761685827734) (lf 118761685827734)) (node (lf 136905641107641) (lf 5903651734897633214476) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15033704592) (lf 113256409186309) (lf 15033704592) (lf 15033704592)) (node (lf 11806195463340117327904) (lf 837768493448773684) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 123709622460577) (lf 9372063008604333998182) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227927) (lf 7231844330904412749838) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286739) (lf 3457327) (lf 107761669537806) (lf 286739)) (node (lf 810740302977712260) (lf 136347495596037) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 46734412161093) (lf 1116991671688134708) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1044959917515800588) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3375461) (lf 8559982887014198624278) (lf 10403029131)) (node (lf 1062946280492531852) (lf 1117019160351539302) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 44535388921925) (lf 9371954898024021098554) (lf 44535388921925) (lf 44535388921925)) (node (lf 1663147) (lf 16845586458) (lf 1663147) (lf 1663147))) (node (node (lf 14161207443) (lf 8926167068) (lf 7674638256163890004000) (lf 14161207443)) (node (lf 31339638464533) (lf 1144026463994478620) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595473) (lf 1135020364117262414) (lf 132505178595473) (lf 132505178595473)) (node (lf 111830139851395718072385586) (lf 1022431477776384068) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888187405) (lf 1135006071204577332) (lf 118759604551736) (lf 18143888187405)) (node (lf 9224218816401005428890) (lf 7600977388355065577518) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930329) (lf 9372026971011221946454) (lf 136904298930329) (lf 136904298930329)) (node (lf 14020088513050675347516) (lf 103363488743436) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597587) (lf 3350935) (lf 84672327663636) (lf 1597587)) (node (lf 2751782949) (lf 1135024762768031830) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768226848774) (lf 1080962874132430900) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 124809334865934) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13758472331) (lf 3539307) (lf 107762206408726) (lf 13758472331)) (node (lf 97318524477583) (lf 1144052852273938439) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629901) (lf 9371873843126332932172) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523751535) (lf 16845635616) (lf 8523751535) (lf 8523751535))) (node (node (lf 98966248267908) (lf 136347495137285) (lf 7305793446681575456800) (lf 98966248267908)) (node (lf 134702322458773) (lf 131948912214044) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107603027) (lf 9298239990318203011150) (lf 6107603027) (lf 6107603027)) (node (lf 8121131061) (lf 124809335472216) (lf 8121131061) (lf 8121131061))) (node (node (lf 4228128783) (lf 1035930177802911802) (lf 14765506622) (lf 4228128783)) (node (lf 16980091061) (lf 95664223191086) (lf 16980091061) (lf 16980091061)) (node (lf 6510305367) (lf 1135033558256894042) (lf 6510305367) (lf 6510305367)) (node (lf 3162371) (lf 990873291411587086) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1171591) (lf 3342663) (lf 8560027921910960783380) (lf 1171591)) (node (lf 15637749925) (lf 136348502523994) (lf 15637749925) (lf 15637749925)) (node (lf 7047028807) (lf 927843783457488954) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915945) (lf 15234924564) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1187857) (lf 3424633) (lf 6936714446720102334490) (lf 1187857)) (node (lf 62125695688745) (lf 837768490630152220) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912858300615) (lf 9298167931624653324364) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718415) (lf 1022435873809694758) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972959257) (lf 95666437783598) (lf 104464611000356) (lf 5972959257)) (node (lf 104465954128022) (lf 123152013983772) (lf 104465954128022) (lf 104465954128022)) (node (lf 5973401671) (lf 138546787336276) (lf 5973401671) (lf 5973401671)) (node (lf 7986798679) (lf 78074720927756) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214830097) (lf 1080976069681348684) (lf 1044956074325377112) (lf 2214830097)) (node (lf 17114325167) (lf 9298167915131978907694) (lf 17114325167) (lf 17114325167)) (node (lf 712783) (lf 9372081019704308629600) (lf 712783) (lf 712783)) (node (lf 3244301) (lf 7010456380421731205134) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384581) (lf 3490133) (lf 104463537258516) (lf 1384581)) (node (lf 12550758539) (lf 1144037459715145824) (lf 12550758539) (lf 12550758539)) (node (lf 15638143177) (lf 8265105217603160948794) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 1022405086678351898) (lf 811051) (lf 811051))) (node (node (lf 11879456909) (lf 3473791) (lf 7674701303260138422298) (lf 11879456909)) (node (lf 11289668610479358230546) (lf 102260621656092) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 62128917192783) (lf 113256409235534) (lf 62128917192783) (lf 62128917192783)) (node (lf 132506789224625) (lf 1022435875017654328) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738724379) (lf 1144009971924451374) (lf 7674728336952530599984) (lf 50031738724379)) (node (lf 136901614280873) (lf 1135039055815114780) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526426882133) (lf 1144046255204073556) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905573990584) (lf 990876589812301836) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 2617548835) (lf 1117005966212005966) (lf 2617548835) (lf 2617548835)) (node (lf 1441185969377509408) (lf 7600977391653600460852) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 123709823778976) (lf 9372081028500401651824) (lf 123709823778976) (lf 123709823778976)) (node (lf 3440925) (lf 6936714440123032567822) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3309875) (lf 14765113358) (lf 1138821)) (node (lf 10846892702916925472774) (lf 139646433132549) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 97926090784102505085681668) (lf 9371909858729212428340) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 1022399588314824718) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476787339) (lf 3506533) (lf 7010483406417541988374) (lf 11476787339)) (node (lf 1433647) (lf 1144040758115811430) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531386380) (lf 9150620990736868098106) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194637) (lf 1022418281220735008) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220629) (lf 8926216220) (lf 7231952427191074488352) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 1008919572671741980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085556881) (lf 9150593980134220103758) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 16845930564) (lf 2007219) (lf 2007219))) (node (node (lf 10477894764999764770828) (lf 1144013270459334708) (lf 104466221613116) (lf 10477894764999764770828)) (node (lf 4094124061) (lf 9371864819434403758126) (lf 4094124061) (lf 4094124061)) (node (lf 1117012018962432152) (lf 1035951066443415642) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139104127525053) (lf 104463000387596) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 106501) (lf 3473729) (lf 6936696429023057936404) (lf 106501)) (node (lf 3288670245) (lf 1144031962157006934) (lf 3288670245) (lf 3288670245)) (node (lf 118211393151171) (lf 8855473082258443518004) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755017) (lf 1022401787740766228) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3154255887) (lf 3441009) (lf 6051252716781923729434) (lf 3154255887)) (node (lf 131403519221903) (lf 918829986595848220) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 1144026463994544204) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 1022420480512458788) (lf 7449927759) (lf 7449927759))) (node (node (lf 14429659287) (lf 139646903238684) (lf 7674737335355692335136) (lf 14429659287)) (node (lf 9002839869819446395028) (lf 117653784674332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134467) (lf 9372081009808703979598) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 127558584336488) (lf 7852564565) (lf 7852564565))) (node (node (lf 4228079639) (lf 1116994971095728186) (lf 108864805060676) (lf 4228079639)) (node (lf 516155) (lf 1144009971320127534) (lf 516155) (lf 516155)) (node (lf 8523620439) (lf 1144046255204073562) (lf 8523620439) (lf 8523620439)) (node (lf 3416479) (lf 5903633721598635327502) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204817) (lf 3457357) (lf 96766955749396) (lf 204817)) (node (lf 1400875) (lf 139646433181701) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 8486430117691059191866) (lf 5973352521) (lf 5973352521)) (node (lf 1117024664621465768) (lf 1022405086409916438) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5435957263) (lf 3219847) (lf 91269800181786) (lf 5435957263)) (node (lf 11216124826914795094032) (lf 963869282075574300) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 113813078204559) (lf 1117004865827799116) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 1022418282294476848) (lf 1974385) (lf 1974385))) (node (node (lf 12416393367) (lf 95663551791109) (lf 96768163708966) (lf 12416393367)) (node (lf 1515577) (lf 1135030259721961500) (lf 1515577) (lf 1515577)) (node (lf 5839052823) (lf 1080987063388209236) (lf 5839052823) (lf 5839052823)) (node (lf 66527500640313) (lf 7010429357724455305228) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214830105) (lf 1144026464464650316) (lf 2214830105) (lf 2214830105)) (node (lf 4228358177) (lf 9298194936729743179822) (lf 4228358177) (lf 4228358177)) (node (lf 6510288977) (lf 1135039055815114852) (lf 6510288977) (lf 6510288977)) (node (lf 3211535) (lf 990876589946519566) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646737) (lf 3227993) (lf 8560226080294565445652) (lf 1646737)) (node (lf 12684976293) (lf 131950321729636) (lf 12684976293) (lf 12684976293)) (node (lf 6107537483) (lf 1008908577555562554) (lf 6107537483) (lf 6107537483)) (node (lf 1941731) (lf 1022413882771505178) (lf 1941731) (lf 1941731))) (node (node (lf 14027202705) (lf 138547391594503) (lf 107762474844186) (lf 14027202705)) (node (lf 12148170899) (lf 1116994970222805020) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 963883575995449422) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919390896) (lf 16845832248) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 102264984453258) (lf 98961684070405) (lf 114361021104176) (lf 102264984453258)) (node (lf 33539064487963) (lf 1144052852273938460) (lf 33539064487963) (lf 33539064487963)) (node (lf 66526426865737) (lf 1008923970718351446) (lf 66526426865737) (lf 66526426865737)) (node (lf 1024123) (lf 6936696424625011425292) (lf 1024123) (lf 1024123))) (node (node (lf 11476967587) (lf 1144027563976278094) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 927840484922605620) (lf 5033730115) (lf 5033730115)) (node (lf 827491) (lf 1022399588180606988) (lf 827491) (lf 827491)) (node (lf 3359007) (lf 91268994875406) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 7969669061156398088212) (lf 1138823)) (node (lf 11745435815) (lf 117656670388310) (lf 11745435815) (lf 11745435815)) (node (lf 112163408068740) (lf 1135006070466101300) (lf 112163408068740) (lf 112163408068740)) (node (lf 128108608413863) (lf 720654013959503886) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7453250302387237781643) (lf 3424615) (lf 8560009908611962896406) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 1144046255673950320) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082829) (lf 9372026955618059157562) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517101) (lf 882793496149786656) (lf 16980517101) (lf 16980517101))) (node (node (lf 46732801187861) (lf 8926298140) (lf 7674692299359418548256) (lf 46732801187861)) (node (lf 103916265447589) (lf 1117005965339246620) (lf 103916265447589) (lf 103916265447589)) (node (lf 8855446076609906966728) (lf 1080977167783592014) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1859795) (lf 15235334214) (lf 1859795) (lf 1859795))) (node (node (lf 10478020867438799912972) (lf 102260219002885) (lf 114361826410556) (lf 10478020867438799912972)) (node (lf 68723570860061) (lf 8265069182209072152622) (lf 68723570860061) (lf 68723570860061)) (node (lf 12765696388194831515674) (lf 1144037459110920282) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1139548160517701820) (lf 14765096972) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1155205) (lf 3195205) (lf 7969714097152671875092) (lf 1155205)) (node (lf 7046832169) (lf 8926298202) (lf 7046832169) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 9298239976024551850036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 1022413882368851988) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 96216999387275) (lf 3359091) (lf 6936696432321592819738) (lf 96216999387275)) (node (lf 131404458745999) (lf 95663551791132) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523139655) (lf 9371909871923351961676) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 1044959919126413348) (lf 7449731119) (lf 7449731119))) (node (node (lf 1677910037) (lf 837765197128482862) (lf 114359947362336) (lf 1677910037)) (node (lf 12416606359) (lf 1144031961552699420) (lf 12416606359) (lf 12416606359)) (node (lf 48933972369429) (lf 1035945568885194836) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712114357) (lf 15571116136) (lf 16712114357) (lf 16712114357))) (node (node (lf 516123) (lf 1144016568994218042) (lf 127556503011396) (lf 516123)) (node (lf 1040447) (lf 1008901980485795886) (lf 1040447) (lf 1040447)) (node (lf 1040481) (lf 1035951066443448416) (lf 1040481) (lf 1040481)) (node (lf 3178761) (lf 7010438366023221690382) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869320014184452) (lf 3211601) (lf 7010609506107596963860) (lf 79791760605869320014184452)) (node (lf 10994520702000933650442) (lf 123152013983749) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027399367) (lf 9371873833230728282170) (lf 14027399367) (lf 14027399367)) (node (lf 1117024664621220008) (lf 1130507970141470742) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 3288604689) (lf 3441021) (lf 6936804518712649908250) (lf 3288604689)) (node (lf 132503030849681) (lf 1035926877187244060) (lf 132503030849681) (lf 132503030849681)) (node (lf 8781587041621250719886) (lf 9371981929517390020684) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510992464) (lf 1022431476434206768) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14563877013) (lf 1035923580733145134) (lf 107763280150566) (lf 14563877013)) (node (lf 66524279119913) (lf 136347495727132) (lf 66524279119913) (lf 66524279119913)) (node (lf 118211661586583) (lf 136347495727188) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543862660726840) (lf 8559955859918876213260) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6509830161) (lf 113258623877198) (lf 6509830161) (lf 6509830161)) (node (lf 4094107697) (lf 9372080992216517935150) (lf 4094107697) (lf 4094107697)) (node (lf 1585320401054597152) (lf 1144052852273938532) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227925) (lf 6493974567954688507918) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7379454317793767374980) (lf 3391835) (lf 14765162516) (lf 7379454317793767374980)) (node (lf 15906250917) (lf 136347495727111) (lf 15906250917) (lf 15906250917)) (node (lf 99739700883462732043010058) (lf 1116994970223067194) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958115) (lf 1022421579353014298) (lf 1958115) (lf 1958115))) (node (node (lf 5570207763) (lf 98964972404764) (lf 14765211674) (lf 5570207763)) (node (lf 12550824099) (lf 112155823800348) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461298454544) (lf 8855401038958056620110) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958563) (lf 1044959920737026108) (lf 958563) (lf 958563))) (node (node (lf 102264984453258) (lf 98964972716084) (lf 127555160834096) (lf 102264984453258)) (node (lf 94905178115550791936065562) (lf 7527109347266800336942) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103972048137830297584074776) (lf 1117010363385856086) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072827) (lf 8560009903114404757516) (lf 2072827) (lf 2072827))) (node (node (lf 1351717) (lf 117656804573268) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 8855364995867386429492) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 1022408384273760268) (lf 1859747) (lf 1859747)) (node (lf 3309861) (lf 990895281644470286) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p37738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x324c3fd878325ae3c0c1cc89ad1356336296bcc9315022a0c66c49eb99261fec388876d0ca619447818ef707c20f7c7578ee90dde27aa966c92300fd324e3fd87830e223c0c649876f1dee058c1f08eae99270dc49668c93072a30ca966c37117cf0e8c1cc8be6a5871c443b581650ed91fee38887fb0ede4b0c96681631d5d4b3696187110ff61db432886530ede3abc4f585e725b127ae34586810dee3cb496680f300fe488c0278f2109be38d426289eaa5871c443fd876d0c8e1944329876f0d024b5c96d92e10dee4b0c2c292d8a5874b343458681258601fc911804f14e6289479084df084e27aa961cf2d0d161a040748e3509c213249618d06a5c7175496c52e19e7617842d352db8e221fec96d876ea5bf141c96ec5a31e754b5e38887fb0ede4b5c96dc58f25b3169c79d52d78e221fec3b687810f063bdc328865325960f941ed8ee91e160b7c1e852c38b86171c67d51fb80be081c504d2170f811fee3fd8651141247ec77486ef259a0b8c13d8ec3045e3b541b68126a3f708c411b8ed51d860c7c19d4a098ff61da4323865125861a0450486f723f63abc0b080f51e7617940f551fb8d021bdc79a91fb1e761e0c6258e510a863c5c02284a3084147ee77483930f021dd43c18c631ac6356c1ee91fb24f54b562c087c580be1f1443c4c4b86420ec2504c2810ff61bbc96687691e6a3cb422b82cd0c8e194412a835725860e4c3ba86d70ea2384c01b80dd189610842468a090e6610743c583fb11b63c8446e804d10660fc40a785dd25a7017c28092cfa59e1f0a504c48d25a63abc0798161141201fa969c457029e17742c0850125a321dc967c8c910c13366171807e9897384c79687810d161e0c25a8f170926334c6258cd907724b1c93d52cd9e5a1a2c022803f096a3c5c709849313951fee3c086810e221b5c3a886f30de21dac12880f708d605949658f4105ba0a0413d8e131d8600dc11d92cd0c8a228c46b87fb040e07bc76a8341024e3c2c1de895ca59b113c22a8f211e2e0154022807e8ffb23243fe52cb950e2a2c03f52c981d601fa963d1d507d14b160b2807ea587369c3c18c9316c205bc747817d8f0605ee0be802702f54b062e38d00a57f0b7436382c6a57b0d541a6810b02ae04ea95dc23704094ae607a81e900f6149a1e6c7810da20f3295bc82d107a221a95ac7810d921ea2906c77d02de4832959c83d10594ac633c86750f4d228645d88a0a55f10ec31148e791ce208c3d2c7790f4a1c241bc52ad8a4a2362905c77d076e05d4955837b0ce2482a955c3b723ad4aa60f28eac90b723a442d52a784520b12952c0e9018d4a8e2138614a54318ac370529f84a20dca94ec50709bd4a6e234807ea5331f1402f52978c3e196a94ac6a10de14a4e4558672a5231b0c3d347b78f6e236a947c4eb0dc54a36134869090fb23a443e528b80ee01ec0f151e38876079a445c8db11ba20ca3dcc7b9111516563c191e28b23164403d8594a51348fc40552878f060f2c3d552858f060f2c3d652838d8a1a42940c489090e00ca93fc7790f0e49f6408927b8ef21d2c35a87a4a4f317ec365843b0c4d49de2409252a4eb1ccc60747918d3a1ccc3c843cd879a1ea2453c5fb0bfe08aa3dec7bd114e19ca939c67311b223a445348858f72221243fc8dd10fd49c62428483006549be0178178a4db02742028113006549ae1d686a7051949a615682e4a4cf18ac30b5265913e23b2931c5fd0bfe00ca930c78305f20e4292fc8e110af22ec42b525d8b421a943cf525b8dc2496646d88dd1169495e32b88b2a4ab202c47488b2a4a71aa491652518d5e493e3bc87a4a49b44b4837818f1f2d204691f88e68f771eec408489f91a2227a925c2590549492607782e4a48f125c43e88e910a549160b28372a487096416882a4a48321f491fc8e911b148f645d880e8f8b22c43e2523b85fa1c94087834ea4730fec21f42b180a61874158822a8677010c12181f5041d0cc619887170675042607981ea820f04240838724a46f0bcc1c5523585e20d3a919c0410e7e04ba89bc44d08ae44da918c04102ba01fa917c5fb0c421a4289cc0550802120421e5133848a090c146512fa25e44e42249132a25f113c22a912ea45b1e0c1318690a4571b2c2408690a44b0984912412780a6091c03f400b820a049a000c00b000208e41025229820a0574093522782c20782912c6cd0589488e02a846300fd48868a286dd227d487e0828325024d487605986a90519486e1c18176a43303b40f0521791ae1fea90ac16103d1484e00680030002017c21487bf108f235442352118a2201fa907c7bd11b21e3a906c37f24171c342cf520984c60a4c146838f011e481e07780b2a40b11b403f5203918623444135201820604b28ffc0730b2522b642c86730f7222b28fec6d309c9149647488228a3f147c03b8524a3f7239c47587bd0f6e2364412878b0e0647ba8fcc2f3067147de47983ed23eb1eec41d51f388ce1daa8f8c2f90e4947be3c6866706f147b63c182f9071547ae2df8de2a3bb0dec38191dca3d323ac8f3c8dd104947961748378a3c70be4134838aa3c307541ae83eaa3bf10548cc51dd86fa199c3c451db8e5e0d743ae51d987f6117420e51d78ef605d41be51d59062195e47488e683cf17ec36682290c4d07960f2807303cd195632a807d0cad) (ReplayFast.packedGroup 6 0x18400e804300e224cc08f90472096222c20a843f13aa1b1428386f0a08f24cc020804503a240ec30190429e6b0ecc1de8aad0f531b0c3d44f2d807e010c3798f178d0a0a3a785c77500c2006c037822b145f1b1c16e86f28eeb07b436086230de21dd4285843b2522299c51785b715591dd676182290d821bc43118a15150201ac00b8061003a01c40f689f3019210f4785852125221dd45564f0b8452259402285150b0a27543b9841506824ad455683bd0176400a761c6c10c4927760f689dd25222ab2736c3b306ae0f2c1e78369137225944c6877d04b20ba41ca83e706f2384e292883093bb27744f986c50de2142c53385b314a527762dd85cd14ce28bc4cdc5850ed5222e0208043209e413430990468ff70be41a6477594ce141c2dd89f283db1a3444581ed008600fc3ba8e13007e011434584b513ba27523bac1ed007e011444586470c521fec3c087750d161e0c34c87311cda12d476189dd139a266c1dc927e9d871cc434c85f7137a275c50c8399082a1e3c96e86089cdb07b401f804311161a34709c6ef051d2a0e45d889493bb3cb478b84931c25259e3c0878305660f424aac6b50c291f0e46487c300bd21de27f8581a59e017a0f6d2070e222a0c44586530d02255437b87fb12ce277497386470c521dd438e86d71e5a3abc2c0876910ee01fc2c5815902be394479a8f2108964bac01c8e6d00923bdc0a68f2d01c21a0437b82dd1e1607b49778ec304720c3c504c05f14120812977c71d06760d42975c7310d3217dc19b833503fe0e4c305878925bb224c46888de9e6b110401882dd1e171c74115835090ef03a416f8e350f021e0c0d783d11e151606796871125ce3abc07087510ede3cd422b814f0bba13fc43088c910ee16042bf854d25ba110401783fb1e2e150c728815d02514b762a78f20a40f1c44541888b0ca61a044aa86f713ba4b9c32386d70ea212f47968eaf01c24bac3b78f35029e1774903844325ba03a476a52079e5a3cd422b84bd0e3615342bf887711922184280920725ba159407492ed82ae01fa903c48d087e48e40158f170926481c70952eb9e5a4bac2c5807f01d2132471a52eb9e5a12f422184c31e414ba6156822aa5cf324c4f5876ea58721cc3f2c8d50fc92a4e2c7807e93d705844f549dd8d021a2c027805509be4b0c3b48a9325ba2772460c8dd11821c3a96ecf2d1e42131471a49dd8e36014402a856513ba3cd42aa8f2095270144736495591162a0c549871125ba1dbc377865312aa3b561b6807e92ab3cd4774871b0d1a1a04028804f00a601547368e351daa0b147908565053a15544aa52e5a5c2048c971c8750fbb235c3ee4a938a3a2a4a970c4530b014b7e3e687c0a5bb1bbc3b492df01ea3bdc96e8ee8a5bf1da437786531dee3ba4961807f02c64b761f28eaea587014c028871d06a128c651885af0b6216cc6814a319462346c2e08d869463170c2e38cf8931f34142e68d7692cf222c323865315061c7434089670dee28c44d8898e9527146496e498f8e221dbc68c8a930f021e0c961807f01d6263c1e852c38b164b7a4c7c68d0d020b14388876f1a322a4c34586810696263c27292c3086e4b7a4c7c71b0f06263c2b4843f005600bc0c08e35037a3a3a96fd2df131d4b0e287807f0b164b0622084e49a33163c5c5c51d00fd2a4e388876f1e161c741d98a9317164b0c03f4b8b87661a343408b8a94631a044b386f71116194c541868d14620ecc549836d00fe2e2e07582c70f021e0c68c8ca3077a2e2a68cc3b9076a2f7a549c3b30e3a29a6028805306a928c64458653150629a41b68a3094d31a044b386f70a1e222c3b48f0b06861c6c2b1898e94631da43c0871b00fe488c0288a55156215942e18a3093eb2344461c8c30e1d206e46e881a9377232443b47d591aa1f524c7c781131e36f469b85c11b25263e4c792c11b01263e2e185cd1a1d259e44587fb15061c44534876f06da194c388876f25c21bbc38d868b0d02259c16f807f244601442b28d1892cf194c32387110ede4b841b486ef0c5217dc3ba871b0d161a043c182e300fe488c028804f13762a4c4b3898f0aca137c35a874b077a09641ca82e9146227d41bc92a3114220a2970c78115620db466c4a69a5b22a0c44586530f0229a45588dbd0dde1a2c340858f0b0a01fc6c980e909c2170469b4a6991161bbc3298a830d161a04534858f0b0a346296bc85f0f9b235c3e64d8587a20d3268ccd190b86171c5188d0100fe03a42704d1994aa360403f85cd01d213846874a6991161bbc3298a830d161a045348d9d14aa16ec2db8d0f1b0213842c580e900fd29a644586ef0ca62a0c345868125c629a42c585c31b0929a6534807f01d2171c2708d18a58705641a74c9382c627ae079807e93630144029835091171fec54187190d021c4437986f10eda4b0c12880f7111626c403f812700aa18944f58a929117222c4d8c043008a3d0476186031e2d222e07b87110eda094416692c300fe049c34087190c4a015439886990e221db41ab87810eea1e0c4f589b115360e641dc83e911161e224f5cf411daa184c79047fb95061a044f587fb04a2194c3794a838d021c4432886f1135b11ac3b547fb99261fec346868125ae1bdc4d68a81150601fc0788290935b1e0c7818ee907320f8c4d689ab1d5e4b6e07a807ea5af)) (q (ReplayFast.packedGroup 6 0x3ab23c7c60703da1e3c824880f20d9433e1ab8330a0db202c7c1cf690eee260c49e89710d321cc435e83991f05203e8248777007e010c4058983127a1a6439883bd0d7a41b44c386470d8218944d786230de208441668263245a0a4c267839312ea1e2447088bb101e02ec154506da092202c49e83bd13061cc434c89f3074a23fa819d0bb206606247ba504990163fbe94889929fcf47541f5478b8eee1e2a7eec25923c93e563238ec2905b09cc348478f9e16181c3bb81ed0f1e25741d19291150e0ef44168f95135520b635e825905d20de4414882d117620f440788f324f629c43238ec3135e084416682a49f2b010401f804304c60a4c48f924d008200fc1c18f9183a241147c081892199299e362850b0ded26be32386c10de5222e1e587a88f1f07b4303878f11160c0c0358019002e018402183a3018a05e41d890cf2206068c7f7488b807e010c1318293135e222c020803f008644248a790511f0a0ef40c788f891171ea44b589370776010401f8043111526be035801700c20e0c062804322123fc40d190d28f1f181c0f689af0f1e299a7c1c2591c3f1e24473d23f11cd299e3d48041007e299c3238a9712be24941de924c94cf011453383bf2362180c8d34a678f52299a42ec8bb10b91e3e1d187a90d321cd43c78e1f1eef27cc7b4c3bd077224fa70fc96b137a0ed4736478f80de018400d860f04561a643bb803f00860be41318391069a0a3c0b48a9114ce1d943738725245a14ac2388a590f1e49042cf4a91877e27ca533c96b126e0eec020803f14ce180c8368f95031e44aa533c041007e01148349127031e3e424d7c6070d321cd43bb83b314ce191c548895f07463da470f89ae9ed30e8c32383b30e6a1ddc01f804304c60a3c1668789124a236c0e888dd10660fb2548c3b30c0e1a6439a81ed074627cc54892911cd93d2679a8f77031242fa79ac183031e3da2736c6990e6a1ddc4de8e1f12d52a4601f804304c60f2c1498383126e07445488041204605b452c4a91823e2862533c6071522180c79682cd07661a6402083a30e6a1ddc53390809c3f096417483791047483c4114a919e5a0b341d98699008201141d187350eee41cc533c789061e285647291f507d127ce3bb927d0f1123de2a192e48eeb156439246079076181c3ba8689007e010c14786ef1e1623da455c69b0e7217dc3be825905d20de4411882911d222ec44788ab0c1219cc248848f1c1123de4b2867f0d0e01ac00b8061018a24cc27081d113e6225605d8e1c8c0f3c2c303488ba09244140c78f828c0f181c41dc03f00860b74130828e8c0f181c44a883b11152256035801700c2010c06292df1fb9202e39f88948c0f181c41d880a91871a1437b483b92ca0114540803f142a10544ea883b1fce12d241dc4811e91181e01f804314ce23dc540880b118622544c6860703da259479a87750c8e2a4435c806f00c2006c11585f7059a445c8af92df225a259435c8895131a445c392852b00d6010400b80611cda03145568fa51c3e1d2c4ee830910761c3c41e88c6a2bf4b3c3b7511785ce0be44dc877d04b20e541bc82a71d3f48f44144a679016230c3ba803f00861bbc147829504c622541d848c395021cfc50a841513aa011401f88c3096a12044f985c914a5230e3ba803f00861bbc147829504c60ec2405c1ed12ca3cd403780610eea191c00d822b15220114540801d00e2202c533911711861bdc8af86c5053a27cc21f916f098a45b2461c965059a225446187391319230e31485f70082011444a898d25e24b7c81d8e9f224e39b44ee8309067a2ab441a87250e96234429588c2a5e322543b7898d0bee00fc0218045259e0b9c17c89b90efa09641ca8379104623a444786090d36275425a868f25df0ec414952cf80da0064030872506a2156c09d5203a4061c3a88bca67150222544c68739259e2592533c77512ca1c9c39f87650ec6263488b92cf03aa17c453352cf83da3cd43ba8629150217dc01f80430dde0a3c14a825704c60e4c4dc877d05d20de441188e9111e182434d89d51fcf141c7a4c0bb13e5202e4058a14912b01040218894901707b44b28f350eea191c3148a810e6e4b3c978880b007e010c47bcf170ded202e02080431016263444ac2f125dd202e03582cd1522259435c8061007e005c02282031016275444a84b51fce12040644895952223dc0358041007e00d400b8061003a011403889d5096a12044f9843f0192402c7d68f49084a051c0c780d92099202e39b85f70d361824447889511d222ec405886d054e09644dc893305f2047c392852b0a954bc639f8765131a4b7c88bc041008a40ec1879116a5bf074449952cf83da259479a87750c522a0437792df259e4bc2979c8e910154bc6020803f00860a3c14a825704c60e4c4dc877d06f20b9c174898d25df0da419b52cf8bee01ac00b8061008a4b3a96fc7750dde25943148045150217dc035803f002e018402181ed0e7e3cd44c6828f052a095c131839313721df41748379259f208c474888f0c121a6c4ea85070192403a3bac77500863b043ba804515023c54903c6031e7d45461178ed0a09f4b7c02f47759e161dd2826c05f25be02b2823c6c50a161bc2785c06d00d607824eec30f06220f9a445c043008a45423bacf0b0eea2a444ee873f131a28540228a810082) (q (ReplayFast.packedGroup 6 0x19643b953218d4a1e6298fc09525494c7604a80c6a637042c0bb53198a0a120426d53178da21e9a98ac609261f151497fc86f112d4bae34e8786a5d307448a052bd84b20e7c3c492bba55a0df2951c0eb01954a4e07a81e2a43f3fb40d58fc4a43b1cf43b6520f84a61962906c8651101482639685750eb147be20a8608a3bb1b3c3d3504d81d2032a26ec68309b93f761fd84409e6b15bc3ac4d19809a4c3a4f5c037209925563bb92ea91d31e0c90448dd8eee47ba04cc04f0131235e00f920e91ab146c68c48d188ee4832467ca692579232601f921c918f1ddc8ee48c58e9e4a8a45fc5f925fd22ee0c88f3491731df47ee48b18bf22552457c05325d122a612889ea914b00ec95d489b82ba487a448c08f243518662fc861886fb1df41be46098bee1822090c039024118562fc8614840f00ec10342058076081220cc03d0831105e01e8416815700dc05540a7806e029a054c037015102b601b80ac8267012409941258072049205ec0470179086602582188437012c10d42178096085a104c03b04110876025821c824700e4091442b809a10aa216c04d085910a60268428885f013421746178bf2185a3f6c8dd0fd921a646e8868911b2374448480991d22022425c8e911351fde47487f68fa322c43e8484191922102402c8c910091f9e46487e68fbf23243ef483d9192212a410c83d10411fd641e87f490df22344374859911a21623f9c88d0fe5224e45d9292911322ec45c486b91a2233a40ec8d110392196468886a908b2344449482f905e2112428c82f10c9213e417884e85df2224177483f91122292409c8891025201e44488068fff22243ff447f91ae11fa3e3c8d70f8d1ec646b87b0902f235c41f425f91aa097a3d7c8d50f5d200646a88008e1f231c3874815918a1c3a404c8bf0e1d19ce45786728f9322a4339447f90a211fa177c81705dd1f1e40a82ee84bf202412f405f8f92017a3e0c7c700bd1efe3e0805e8f6b1efc02f40158f6a00523d9c7b300291ec63d88014a627105434d87370932028414981ff0c19499e35685f924cd0de63be837886f71df41bd437f8efa0dfa3c3c7770f0d1e363bb878c8b3f1dec2cf460b8bee182a306c5f70c194be602792f8a5831a8c960516f8bfa45ba3d4c7810f514a9602792a49d8717ec761512b8a0e44aa7f7c6a11fdd181e350860683db1dfc0f652bf84c24afa948c78125210ac612282b0a473015491c526b84c649aa92ec77f24b948de3c19236a4530104914400b8082002a115c0530455110602a8440888b0154222443f80aa10fa21ec0550879110e02a84428f571e043d547a78f021e9a3d6c7810f590e463c183908f3b1dfc3ce40b3807e02ca0fec5ff03f9101e2fe8406825b01040964129808204a2064c04f0191033602780cc8c4f17ec31352018082480209dc0510275032e02780ca818b013c06240c7809e031a095c041025504be020812e8c4b17ec31246238bf6188a107c043041d106e022841a883f011420f441d808a1072210c04508410e2e3c1838a871b1e0c1c6438f8f060e3a3d0c77f0f411e7e3bf879e8f371dfc3cd47998efe1e6297ec04f25f94b963bb92e490771a8c41d48a780a6229a8ecc04523b14c460ea91128f5f1ebc00a530f81c6112c43b4099818a025c04c8690a2c7017c09087dd0f8145868b186dd22c14c3680c81a322014c2e8bf91790eae459a984c4410bfa100c3924f639ec6406c0c49082a60b1c9408a930484df1a24137826d0e4a4c1e29b853900654c16344930491ef052c01e88f6a60b1a1c04f9262a60744948c183e522d14c06017802709154bfe35a8616a5fb03ac26892f8a5f71c4c3b552f98132031a97bc26907920b1a97ac04f00a60b12978c5bf0b963672972c77b0ef236f2957c6c50bf6191c957506ba0d64b7e02a8566a59f17fc344820f051d4b061718f94a2bb402414e915ca22f0db488b5127826e449a93ed27d07ca43740c28f86a4fb41740c190e2a49b158c91fc7150edd483e0158489258141ae2b38563080610fa7c9cf9320d6063c89451e582c607aa8b7c46108ce101a549c58d15253dbe0c1818f1edd45b60ac81570edd457e2c58564a29f163c2f8512b8d8a120427051278b16159a88bc36b00fd4416329836b0ed93e967e38f4303123e92881d0c9213a06d47f5506d803e00840bc504983a207545ab4fef8d8a141c37b4f958d8a143c37b48238eee208a7c1c73104b20f0c35e8e1f8eee387a7bbc7150ab61dba736c7310d321e263bb8788904b17ec7ca4061907601823c7d14d20ce0c3c8c14607807e011428a84ba80c3181c0f680610f1e202c7c18fee8f1f181c39a80610f1e17ec0f683a3104a25744af86991eee4a444b548db83aa3ab2412c607074601843c781ed104a1ea446d89bd076a39b454348db877a3c22412c78f0d12010c01f80610c0e0e8c14782cd0e6a1ddc02083b31c9e3b0418783e91066237446d88250f123f7434c89aa901f00fc021829280c31e3c34485fb0c0e07b4030880e9e17074471c8dfb11170624737480f807e010c405888b130624f44c389930d321cc41de89f307260a4a030c60707461cd43c785fb03da222c4078061077a25744af8699152101860218ec10082393c1878ef507463c04035801700c23c241c18343018a3a3473581b51c65203e49b8f0b03a2) (ReplayFast.packedGroup 6 0x176c2ec91dd28f6164c8e453238da20acc3d64b9b8b722e6a95cc2e504a2094c3b951fb8cea1a0c25b51618d524ed227bc4f722a717540f2494b8a4a251641883ea89ef4ae416a82d305a24c5c8ee93632916252c27b81dd03b6523c1238255049a458402585db239a454c0f78ac50c6b00ec31a862b23f513de03c82d505a60b4489f922109de13dc12a8249049e25144a4911b221a44240f794852665252ea4592b905a24c5c8ee93630dae52340ea913f244213bc2eb894712964504237931100fe4c8c32e548da9164ae49b181d52919523e1f285db2315523603b86d70cb24882a45d2b905aa0b443d5931723ba1b5c2ea851f091a0754a45852701d603c47f68f81010602ac3e587d50b7a02f2a45c46d08be11ac8a285612282159c38a876b0686446c3ab8bc70b622e92a44c07d00ea149a9c8c62b08314c463b4865ca5734c5c8ee86d70baa4e44a3d92b922f211ac29380f526214e4698b86d70baa0754a40948909f24e42a44d31703aa5204a4586d70baa52242799390a9171b5c2ea84ef27234e4489f5489a62e52040ea87ab0dae17549c8913f0baa1b5c9c8854d09ee175c8a0948905ca01cc07780e91f023fb401b8047010602ac3e787cb107a1f5405e81c32142157489d8343069610bc88d910d042652143e1548980f208b412882530496091488d91452212443401d81ef009652143df87b5242e2004a43c2070c56086aa42c149028641148509483820604a29c8c0f327220b92a40c1d50baa0794889547f81da479292dc69524b551f622787c2a57317542ec92b9222551ee07b852700fa0b92a3cc6950e6a0e8c3c454778d9a08a4312547587e21b84a39c889106d51c633d868f05191e8635387410f4112ae24f84ab0d2151be11c803b0092050c94c546d84aa11bc3b4865ea8d7228440a546990c21f9e3f3813282230444392546781f6048aa32c2f10e49518e0fc820ea8c30484a2fc009014d51762ae813aa8b715342c95459820a04a2a2bc33f0e49515604780b2a8a7026c0bc47e38ffe1f8aa28c2fd006502f604180bca89f023407280c68f4b195c29287a4a89b20cc41891e70cae1e92a25c72106a151263be8705112620a447787a48e0b1c143859447a49e51168f48378a887092c107525ba4b61e1a9ffd28127fd4a6e022929aa88321ac3ad543f8e6e1ce43958c0ea87b05bc0cd543b8cc2493aa1cd203117150de3bd87791b7550d696e8608a21f0354069910ea86705741908372a863038406b8fdea09700e401e803b209550be35e82591c3d218e22b8f28907f20fc4314ecf9e363b3c3098f30a85b03a41598967013150ae3ff87c0a85307445ac542785660312a12c1db16c5508e9838562a6b31cd49ac52658e9649ec93288b0a8431c8c2b1541f84b20a9aa0ec08d01893f7622e8fdca8371d2c93d9335283321ac476541785ba0f42a0ac1ef0409504e72683111d7d50461d1878aa81f0e841f5540b84c6502c9f1540d82be04baa05c717071d4fb617c93ec86030c041c7540987be446aa03c8110f15501607380caa8071b2ca00c2270c4d4ffe3658690a7fb023c0bc53fb812a05e29fcc1b51fc94fde40e8314a7eb047c18a53f38e521e2a9e6c2f907964f3494253b18d364ec29f8c2e9072a0dea9f7c07305c94fb61e4826907214fae23b8498a58715fc07d92c302654fa608f854aa7cf044c29d802b02f14f9639e876aa7c71a9c1d6879aa7c308a41aa53df891a16aa9eec0dd0a024f6e96b80aaa7b31a743c653d7874a4f0a9eac10b02754f4e0bd90c0a64f0da499348c782ea0edc46352ab84b24aaa9e8c1e502f643329e7c6cf25094f363428390918f0e6446353cb8d4e1e6a9dcc73f27714f26365843b0c454f1e08f8b70a78b0e7445c532785e24c9a9e1c7330f154f063a0879aa77f1cf43b753bd8e8e27d29ddc2fb04554ee61b4876ea76f098414842c784c20b1a9dac2610d214ece0ba837ea763105430653af83aa07445a94385870a1c929d6d2810d214eae137838ea75314149d3c48126d31b2c9b453a5811a00ca9a3c735268d4e8e2b78544a74318a4312539f874e1cd43c5539d81761afc153539b8e521ccc6b55399901223629cbc07d272b01e42cd4c9d8d1e0a4261fc0ed09692fa65f48c3f073632725f4c3a7073e2fa29c9c075272301e40f1538f80ee106a9c6c3a905214e2e0398528a7130bcc19a5387870605ea144c2890d214e163ee87bea70719943c3538185d20dfa9bfc52d0a894df6131838aa6f70bcc3925379876e4d4a9bbc58109f94dd647587b70f0d4dce34c87310f0d4dc604b80cca6df098c91b536d82c201fa9b5c49311c61fcc0cd53698876136a9b3c6cb0e2a10ec31187630ac14d961ff841aa6c71b243d3536183ca44b29afc62926bb15ac3ac535b90221e229acc11f074e152c3c4935790de238a9aac0eb058d4d4e3c492ad06f54d4620a8545092a4d3e42b886ca57b05ac95e534d8b424c829a5c6270c46092432f5349834242b29a3c3a70f114d1620b882f00bd4d0e23084630ed54d0623791c4a67f0254062533d8e7a4874237876ea6771edc466533982ca166a99bc2550cb14cd6395862d0eb54cce3e08807042d4cc60ae812aa65f09a41c5532d812a03328f7c69b23dd4cae9208788a65300ac06253278e7e0cd2992c1330fca1ed2991c0790b16)))) (q (q (ReplayFast.packedGroup 6 0x3fc42a1832f1f654a5e0ac855d130b11842cb497b80963fdc1a28ffd0692013480892011f6625ec80a81590aba11842cb91d90ec6403c19d8985203125ee9008fb300963fdc1a28ffd009a40444bd8543201e117494b497b80963fdc4bd830f06763fc294bc04d1c6a404291dc249252d29fe3ab860314fd38d61fd841c930b3fc4187860313090d26a828fed02aa012c7fb804d202238d4719834b06920d1491d9503027554160258ff706960d1480483db1ff9540e2af8724aa030be41a754ff8d520a4a005c15f001552f639594bca9fb03bc07b84b4987f03d461f46ed81ce4cfa374c6ed0dd21a42a7dc0f323c953e620a94daa9ef16ac2f754f58902141c9b454f38e7a4f8aa78c6c10c8e1bc2a77c69f0df70eac9e046f98df619d437c54ed8d42145437848c58bf22312a75c6c3250953a60aa813aa9c71edca3c54d18f0e4cec3ac4f3d9e7a4a1c56654cb8c2a1d64211856b0ac118f611d863ca27b075489e522b909623628f8c8e111121b7a79ec5cb157d2b2e21d8560959318ec3ac4ab7844e00ca559c5fb245523a60ba90fe91631e0c8f84815a56623cc927479384560d322a0cacb071b150479e8815156a22c45618abb0a82497455b84150d361c5ca658793157e14bc23b88e90c1a223c43e859f02d20e341e594e091d323e40ff88e8902b5344458874115660ba43be8ac31576150492e8ab7082a1a6c39e8ac929c617dca658793157e14bc23b8809111e182431d8815158d53462a08f3d8d4e1e7a2a0c8b10e7a2b241c98ac30e822acc55d8541075a2ad22a0d4e329960ba479e882711da150456394d1159a0ee4a6bd24f0cda0de22a0c2e90efa0d742fb863b0d261d6c46988cd1506206c46086090a820c52a68c7a90766534455f4f3d85d21df41ae94e30bee532c29fc81d10d627d418a853f0eb92af63ad886b116d205631494cb0bee1a6c20a862d102a2b1442b86c1092a139c37848b191622b1c55f85cb25222b32458d4d71592538c9a68ab729961a5c79e879b158619d433d863b15762afc20a852f08ee182444788971096216443784950a8a139c275856f15722af426d91dd26d2108c56688b11589538e3a394ed15893cf6a6b8ac91e7a18ec5614f3da9d62afc55d852f0ef6535c56494cb1e7a53a456283af27c62acc55a835d05d2538ca76c74529d953ae3148abf157614bc3bd94d71592532ca758ac529de0ebc9f18ab3156a0d749b18acd0e8a0ee43ad9419249d53be35794eda6c62b32a75c62929d32b243a385f929960ebc9f18ab3156a53961ae82e929c72304466875aa9af4d3455b8abb29ae105456154d7a69a2adca6b869b1585535e3538abf11f223eca6b8ac729ca2af42c292910ede1dac56686510b8e2ae42858a67115217c2a6bd34d156e2afca7194d71585539e9b2841b07f61582a72c5c30b822b348ee8ab8a9af532c30486290c562b143b5858529ae2af2a71c477112e216424a84eb15724774a70c5cb1599537e5418882a9bb536424c54db8c121254a6cc859112d535e9b185c3159947ce210846923e553562348420a9a74cc43b754d182ea4fc2a67ce1307d153363c09464a9972b0c39b8abaa96b52d447754c983a20efc8fb924ea98f0bcc8fc833302ba04a2a62c69529870e943c654c1911a22d2a20d44111d952fe31d860b29761d6aa5ec63b0c1152ee44688cca973058c94954b78cae493aa5ac8890dc152ce1b49234a9631cd41ce8788a95f057c2c954ad8e661e1a8f5d1eb1b8952ae329806100fd52a628f852901d61392a53c10d021e1d8c3924135805a009c09a9422a94b0c3c10254a3821e043439254a1811a0394059944f018a527e24086d322c1527636682c2a937039c0f0545d82b25172a4cc6750d0612d225dc4bb0cf612ca257c4af09421a42a4bc2ff04da0e3aa4ac15b0251210e229830f09c608143ff88428433184c10c54939002085c14b80c4a92300dc06e87b4a91b036401b804901f61efc3ee948ca91f063c056548d831e048aa45c7cd01554fbe07e81830245443623486a10835204e2f086f68fd3213c3f444e38a860fd420b44dd89ba138a16bc7c110260b5a5cdd31705c918f6025803b03de18d410c88010ff21ed431e82068fa7105c41787d289ef13dc88682d1262e47742de8b9aa21b454c27b86d70baa443424684f3262e4fbca45913f22ee17648e493330b25522e2ea91dd0a3d4fbe03b807d05ca444c8bb85d908d645e2991c0f70a5144368a984f70dae175488693ef0bb6176498b9323291601dc03e846b05ca45daa45c59300f201cc172917d22ee521e2548528a64745e48e48f33264552160788526a7df175488980ef27de44fc2eb9141262e0b94a40c07d00f2164a9f7cead262e4c8e077878105ca51ec13a807d0d9e12ac294510da2a61b5c2ea910d03be13e48898f81227e03447f6932323ba51ea886d15309ee1b5ca40910d03aa3fb40de81c3219a4284085931702764cce03c93eea21b454c3c086d70baa03a499182e504a244347c48f811c220f842ed8f8f1f360a0c139947b09a21b3c348510d81d21b5c99182e5048a092c129822d22a64ccc0ed914522124434a4287cf01560204062533381d21b5c99182e5048a092c129822d22a602b43e79333228a442488694858ffa20140f79486a66703a436b932305ca01e403e84f70baa) (q (ReplayFast.packedGroup 6 0x19fc2fd86f32a7b54846df863b1b89548631686331b8154562928818a72b27940448751075e19fc34385fb0d4e1954a9e865b00f611b423483730dee0a0425a93952a422fca9cacf2b1e2a124c7084e9b804e02ca4f2c0890ea217eca8a8e9b08d627949ca865aaa3b180c74e550786ba54724f2d5151d3611aca8380890ea20ebc2ff86a70b36503403c8165041e54b47568f3f0cfe279437982811dea393c760953b1c220c3c0c78adcaa8301340248e609d3754540448751075e3a6c03d807d08da0dcca9a4e9b81123a6c2ba8f329d3717f420e95070d4e0ebca8a8909011219fc344954100de01e4aa385712a7a3cfc3ab8d3d2a86551474e8e97024e094412683431d263a54748954b1d35551679f867f0d4e5512aa5c2c30c060a6c5d7553d81121d442fd953caa93060c7465547aa0e02243a885fb1d4a551c798953daa7a1952aa3c67f0d4e18a4aa2c9e505c21bcaaa0c5fd083a1d442fd85ff041e196caa08ea51e223af4798860303b62caaaa0c5fb0ea2196c2b8953506e6055caa18d3d1e7d34fe0ab95429a7b17ec69f862d1a79541e35383af2a2a242404487510bf6541caa055438e3e158aa8ac0890ea20ebc2fd86a72a2a541ca928ff12a8347940f5807b00f2196ca9acf3f2a633ccc3ab8ef4aa430d7477a551581121d44353953f2a2a3ab43a885fb0caa279479f55158cfe17ec37886f705c24c56237865a93cb27940ed92cd8bf64a6e5b2862d16b927962fd86330c76076c5ad492586fe19c42cf49218bfe22ae127820e90771a6c20a9314905f150c78a47b19e2a150c79946359d3a150c7524611823e393a0eec2e30ded0226a98952d10760eb41d785ff0e261a9c044861100ee01d403580cf1fe2240c107876b281a24243d8892320963ab40ee8ec11e7e3c542fd84550c0608ec5ae8b5b1242017c31a882f1e56004c45549238bfa10723d8c06b1fe21ec2484c06b00ea03c407b92ce8c231a9c1d7883b0c2254c2481c5fb266e483ca8548ab89e61062308c61111b50226389808903b622ac3b695071d5922ae33f8653115601ac17192cf11f703c437b48ab8c221ec60ed8eac8c235494a8a408987260224328865312464b34166828105c60b7437787b10bfe17ec115871311f6240c4558925124e242430849038e2623fc481890907f123ee38988f911f6077c484d11722da27943b748ab85d218a412c83b50d720de4455852510622424a25890b86ae0fa2484c6870e2601448b6929b00fe12d448547b18bfe17ec11587131212241c3d8807ea59b17fc329820f0ca219fc34486f7051e00fc25480f10166545400f95209247194c328867f123e248c96686f7259e03c4a8a9521a22e542a966c9230bf6247c2ff871305c60b7403f822b0f6345b41b6944a81130e4c33f86890bea17ec389876d0ed61bc437983572a0e54bc0b2846b059a0a0417182dd03be0fe430887b12a42022448f92cc8f632424483950c81130ed40444611924a249c03f43f991fe240c03f41df91f223ec03f40898e720ba4318862f0efa096435c88b91052209c292923d103a20c4152941f062a0c4c1f3804b042a184401c81470c02077c4fa88930f7e03fc1fc80890f6154c6a96883b0d4e54c45af95350bf654eca9e865b00ee01ec237846d03d654fe7998f2b0bba3ab2a9ec07500f20b8412a81eb2a1554ee33f85fd0de21bcc79f827b1d82180c78a9539894654de232841aaa6b17ec32a95231e7d54ce3158f3eaa6320ec0ed92a8aa5f0b8412a86f2aa5b1c4ca95c6a70f3154a60b58c7e93631c844d855038082540aa93cebf1c9a0c3c779552580d601b40f555238bf62db65af8b6d0c562d9aa90c1d51d55547e0ae812eaa3b17ec5708adf0c562b72645c5fb1ac635bc3158d6896ab23ac8f3837a90772d5441d8c8a9c1b38340c78e4aaa3748ec3b855199de60f9477255178bfa3bc6233841c9dc73a9c77883e51dc554265a8862b16a5541ea84816100d607aa41dd5071076545aa43c0f1290d54360b2807f04a25432a8bc3b91e115456389950923ca1dbaa86c24d051d279639085fb0bfe01e40b288d784560d4241dc67f0d0e235c41d933d0686279453189ad09b6263a9a1c6510de126b6389846d1359298e389934293cb1c7c2c4856291af19fc343871f00a2013c02a856909ca288c2e689e490771c4c35387990f460eb41d783930cfe1a242fd85ff07a2298c90e876f2a1a196410782dd0dee20ec14784a901e21484059807f011a162c46b4a638bf617fc1a0836b041e545416682dd05b6445c5328a6312321ab43a594c8aa2b19fc344828f058a00fc0729116aa2709341075511825e393a518c8ed24f5263e3d18a31131d5436389876f2a1a4872a87ce971d220c3c71c5507875a541aa86c07504a64794a85cead1dea0f9477355099fe24852645c3ad1916541e57881e502f60744737950582da31da645c67f19161e9c5ac4c8b82d6322aa81c105011e498a91dc5fb00f601e432c4ff180ea03cc07692ce99170eb40bd8e8c96ab0eb45aa8c8b02d607940bd81d11cdd29fe0b593f0942703dc293497b9c260fb23e2c6af0e8a493a197c049065e3f121a4c7c50af50cbe0258ff7009a40441a483451ffa25ec39f9297202a284c231845d20320cbc8074a138e7e012c7fb804d202238d4807923b20320cbe3ab8a7f1426) (ReplayFast.packedGroup 6 0x11a420e555987ea184c21541dd8d460772aabc15927a94f6e01f80ed00fd13f622880d70926020c9ed84fc89a3134426a8690aaab11241fa8429082e205c42448b98d9e1eb23d0c395076a22e226cc7290f11135e1d787a0856f135c26c869085570aac15b8690aaa71234059555181fa0c3c090554f88d2197aaa6c1ef00962822aa5c8070435552609192e30af5551601580c8aa77057c09451ff80ee47fa902c22b005203127a8c0f724090c9e193951e917722ec7a881871ea954be3a0820e9cf739ec0c981871bf1548e146829301de02ca899d133115e0d3aa47c0d9291d54861b4951eaa1b17647985509812a498aa83c1d52a122d3a6adc6891ab50c2e1858eb51dd60c44720515181a638aa6adc29328c20a42670c3692a8d336e3198d5a984b17ec66d8c25082a338466ec62b19b9336e31d862d19b610546b24f138bf630b46188633185d3c3e7878f1308a23ca2758ceb122a23afaa46c14f028e3922a0ec0e5283939ee73d81851c09520e04280a69db33b6477583e31dad3b661f083e51db151862ff9442a8bf057c2cd543781c603547154eb7866a0d3c721c153290530e60798bcd82b607aa186cbcd18710c2e1868e43061638ea186c30d061e3adaa15ce971d320f7c74a40898d4e1c4c044879aa7df12a405953958bfa3c42758c23b046a3ac2104d42b04113aee01e803b1d753c3e22c84551e1d4cf60f78a08a59b4b340c881871c6d4b3672181831cf54aa60ae9458a48f03640708e089fe31f74a304f11895a107a767c0e905660b92308c6111c0a063c721461183221842762c341058d3af600f806301652ff638f85610cfe1a1c26d8e391d463a84752863517f9354e192954697df3ca42ee8f30905f02340644611832637d22fac5f51dca08c476845f5847e08d476240ff8bb6176479140898bea03fc0b283af2a8e022433f86870d1217ec2fe87130d4e1e649a685e1281a107c41781d91ba238f41b9806700de5434059808d09c210fc3084aff9d46060c742482faa8e17f420f85fb0b1a16143b484410c23393c33f868709b63b0478a8f3f1e3e3cac30184c30c2103fe6a983af0bea02242ea87130d4e4d34a8f8ebd0ea21dac7568e4f1e66051c2fe841f2a8e20bc07f8ebb1bfa150c97080d910ea063c3e6945f11ed24260c180fd11ed03fe07f882f8bfa107c0a3890928aa3c542a192e110ea1f749f78e8c81ff17f420f882f2a8e547c2fe841f20962fbc595891115aa2bfc59382030d363c5423b814708a64b8447b887901fa03fc94c859f01b2038492349098cfe01dc48481dd12053af66a98ead075e17d46e881d90d4e0224a8f85fd0e264d3420f95470cfe17ec2ff8ff1208e54bc379843f06e60a0416e813d02ae08ac72792a917de17ec966882f1d7a3c44767860316b54b362fd8b2d165618b459852a99e623afc7348f131c1e3b442298543045e52327f8c3af0bea38f40ec80892a3e1c4c9a68e4f1fe2480e4f28f3e9fe3063caa494551c2138f603a807306e5374603d807d06e527962fd89e49aa717d41d786a702c2325c0f04bfd8986153c674461197fa33bc08f8b188beb022438986a70c2217d42f187988beb354c3538713011218446b38f231dea0eb41d7934d0be9359e2f287989aa73bd43088089075a0ebc38986a709ce4d3479985f582f619fc3d38a310bfa107c389876f039617d264dc15503c1325e0358ff08beb0e4c33f8f151c9e3a342a18c970de217d479f4c978cfe17ec49086551d821bdc187828115aa06247084a5f966235340b78c669463056c09745f58bea17ec52f8757184a354ca1f8a31192e30e46f38dad05d205bc08f83b9187b0dec0cc87f3105528c6a1b862b1b6630f464d8ded0a5e0ba41dc874b13ea28c26a9d4370bea17ec6488dd1186236946ee82e902de1cec29783b90e96480c1bd4c258bf635ac611cd5f0c56359a308c6111de92796a9192cd108718cc31d8b5a8c230ebc61288430d4e02243088d531d5a27946114d538cfe1c4c37887990bc254d2612cead13ca184433f87130d4e3094379953b0eda393c1408bef16bd309675689e5108618441d78c238e261db4727950b14be2fde1408bef831e38425e6c62b18792d46617862d186d27964f28eac94c304140964a5faa0e548a4f2c3af240239ac096810503423a32421cf3f0c2318441d780890bf61c4c3538799269a248c421865b04a6542a421c9210cfe1a1c2fd85fd0e261dbc2f08585281a110426d8f151d823c7c7958e4f061e130c5f78bfd082a2fda308d33d08d2118c236846f00fa01ec1d789210cfe17ec2ff86a70caa1bdc14082dd025e08ac78a8ec11c223ccc78f8f2b1c9e3b4c11c849303de210a044c08925510856232892283b317ec12a865b00f60dca044c9e501121d441d786890bf617fc3539545272a2d440eb81d914be551c147825128660dcc03d89232096184431686370c7254846118a611aa61efc16e811f242e08ac5e68e3b1c7a085410346118bf630943088d54aa8f17fca89553b8e261a9ca9d879894bf02244f2939516a207640eb954503960ebc2fd95312a16503413d8a5f184a0d74701818f1c81297e2fd85ff0c5a18dc31c95211846298452f87bf05c20b741ae921704562f3475a8207042a3b1a5a8c5fb16a218b45a75395a72a3cfaaa2d39513ca022435382811e7e))) (q (ReplayFast.packedGroup 6 0x70c7f04fbb835a06c47dd567d831642f2b3dc26305e60ea41c7536f87524dba947c6b1251d59e631986e09bd714142704dd79bd6375c3168de09bcb18ec6f25677811e12d2a6fc737082a537cb3ac52f2cd559ce0b681d1204559c60e89034acdf4cccb28566d9506215c98954bf8d2652fab35c4770b3d59a604980b2aa47548c0478292accf1a4c31d94bd29821b82b32c809111d537ea6f860cacc719d434184b087fb0ff420f56618e6e1a4c31d852f082a11dc30494df0b3d429e35986e09fff3ffc89081a9214d16561e48594a4df00ac937565f82da4322b2ec05f10a213eab2dc077103701ec0f0475d8e9215bc3ae431583a20c541f5881b1065596602a84390065595e123822aacab390c19b484b909622cab29c1590275594607981e0ac9f08a4a4e518d8c6637528c3c11102f1416e8c6905b0a86461ab26c52f0b3d1016202853aa78f4f1c620564b85864a941655649844a0b02468c77b0a5e2302339c4770ce6224c959888311a1591e12a84630cbd591635186f6ac870bc41059636ac8308a4a3b834d0c520d5c3ad563f85a252d2b1ed12521d6068c800563b8c76573ab1cc62903fe58cab1bc267044a07f2b1ace6d11b2149432b87310d324d4c1be87090cda493ab19c6990e62182ab18c7450e5220cc41887b70cae50ec3c455cf8d66573ab17c22703f9484628b9210a92f587ca4b5441a8821f12b16c2550cbd52d635786930f8a18eca5a562ba50a1a14b08560b91b219b4b05562984c647b2b13c2610d461a42b12c46308794a8616892a0ac471ae431595ceac430be41c754438d5253fca218290ac3f00a40168178ac3b1acc35e8d6e957b2af43705419a8321f129add35b249d2e2e28d8b8aa963172c6a553c5a9624ab49e24cdb8c76336a40ac39710291f9e09f87e6a9571944a5553ff8bf64ffa9d5c783275555c606e9570a5c7052c971426f8f0609ba984c0552611533e1ca94cea6ff1ccc9bf55cf8d2a573a09ac06d02691c163348704a59f19dc9674f5188ca3d4296dc05125b555460a495508157036c055555988aa5562271c44d09c5086611a8218a94b08e4a52531184aa4c4299ac7472669586e2338596ac33093cafb55b9890a56e218dc24d063555fe0a9957eaa9f093caa7561788d2106aab3c4672acd55b62f3956ca82b08bca0a4c978cee325aa5ec6932979356e33b8d5a918b1adc462540b875a502a05ec0d10179443e06b910ea863038ca1848bf8e9622fa457c245115d226e020889a956b3cf455a523982b65162197c047065d20be072882e83db19e40f6445d88ba48e2b0ac39505a2533ab09c3a305a22854a3c5611879647b2b07c82b110a167ab06cd4523ba1724676554982965522a67c3b5299e1e829dbc2dd276d582e2928378a7830ebc9e0560983a20faa40ac3b902de20541be56078b963512b02d2b706fd19863308667288d580e25486f6ac0311bc2cd52c584a24b12affc46d0dde57f6129865e864f057419355fb88ae038c3da55f988d6165aa8ac3952a2957de234865a864f0c9cab955f58da64cfaaf9c07d00ee0b92af8c6c505c92ade0298ab6abdf1b1437a95ed8cf61382af5c5850acd57a636984deabcf1a8c37a4007807a21043e18007082d5796074933eabc71a1434784e4abc303c425494549fe30ae4348405d8f9a093c02e805b088e3fc40568303091a083c018841a9ea3011407884a500fe009420d409d84a63d4204dc09d01361a42aefc6c5090257763508690aa2b0ba43d095150629576e34e847709294b6e0aa92daa6f71e0c9bd55d98d42120489595d7855657560748098aba711cc24a55d1a4b21b8aae7c2d10dc1573639e934cab97159c7bb8560ab9317f42fd871f0ac2571e22f843eab8b571468185c91b0557162e785c51a210b260ad81e085830b2434282c0ab871acc1534e358d5212c2259ce35096557064708a830c1956fe073931cab7b1c5c1a755bb8d2a52c2adcc0af2b6f099404f557b8d82188aa33c13f28cd55c6ab884c32af556d694c88790afd44e626e8fdd2b2244e436584e0ab67106cac883fd09b5558617e8114822710f4ab084408223044c08842078106034405440138026081aac4c3f52b1156c60f78216ab5f12ac05955ad807a114494c55ab88d601faad4c45f09a610f2971c12325c615f2217c42f109e017a0f1c5d503c54fbe07893eea09f062404280dd209e5632ad3c5e303c5569623686eb8dd6197aad1c4d3018d56762f181630b350a56237959c85170a2c33e82948fd304cc3f4842cab4300bcaad559f897a031aacec16327b5566e0b2957cab33118c2205597895a02caacac1650ed211bc2cb559381da02caac8c3fb08ba106aac7c4670b25563606e84930151562e04280a8aaf7218442f883d0f9a55ecac4c44b0851561e12a807eab0b058c07381e8ab07528c09d4347868e1c92ac0c08d01ca02caabfc10302750cf619e8724aafb09541b9557b801a02a2abcc08f119154ee082953aa8fb0134a3e55778032008403f5575802e007c03f5233a46604a2ab9c107025155c622584c309f53fc63e68ff0aadf01cc03b859aaadb11ac07a8520aad70ff420d5569825648ce9198106aacf12b420d431b8636083aab2c2550cb5558e2868a92aac31b2c312555f86424cc2aaec3212451024e04880930d211f9e07d87e6aab7) (q (ReplayFast.packedGroup 6 0x99e2b185670e361c7c29c853700aa099abb6ca6b14725dae2e389e2ac2b3fbc159912aa78347d4b444c278c662dee168925a90d35db44348b7b184e4f049be977ea78330a42d38b5706ba047c8c8951f20fd309e6ce937d18ed2dee98b929110d2309c18a852f2eda5dac9e096c316f54f069488869184e585418a4c27984e3664b618b5290d35db443493c0aeff2bc40f2977d82f65dee0e8977982da4332bbbd14320fe063c7cf53c1a7825bec64656e98d4a1bea434d291262e5db4434852f2eee4f045ab96e9179d5dde6e493c18d4a4f02bbac3af0f3521a6948976d1b3221a46ce57738b4e5ac2bb6d643250e5db2bb8c5c91a295dbe1ae9612aedb4a446449317170e1acc168872d24b618cc9b18c86aed730a46e4974d179d5da61ca839715b55d9e0e8976582d64332b21c78511d3169c1ba964302f623a45a05763a002070c85457418a0e5d02bb0c26307215ac60f2875118322d041ae811f03a25ac488c4be587260e8cb158be4aebf0edc1be426784ce1a42b49c6a10a0e5a4abaed007215606a4894575b8e5a1a743c388d910fa59d40b4967b2e262bc2bacc5072eaf120425a575588ca1082b63c1752ce95a661cb9698ad870e5c0b7852f0e5a0ba4b6396c296f75ba45bd561581121e0456d835d2c2a2b04a4f97538b922c5aba8c3ad2c515ace0b590beac870dd40e896b290d32d041788a3b14721d043c08089075e53346ca852b10d215bc6bb85392dd62efc368964324e24bfab74c2d12dd15a3e04d968e9ecf06547b34315968230641ae82e9076e0c52b62c72d2ea2309c5a983a12d8a5b0aba8c72d2ea20e5cb5c96d311022074b61931716f55d4656d835d2c2a4c5c5604c6f98de4df617c83cb075a4df2b59c1e502f605ac86453b5ac0211bcb5952ff8d4e02249da50a785a2429a434c72d0c761a4c434876106ae0ccc97f833490d3234c4668a8310d2182c2a381ff022e0ce2867c5470ec2045c867574f88ce1082456c8ad2ba54bce1da88b5116622f48f392f323ea5c32ba5c2d12e955d361ae9614ae971acc37152ff822e07fc2a392ff0c155bce23494e6ade31cb420a930f2979599e073809898df1cb463b8c8917ca0d74b33886b0eba5bbc6378c872de24c5c5c356f185a21acc1dd96f3116a22f443f91f52de259d2b79c697251e1b8462986292791599e41a88812cea4c5c5c382d12de532166448c85262e599c5c353399ba24ce2ba4c16b2db15a8e29696a2ae8f04e429c8114a77b17e49de574590ca1ccc3bb85f723de10544fa87530a89208641088e4ae83120436286a109b644ac8ec974109695d0e050819aae8302bc05880c4ad57236443e96750a5e237c43288e110ae5aac9f5573f82d607440cd5697896e5a5c25c573d8a4a1c2ab9dc45b2b695ce608f9704ae2f0e64b8b573782de167ab54c7330eee14b4b54470b8cde1c2c1bc573582ea05ac5a657339c8652cab98c73f06d21dc220cc60308315cbe22c87c2ae5b44a41c19120ae571054ae95729823e264ab93c6d309c15c962a3854b2e47114cada57218292151ab8fc47311255c763999717ae2e1e2ab8dc6bf11255c663c49717ae262362b8ac62928ed5c4e292887d0732482ab88c05300aa189ab87c68f051d5c3616886b32db2507c0d183ecacf31ab4b3c570b8686158ab78c2d12de15c260b493ecae0f0eec9ce570583a205b40cc570382d259eab80c1f504555bfe35686330e8e185ab7ec2d12d115bee1e5936eadf30e4cb155609874a582224bc66b092d5bde07e8120adeb00e401e854aade706fcb78c1a707dd5bbe31987470eb55bb631995ceadc705acb7156eb872e0b44b4c56e982de0e5c1da86b32d9a2034419941f03620fb2b73c19d062e20743f756e587fe556ab54c5f92d515b8e1db93f0adc3041c096563785f658dab6fc1752cea4adc9f8481f90de207a133c26b04ce00cab6ec4eb2ba55b6e97f860c8db3105439b85f708ee1a5c5418857112647bc36c8494adb30ed412c837cadaf228446256d58e8e1852b61c35d2d855366a6c93eaada70e5c1da82592da305bcb5c92b706f95b3e43e9674ad3309641da96989e6b1cb479a56cd90fe479cb65c59f0ce20df23aec72d0eb94e8e29693a2ad931ac4b5756c7924a20621bfc67106fd5b16b5c887d10315b0e17493f4a97b1054a5e56c190fa149490556bf811e05fab5ec41d09755aee114834cad7305bcb3a56b784520d42b23d4772c8e079a492c87d0a4a249279ac7491e695ad603d96b380f2197ab58ce3d2a3e489c82056af89d61b7aa60c6b10c761a4c20a84eb297a530436f56ad90fa05b4b3a5605ac0a59d2b55c1890a955aa63a789f4a74320a4152d23d11120a94370821127415a9e108835706991f2642287c8ad4b1b2431256a38ade151ab50c257112514fe396853ead3f052cada569d8cf61a3c1494deb890237aa7f8c4811fe237aab4dc043007e0a2ab4cc16b2d31583e297817508ee583c8eb569180565a42b4cc37d0a4a20c4b4456978a221072b4ac5052d27120425b5691805e0602b47c1110301599e35982d1082a599ab46c3a90b291fb63f68832ad1738f49135689877607441f6568783a2430481c81891ef15a168318f8d031e4482b41c3e31f795a060ca91209a33130c68c43158e76047c1d08314acff0f847dec1ad03623ef27f0cfbb212a) (ReplayFast.packedGroup 6 0x19a43f68786ada3596431356a38e5a5a8ab66c6950f0d5b161289230a98f0bcc19c8105298d4e662fb939926e550ee022803f09714fde9fb88dea0d3047c83449f584b250ea460c777118227d447588df23015b0e3198614ad6317ec32a8f3ead43419c53090eaac87023cac9544787861af412c944696ab05ac1e28b55249d535e09c8032a8a3575426f543b8d7e11cc3de51d782ea475c41592b3110a23949c1541188f65c6a9d9c16d03394e0e3c486652c994d7e3428290a6270ba433751998d460a3a8c0d43b0f0d42fe32b852529ad22fe31688be9b7f4f249af8aca9b2b1a8c1484d7790fe1edc9c1964c998318ec6df4cab873e1e2a646c5252765321e1e093c4990b0beca284c6f8e821a9cbba4c19a34246943ab9182979f03ac99f4b5783a244b2474c69f0f310c7618e872490d3119426d47798e8a2e1a18ac04300820ce2176c74128c9089618a85cb044a0c543a288e905da0eb45ab8bcf2c520ecc2ca86a70ef21cb45df8c190d7a0d7492788ef11da21ac3ad86291b2a1d746bb8869266a11cc6cb93c91a092f3e2d284d6970f0ef4b7448e991d2172c18a48e9844a168c1768d9d11d25ac41d491a291d30e945a0431585da0c541d68c6f11d2367c3968dcf25d6236443e967502da2d62474c31505da0eb418a82ed04c631bc47483930e5a0be41e5839102d22e1cb3a8887110a1fd4471878b217e5ce46144b87862a5dcc474c3a905d90c564748315044a1694615835d044a1d44bc88bce91d323a43a08b8691d308942d18c85062a373c4748c2a990b31bc176872d190a0c546e7869d0f0e2364b3d887d02d259d2642c2ed2c56367a637c22519a231bc1d982251982172445c8caa98df0894668822505da169458283cb03ca074489448e98746468a18ad62b05db0bb4bd0831490d3215c54185f70d365a8498942ed862a1d141dc853f11d23214176839318de30642978869282131be17683af11d121a60b796d12d9a19b443442ed862a23a42e5853f18de3062175c2ed05d61ebc3fc8204990b14fc1128bf3075e089429f8bf318df1d049e54b578b96330218acb57062a367c6478c6f075e5e22637c22519a21d446e184150d4e1e6c3a08c2b06ba0e546434c49876e5b7a5e7ccd12302370c6e884150842466218acb57062a4a445e7822518de312218ad291179e0c54b628c84979f2f3c1d78b56990b08945f996c316092f3e5ab8225179e32346249291190932363a08c8cac1f53542108ccf88ca1bc2646c2250b4a5da48d14c87a306466c6e88420979f2d5c5c3c2250b4a1e725abc2250e5a2d5c1c98b8719a2367c6478dcf0f16236443e96b916b12e1e1c9872d262e2f3c6468b870f162384444929126c63224b768c86979f4c5c1c982252c862f3a5f2c4152d552d5e11285a316ae323c6e7839923452d5e5ab97952ea62f946464bcf999e36745e78259076a583a5abd7952f4a08945828b572eb62d02bd2c3a5072e3232bd1c4212f3b41fc8e8854323795e5611285a323455e461d08b588cdf1de433756e98d7a493a434c8eb249d0896112886929eb17442e58d76a5d30d741d196312c1121a64348751044a16446c3856f03ca4ba45ac54b78d5e1a549ad541195e214fc56d540f86ba503a85fcb5728222b6a3f6d4b711b11c161d2878a8df7047c822422590d208943528705217e1bec3f694f50b960d745a083a1077e07447f387c4a9eb172c60c47ed9b3e30ac5ac835d023e5e743f650bfa17e5db41df96e910d2172c60c8b4106ba0e840e883eb1062195ca7a56e98e0a5ba411250bf8e0a08944348dcb217e30ac1ae8b59023e5e54bc8579d87665d42bcacb5903ca5e540e893ed14c24112bc8cd9f217e2d64615811f0fdb30ac5ac83a103a25c143f683eaa17f29ac53782f90efe1d0413780892bbe5e4a382d0bf2f221c14bd0453f87721d143bc853e8e1f209cbce47058b961c12337c66f0e1e27d4959979d91da535a382c3b90e8a1de460c853f86ba0ba41ca979d0a7e19be3378704af3b0e541ae83b9104e20d49f881a707d55e46bc890bf844a21a40bd979d217e5e862e58c76a17f172c0f28b41072e07440b583af217d53d693d979329ea365abcfc1d102d64302bcec17b03ca323cbb38b58af33047c83f579190d2323c6cf978998565b0c5ac4225844a169c0f281b322850896434979f044a23a4bc497992f225e72bcfd2f11b9d5e76434872d0d2a5e749ba87c4af3b1cb45e882d10d66496c31486332792371abcdc1d122855e664349793af26174c2e58d04af27367c2e48d1aaf230f242d391ae844b21a41129792aea70e641ca8c28844b21a411285a711d20794bc491432f221204b5881d12ea55e462d381e52f22450abcbd00103624492bcac3bb077e2f42112c869044a5e4e6e5976d8b963662112c86911d20892a03c6bd077a0e94a03924e844b169c79d8f392eda5e240f291432f2212042428225019a5e3a112c48505e20f249f68595044a05e41918110af233cec79c86a1251a5e4428392a32f1d5e4679d8f390d4212dca50978f8362405a946c6c725195e368d0978ba336150c833578998ee172c64756278d8e589abc3c4670b355e162318566af071c542b45781a2864644bbfc3e522f9089624284810d061a3c534964b069e089409c9270abb357647f7576d8d42011401f97592ed9))))) (q (q (q (ReplayFast.packedGroup 6 0x348c4638727160e31ec3828af315862d0c35e83c306ee198a63dc6a91a461c9c388826315661c1458c85c716852c1ebac8705160d309e0e48d23184e1c9c38285cb168531c61e4859506462a22613cc2703921d1446387270e2e237c43583c92c81309e0e48c270b9631e2613cd23118e0724613872718ab0e643c54c27a8ee18a43a287270e2e237c46c886b0cae590479a83b3249e19b435d8c2723c631c495d8b3a984f315495d8b18839307249b188c687e3118c127865e83930fc446381c916c51fdeb3a92412eb107261d98d230e4e1c5c38283a503a2236447188e50fee1fcc8fa83ed2c120b341ab8c270d9a08a4b5b83c9026232540b592bb0392095cbd04c27859a07441d28bd507a20b446ec967b04c60ea435181692e860a421f8c8c71a461c9c5b18705074a2364472852523ea0fc41ab8a8917aa5d249b78c9487e307441d2960907e20eec1db82cd17aa3254134964e95131c5cb5d4a85a7c24a5c0f348c7918e348c3938a850e8a2a245c388eb16b62d0c63d8d772e062bca544c8c7150a1d146918727280d239e35e825907860e7c4738caa950b309c4638d230e4e2a1464a8259076a4aec5b14a85984e231c6ea8d230e4e48ac47088e5114247d45448b631a460e943938a851bb21ae43a387130e220eecb449609059a1d5c30b83a904c61a8c14e829129424002544cc271b521c9c6138dd50e8e348c5448225118e2a146ec922b11be21ac3ac862911ca47d45b183a52d1217241668d250a161be2544cc271a461c9c68e922b184e34743938d23118e2a242ba91e91bb21d1c46f88e311ca21ac3dc91f5241218a4a1283bb1a46177c27386f916c60b341d283ec9a3b348c4638c2715121ae41de87471a4616cc393924f11d61edc3828b4295131c9c6ea8745170e23ac3db8a8898f70f0c63d437786ee493a63dc7470cc649ec1bbc37711d5309e69188c70e4e47746138c7b150a4a442e48d1e98f7231c63d928718f131ee1dd8d230e4e096495d8b42984f477468e85c91b412a263828b5a950b1ae461348c7918e2a145ea91dd174217245e04a85a62e31ec4638a8515123754691872716c64dbc64a86378e0a23948fa88e30fe6236429288df10d6238444488a1074a0edc0e8973f02d658241be83ed06c20d8c333866d04b6036c31b4c7b8e4e348c46383c907660f3c5448a85192a2d8c1cf870503a205ac95d88e111be238c47286670cda096c450888910d61fcc8fa973f033258241f6814906c2036c6ea86378e8e35c416b86370aee1d62463d4d1265e0ecc69187270792231c63d8c571956236432b95fa98f731ec93d48c787662bcc5ad927b11d6479c3db88c716854cbea688d230e4e1c5c1df85cb301e31e499783930f16236432b927b1b41603e69185cb2bf623ac3db8cab168557ee3a2872724f6493c33692bb16b553462e58bc0902320449e1522b8e0a2d8a8f4c7470d2a18cca6847878d2a5bfc91587869b4f2e1c8f496d89ae35bfc3198217100257ea691c7411a46377c2e58da69a471d048ee8d230b92369a6b5c6b10d662ea26b2cd5d1ad618b46b24c2399b6308a6b0cd6d1ae218ec6b0580d91c22224ae74ddb8c6618ac6ed4c7b90221c1262bcc7b0b92172c62b91dd19314c6e04a931ab017136cc04c46108814a3e168928eb00f1edc9755805a4b25d2ac01c16d300305ec87f558788da561abffc35d0e5e1d6abfec74d170d5fee3db9372aff3105483957f785a20fb2bfac657170d5fce1df8afaa67b08bc99e55f181d25754af880caafe31cf43cc57ef8ece156c39257eda2f2415c2a19172afd744d48a0854320895fa61ee9184afcf1f8409257e5a3de1054a6c57c98ad6150cbe453f587424fd2095c02700e604aabf1c5070d8a4a5224bc4970dbd5f86b1992dd26e55f7e4448828af9f1a84be757dd88ee224a946c783251932ae3998caa85db1dfc176441988aa1062b40c18f2d0158fe1de963e826b019409a53b18e6e4ec2bacc73325d558be3509758a5ff1dfc97f51ef8e6e47ba988c2fb2c5d0c6e237931083f307e418d554d80765532bedc6290c5a188c6f457d980ea197abebc6a10de552eea5d9334afab047ca8a57d38a2a12dc25d91fb0906556ca7657cf8a2a1bda9a7c07b2f9d30be319862d185d12669a78498afa314bc2968d82aba71054ae948ad88e622b2ae9c4e92ba55f3e0398522af9b1ab436f57cb8b6234dabe4c49509ce17c2be3c25906f14a3e34b928eaf8b0e5c1cc8b76af8731bc57257c198de3082bdfcc6f18355ef616e95e6af770e5c1ca8ad4af730e5418957b7872e0e5456c57b5872e0e545714a2f8d4628babd9c6af0dbd5ec634e8699160d460646688cb0f6e195c8c053ad8d8a4eb2bd7c1f511555c7e34e971eaf5b1a0c25c4ac98e562b22bd5c86b0e1d32b627784f3195923063bf88c0af531cac34d860a858f1b4c16357a78ba23602bd2c2610d8e0b7416157a1816a0b12bcac2dd2f231a7c533578982de59aabbac43b0ad15dce13082c484ff09fc0b285ec84ff17b4afc85ee84e309c413f8690abf71b8436f95fb0eb15da628a86f8aeb714542f757538662390c2b152bb873e32ac0b592ba86ef1edc6bb83770f155c6e330935a8cc714bc33156ed822e0cc2b32d1ef0a5a5992b6fc2590cd1230636992fe90471b14aec466990460de2331c8c10cc6) (ReplayFast.packedGroup 6 0x4dc09c807f2da20b7c05f826b058934b645f936319964d8c45f89d713b232dc15385c9195e16d42e28225280632fa0e7c1cf014a066a5e9c1550ac529563a2935c917f172c153874503921d043938715117e4bc45298a550ba2174c1df8d811a1e500c9328dae917f2f4c35e86b50d5619b415388bf0b7e08941df85d30e4e072494486990e261c4495d9419178636aca4f850b05ba331469695e7072618a45615419917e0a9c0e485d10ba60efc5e9866d0d561ad435e92bb0b7e0894b8894d118e25062a68cbb912b2500aa0cc6990e4e1c4c38891e3293e51dc6368cb90c52506295dc727173a34246388c5125762c525e9c2a7077e07243a28bd3249d34b62e985cb117e0724a688d0b1a5a32a2a68c8bf0ba2172c0e494d11a5a36ac8f18d7ca9a332e48f18cc4a8330e6456153e18ade4f82a01c715174a142c52f53e1882a5d649ab937ea6bb506456452898d3218ec9b9922b8d5e1d1447088df11b2222443586570dc21d6c1ec87c497634b74bac4bab8c765aba45fc2a70e8a0724944935d117e0e9455d8bd3170d22fe915935d03924a2434c82a70e8a1c9c73688df11b221ac32b8b87175a170c5d58b07176227cc1d988bea4574d740e492890d320a9c3a287270ba648aa9aed35d0b964f062e98ceaa6bb0efc153874503921c9c38a932f23c64f04932c62d24ca49ec21188ed0ac221ac9ae53c18b963522997c5cb255b174469c52898e82172c6a7525f8e261c44a4f5241874a2c9a915cb990d7a0ef49ad83a51621483644483df0dc1465632082392c651ece2ba822485df0bbc3d948bf90d6227c15381c90e2e22fcb5393349a5b105434d86a30e261c44b1382dd04c211c4a38829103fe0284a6e93b09a470e5c5994cb5859a5f3a382c5a722850a9e38285bf1a5a1cfc3829195241a238454182a7196a072434c87270e261c4491595df0a0e1b1435186f11fde18a413a8d230c1148ae15386c51a5a1cfc35187051ae617540e4874119ca1054b0785ad23794836696873f196a35cc0e48699295946562de8d349fe305eca2a8263052136fe2d585e89b43105434c93eb2d561e240c681952cea483468f47058e0a172c6d04a5f88765dd49b4940302724a02382cda114be1cfc63f8d9b197a1cfc5a482a70a161b1439f8d4d196a072439387130e221c1447088d91506195c6df8bc704d2577c66391ef0c520efc2e8927b1afe4f246d64dbf949a1c541de8b8724f61d346d68d7f26d25dd421d8489090e04e455b86269b4334b439f8da11b7535de1318d769b431cfc69681c9196a1a643938da10f120e945ba4da19a5a1cfc52f8ca11ae60a9c38988d910fa172469a86c50d4659ec9168a8582d211c4b264a5f9a5a072465a86990e7e1c9c1cc8da114be5c646dd4a5f996a0e640e486990e7e1c9c1dc942f14be172c5e34a5f996a07241cc83b92c6a0dd439f8a5f0e7e2a142e58cbd8ba63432542c2a70d8e32d40e483991cda238454183b90d321c9c4f9873f0e261c446df947723c618a45618609150a32f43508ff0997b331c2e18cbc950b1cfc38b93e115122a14abf8323232a150c82f4dbf8b9636b26d0cd2d0e7e37342e58d9a9aef1a8cb3d83a92a4535c6b6088d89abb0964a084d33a6e6237c43288e110ae14bc20a95db0bae1512696d291054d32d63a0873f054e32d49488df09a471024b174d1f8a5e10542a54d1d882a53649d84cb58e7e1d042e58db88cc70e7c0b5935b0e124d4a153c2a7077e1cfc33182a70b7e366c2e88d7f1a3a34340e48cb50d321c9c93f8ba51b5934762e982a6996b198c39f87411b712f4ebfd88ea97831a4c20a8bc12eb12e96365873f0e2a2b2c21d85832695198e2e582a783921cfc3318cb50d320a9c5e98d2d1a1a4dcc47088d911125c4c62d83cd174a1acc95093631a4d0a9e153873f1a3a172463f4d1da50e198a153c73f054e17246d942a7996a07243588d1d01760f0412c839905a239b494482a69a3b198c39f85c9262e2f1a677c62b118932d639f87411b721d0439f866323ba17246994cab9a6617246dc4c91b00a4baa63dd5f318c703dc2914c2787260e3a5e9d1dd0cc52f0692f96dc975f17248ee8d2c8cc71cfc3a08d731be236ec3318ce5175e1fda331c73f03921d046f88663194236ec2da8dcd1bda172469a8b7517820e946f386550c560ea48d24bc1a75217146c84baf82da2dd2561d1ef25ba1e22331c73f0e8237c40e483991cda2364b898dba86ef18acbe641c986ee2364292873f0392198c6ee8d232df632441cc8b5f15865d245e94ac383921cfc33193171bb90dde39f81c90cc63774691837707325bec64846638e7e07242e58da486ef348c393878a839307241bb8c630cc65bec6b14779a78223921bbc77903920dda3bcc1c91a462b0c5d7877917770e64b6c92ad09b11de60e48d2315862ebc393877911b22eec62a8c6297770724691869d196a1a546ae87130e225bec1318d632bbe174c67747798cae2eec63196fb0ef2358a5ddc52507320ddcb6c4ac38392198c98b8d62918f237c43588e111421d1c39387170c2e5a9c3ad46638392172c6a3437782d62caa0e4c37711b2195c46f886b184e07243a288c70cc6171c2e18ac3160e2e1c5dd4b078e4e1c546df466386ee236432b8c2703921d143314ac3970e2e82331cb8717810dde61381c90e8a)) (q (ReplayFast.packedGroup 6 0x32fc66f852f0e8e4cd49de8759232a07cc2b585610846185430c866b0d72085c2cf880302ea05c43e3432b8122040445f81c90e82339c8f7888f10fa36f4b3a816d16ed024608088bf03921d0439380911b7a1a6483a88bf0e8202446de832b0d1e1a143508101054e072439384090c963ec428a92f10ded192e204864b044a09ac13c962e8c971a3c350851510b50246195868f0d42040415381c90e4e02443258daf0a2a497c83b840910b712c442d84b4a4bf22fc3a090cf8b9234da83bc69920eb50d49b9464b81220cac347868524be141c35087130e22192c37b91d928a102462e4809124be5d02542cdaf054d0246297832b0d1e1a8408088bf054e07243a087271a6e1a647d893730a2a238446f88e31506219443587f32c66182479a81ff0812340c25a80a101222c8c0b68a850e8e34ac8678b2313ee1c542b585430ac615840ce81392cb20e7ca4b8c5e950b0a9c39387150eb21d6c2b583572ea50cae3508101117e0a9c0e487270e2e1c5438987112bbe0cac54290751a224dcc47088df11b22284435887d1e6a340c83b964d08e219ac34886c117ca1d1ca65507782d205d41c78c5ea0eb2a1445f832b0e2e41d41c785c9169a320c1cf816b21d541d60e48a850d321c9c3a082a7117e040419590750a2a1a8438b817b26e60e2c47088e507662a0c8fa96330c1217240ff840914b22d3483b8105066249961ab9608a0ef41b4b0f817924e259da542c741117e2a1283ac2251f6216d46de4fb18f66089434c94ad11c2237c541886510d658cc904876103fe1c1c1ab96ed0a8d36be2da822486571d0445f832b150b1c4c38895df1a6e0cb62e48dbc86570cb41c987130e22577c3508101117e0a9c0e487270d3239b447088df11c62a0c450886b0fe618242048a850a2a3ec41958691096a1aac36086c70142513c5f287470c2a1d64211856b0a8636bc6888bcb01763eca6d7cdaf27662c8a6d7c7150ac236ba7d8ca590b9227da195c72703920a9c45f81010d320e4c73688e11506182454285150e261c44aef9075257a237c43587590eb646542a185790ad6128424185d5082658cc01d88a1065a0cac19186d70e2e1c54ae285630ac20144932842317ca10fc30c861500ee118c02586b725f23ec47af907701a221da83ac727039204043508699072639b44708a830c12102454285150baa1c4c38895df0dae181c25881c90d32040439383931cda23845418609081212eca2788df10d60cb424682a7257a1a6430484132c6600ec3ac875b0af2150c8ca90751f5e011c06b92d2a57b1a0c153810103920e4c73688df10d63cd446c887d065a0cac19188bf0e2e1c1c3a38be52e224af42388d031a224c442cf927102d25d1a95ec6832e221c5c6d79265a62249c4ba3810b22c705ec1c1950097cb34ac2e48db0950b040415381c9072639b446f886b0f66089490487470e261c44aef88bf17ca1a8436081c9054e0e4c73688e11506040439388df10d61d8434c86090812238c3dc87410b4e458c37b84e71509458e14084bb0dde474a5f2cd2b0b6236c25d8c49d0de12a16bbf85de90b71a1435082812c05192eb1782811fdd19065d891ee8203192c2e481c9150a1c9c15388bf10b6192c3208d2d060604043148cf5279217146a14a958f5e02943da41018d3214bc20a97590fee238446f8be51506215c43297452bb64fac68f854502020374042814b02421f843e8c7d1014d1906320862d0c7e0c0c66f8a99152a35a420a852f0d325d643fb88e111be2f94541885710ca5d14aed93eb1a3e151408080dd0296458a325c1c9054e18b445f8db124ca2a14696885b0c5222fc15381c90c964f249f08d828c97499442d8a851a5a22fc3258d10a5770f0495e5265917e35428f5c6f10de603dc2904a858392216c34c82a70c5a18a445f8a8523d64aec6a88db10d824994a5652bb83920a9c45f862923d64aec3168d690d8253b4bf18d590b6233d295dd1eb03920a9c31688bf26ba1b1436092baa6bb0a9c3148a8523d6216c0e4937324cb238c3dc86a129da1bc411287b309ce177a8f5c1c9054e18ec45f8db729a20a9c0e4863b117e18b46f18629279234c66c785c51b6d2a160e482a70c5a18ec31488bf150a49948f58db71b9616c469893c90b5e363a932c629150a0a9c45f97e326ba089493281db16994d766ac81db1669499611281db0b622c8a542d26503920a9c31d88bf26ba36dc54286cb29a317246985419a2e6180c8a44a8583920a9c42d863b117e35bc6db937311b221f434c87132e2a2f6c5428c9f177605bc5b84a85acf62a14929535da4ca18a436094eca5e31c4c388869104ea12d2932c1c9054e18b445f8db124ca4aee2e48d2aa4cb0724153862d117e18ec6f186292fc545be6358bbb176d216e15388bf0e8235d442d8225039218b46f486291b7a5f2c9e485af1b25216e45f8741054e072431d8def0c5a37a4360862924ca22fc3a082a7039218ec6f7851519ce142c69b8d750d36139c3148a2f2e561d0445f8bdf0d7e11cc15381c922de108c429885b01761332932c6a30de145be316863b1bde37a436097da8c970a9c0e4869926e6238442b95d3044a5cac27384150e82123438a864a9b5f12f4ae2464b8b5646f41fe841f084201dc03d916f03c217ca135c5b50b7a344205fd4770c96079c23182290d82) (q (ReplayFast.packedGroup 6 0x153445f80911436285c153836106c60d2405c8433917e024450e8a190e2a15842b18423099a1afc35b8bb71ad20736b1b80be82e3040439382a70a9a175404888bf03921c540e68d690e8e4cd43ac836106c615ac2bd856110f6108c403861902e256c2217c1c9117e1d040488d750d3204041538727064623844718a830fe65ea430481ff09260cac63583992e7e2cd2195c1f3091a35da191c8bf0e8202446ba872725d50bbe45f8091045f35642da8d50843b0d5c99a41f3891a072445f8741012235d434c8101054e1cfc3938d6f03e6356497584f311c22a0c42b88892f521b7c372849703fe587416680a1176e09841478b350b5a076c8e991cb22864e4cad241f3917e1d040488d751ade072434c810126e6238442b888903e613d437280db092d07ce0e482a7117e1d040488d751ade4dcc4708a8311be21ac08087270d32222410d8cf505de1ab46b481cd1a861d243ad9195045e19b430484112f5207fc42b8a1b142e0c0c3df9217043a1b9424b82cd0142229414581f307be0f641d4866918d508760e488bf0e8202446ba869902021c9c1538d6f26e6238454186090822286c46f886b1112086c67a82ef0d5a35a40e68d430e921d6c8ca8a17045e1ed4400961d176e1cfc36d821d03ce51dc11484332bfa455a177c8bf0122072415387411aea1a64444821b19ea04043938a830c121044bd488a10eee286c50b85f706061b8436f80e3046e123c44982050ff2485c42387bf045e350cac481cd2daa35a2117c7490ae61d6210dc6b11755073645f8091143a2864a0141718d721852061c6a3276d02ae3be89f4812322fc3a080c3065a1d0406188bf054e02ac2b78d930af215dc2b581710baa07240488def0d262aac55781010e4e1c5469b8acb0ac237a421187470d5a185444e889f1142223445b88d3297a182c37086df266a08e40cbc0e32cb902ae0b885d5117e030c3a08dbd0a5e4b945558aaf012237bc08082a703920c0c3938b7702da5bc4673832d1a6e065c05588d31e6a2b246c98747275237a2055c6930bee2a0c304860b082602aa0cbc52f0cd61ab42cf8de911024ea44358f351b2502ae444816d0a5e1b8436f823701c613ec430885f0ffa1f0c3e68205039a0474449854708fa21c405587f5032d05c645f80c30e822a146de40c383924dcc0488101117e0a9c46f886b1e6a05c406182ef02e7372c2da8db681870a9c06187090e0e05c411781c90d32040439388e11506182420996330076237c4358f3511b221f44328091117e1cfc23f866b0d561ac4359840d043608943d98fb10ec205cc1c98323232a0cac27c842f1b0613042cf44f98b6a36c2217c43b2792189c124865f0a0611bc8e491c509f210ba195c6b10cda072434c88bf0e4e35ac6958c711512317c1d9866884371acc358866b0436167c260866b0b3e05a435988bf02ea0cac9d48bd927da3262260c8bf1b1a2ef40ba8c7118e9086e45f821a88ff0a9c47088890202072434c847f0dc21b7c0718a832c6608dc06187070e4e1824209803b11be21ac46c88650eee22fc2fb8303081a192c3e087ff040a13043de4205846e07c60f8820488ff0a9c061870702e2040446f886b1e6a238c3f9886511c2222454188d9012222fc0e483030e4e10340008a99146a27e40b98ba50f65000634c86e10dbe038cb1982370c12104c01d86410f86218427d857500021d82206c5792e421d8210dcd83117e36c45d28d1082e722fc39f804d153228d44fc843b27921b2c9a0934a80031a6437086df01c658cc11b8609081a104c01d86410eee17dcad687c30f821efc3f087cf0ffe0f7c1f282050002151c00781f1015604843de819b0b3a11fa061c171045e072434c81010e4e23845418609082658cc01d82a711be21ac79a88890c821ddc45f83030eb21d6c90487b30af214f48ca939903e605cc061925b0dbe038c2c084fb0436218451a87c2843713ec10d886127522a643e145818eb215e42c0864b8b92296a2c0c6df01c600ec504421b89f627e42c04173854e237c435810102e23cd404888bf1b1e378c583821a818702444708a8303921a6408087270c1205c415388df10d61d6c3ac87770a7a4e640b983570a861ecc2b5822f2c6607fc79a88d910fa0bbc3598091117e1c5c0618d8d177a5adc114957f20a5030e35986ab065622fc38a8ba50902141454d8a9717b2136c27085632c6e10dc06194d686571ac433588bf1ad634445f28c710b3e05d462f42ef917e363c6f18ba5043753446db417383920404b1981f3054e4654181821b1006485ca0a417183921a64080872711c22a0c304840d2c6600ec15388df10d6236443e8777012222fc18187470eb214f49cc81f3065619ac3568aa11b6e167c0b9817502e20bba195c72703920a9c46f886b0202238454186990e8e18243ac85790ad6104c79a88891142024445f87150c2a108c32586df0655192e15387470202238445086150846185c46f886b0e4e1d642b581c915064cd48ca9633117e0c0c38a954d01c6496c195c5611b1d08be0e4869902021c9c4708a830c12104cb1988df10d622244508641012222fc153830319c634b466f87470d5a499c3ac86e10dbe08bc2bc80e32a99024619587770122040445f82a703920c0c393871526e6238446f88d915062284435887d23de58cc79a8d2d1996) (ReplayFast.packedGroup 6 0x17f423284b7083d32d631b862d2d6132663b7846f241d31d60d781a51c623a2c638c10b2a1131a63b686370c5a3cfa627c46f0cb1143e2fd80750a1e1962284c5fb0bfa12f405d8427088a389a218c67f0d0e01ec284813b0862137a5f2c5fb0cfe1a1c566865b00ee11b4231933f09be2c8c05d8e32976b55bc5d7c46b0a4d2a6654c836297575ca449b4ba5a78e35ba5ccc46d091d2e466218c350c5a30ea5c1cb7516c618b45b54b7b8b0a4f92583cc4516ee047c6ba4abd8cfa1a143794abb96d62dd43198b7095431b1c97b4a99844a3562542c46b25912826112836293f302840ce49f5877a0b448b5495ba286176c8e549578062089c21f49518cea57b24a6ce111c9e063c7564949808200fc02190511f0a063c88448cdafea232a463d3f70f1122fe1cc878c914b3214392489f8d3a1ca431991f125d52276328865300fd223680b90b30352450a43dd01310e3132c8e1485d8e5247a242dc6c500aa013c240929c90433e6c87c818920f1200e39e93208fff4c348a243d588c211ac26d43d38e521a5435787450ffe200c1e983d51579200e3ff87290d2a1abc3a287c52882483447747ff8d2a1ca491584d88f8f1b34114840125fd02e616880b92e951de632386228e830e9c9cf8821062d1cfe39e88b08e23014402a85688e1f1ccca0346e58ba2174c67f46b786ba5822335c0b30d46024a334c68f0cfa50ea330ce3d2429192e0ab93d48c6f18dc2e58db285530e84b9c42a3855219b415146379bda2ebc6d9447f8d7a11fa313c18f1f15186646c887d2cd5183e240972686c70d8c6cd459d862e206429296e28b032074387457388be1102276c52d0e9a19ba1b1c4ed06c514f6174873b0cdd140e1cd816f270113e606e969e89db17248ee8d16899b03a417244c18efa1e2447088d92e7a357224bc5f70d3249cc736448f8bf6196a23fce1f08fe1c0ca22447fa49e1bf470f447d8d2a1e22219c69b0e621e22200c6270c4a1004b12442f8e76047c18b4301825a2984180440d85a21de21e7c69d268d0d8e2e58dcc8647079481b42ef811e00ca153c70d0e0e1c041cc83b90cc25c6cb058788839b5f1457d83a519450726000804300820cda05fc62707e2189205cd47307d90246349863b05dd000605c8091054e1c9c19183cb079e073400080bf0b922e144ad895726c62f0c31b8abe817f00042e480bf039a072434c809106460f2c393929118fa4aec5a340bf80021afc15380bf03990cae025933c80030c8c04883cb079e07340e4869901221c9c94891dd00022e8c62c92bb1639000604880b90f4e1aac8ee82a703920c0c393863b00022dec5ce40018c7614bc9b9925b11c2237c46c88e305a22a0c444886510d61fcc4a4840d000107360e6809106460f3c1e583b30e820d8c2e48091054e07243a0929126c6378431d832a86c747749b18d28839b024419183cb054e072439f87410c1e18b48ee81cd0b9231740ba92910caa05ec88041cd854e0724316809106460f3c1e583b3039a0cae04881c90e824a446da8bc919021a4c16890a704b249549ce41cd839a0242191c7ab012107ce3619294839b1d048ee8d0e81730734195832303e602e43a081d502f62c9c0f2816b0b4e4322191c1f31a890816444963a83e702e40e68c61039a0a9c0f9832303921a6404885f70732136447088d9247a081498b8bad1a96096405586c3196232d4b83420591c222240e682a703e60724b1d8bad054e07cc4708889039218ec34c83230d621b8416681cd01220f3c13088c72c9e35220e6c091262e0c8c15381f3039202e404883030e4e08145c186bf039a319431d8b7a840b1a643bb85f7073213644708d5d040a4a445d942058bee1ddc34c839909b223846ae8951129a238c3f98889150611ec31d86b1043658cc37086df11262e440ff82cd05aa0b4c10284ed04ae1aa4147921701421efc55d81d728790c8e191809123ba33aa195c0b918c10c8e19180b901220cac98b8b8286570c8c048832b262e2e62195c175039207cc34c8091054e1c9c45c83b3073213649a988d90e1a21f429296ca864702e4048832323ba313a191c1c903e61a641538175177507ce04892910e8207cc5da80b918d2072439f8d6d1ac21a4c8538d2325e50bbe16886b3157907ce98b8090839b4a44048417183aa450a080d72d219102fe0e4863b0e4e2dea05cd6fb0123024445f87411aea072459a83a51cda2364292887d01720ea4635920b1aa102e645f80911aa222fc04880b9196e1aa40e481010e8235d459a83a51cda2384541963303fe222439f87130e2202fc6b795cf234a468c5db865504c21b342578292817f024445f8101054e1d046ba81c9166a0e9473688e1150658cc0ff80b9196e1a643898711017e2edc363916105ba51c205fc2970b9233d4362927718d605bc8b740b9917e1d040488d750e4e02e4c0388cc817322fc04880b91a8617146a840b985de07cc0e488bf0e8202446ba8699143a286408082a70bee1c9c19188e111b22a0c45097a90c1207fc208817119ea02e43ac87610e8e0d5c6b480bf176e02ac1958c6a817f1c5cb1b80bf2d6d02e645f809105de0c8c47088a1054e04040e48a832f521d046ba86990e4e1824208817119ea11cc0ff885d085e17540f98a1d14321c542b580b9266a35a42b18433017607345db40b98ad6)))) (q (q (ReplayFast.packedGroup 6 0x11bc2368e9d096a18d47518d9b892632da550c36d29550b7e33f867705be2a8407586f6912b366c1c988949b37054c34486771d5a3514148489582a61a2433b88951a8a348c6bbd547063e0a426a2c1612ca1348e3448677051d22560a9862f0d1219dc2ff8eab1d3209541d481d9112a322e107828e912b054c1b6862f1d56095416a867f0d0e19dc17186ef00c22274911804f12de137c70e80bb13f5054e44a81532a152f967298e19035239ba54bc249045513d673481a11d15054e0a98c6909ea1c4c390833324020c2c5728c45074a3c0227acc69112a054c31782d50e420e4c14084e3069a13d41d4838324022a5c7858ae49117222c71c4a978d0e19dc2fe950f2a4e1bbc0e88b77152e2c3caad84b4952f2d8c34c873515862cd227ac2d502a613d244ac89518d226c60aa9650858b0b141e8489593620b5433f87210cee1bdc07a889519360d4244ac6770cfe1bcc37b846d0bf61c4c44a824902c61dbc32d48958cfe19dc2fd86f70de611b407a82492956196a218c8470851054e16a815328c224846e34153991607fc02189b10c5e0b5439087131aee0cd46a28c690496054c0818b9124c60b7417188a7069a2a5c1e893ab05920254218889517ca363c6918b6297cb58cc42288df1b363aac74c83a517c9366e73683e1074a2f94779489597be2ddc69b81d1112935166bb8c8b0c5e0b546cd824f1a8a34b26cdcef31dca0f7c77f4d7784f6322c31782d5041a35146bb820d04f619fc33b848f08da1bda6a2cdc72cb6123a645cc8b05aa1c4c3b68043136219fc33b87130ca2194c0ee86f700fe45b46344c8b99b2322c692c5e729713366389876e99170b54389876d0dde542a317c7130c5234943b6862e9723010c1258cd8952f31a4390871328c209ecabf83348c5f18a416a8dc70c5e322c6c78a970c5e0b546928ddd18d22e443ab8eeb04f613d41d48e1e97230b542fd8eef1df60d7413d84f507522e4254bc62f05aa18a46928c6902b22a5c6a282e32595351633f867708d61bc254bc2e105a918be16a8dd505c217ec3178de705aa18a46928a971baa322c4d88c691b3619fc33b86f11a8a54c407b81532b55366e2fd827b1b363c02317cd251baa31a42fd8a9719161cc434c89b105aa1b5c39087130c5e377c2ea8e271bc2518413d827d04960cd4081815324c62e2c0408b83074a381477c8e6d27ba124cae04de19a4a375463482d51bc2387a713cd251baa31a416a81ff1bc207fc70fc5fb17220b8c5c1920103a2326ca874de198d21c84389965489eb1c8416e82e10502229c27a834c9bbf18b41b18d251baa31a46ef81d502aa3ab26efc10911b537566ea82d4952f2a5c3168aa69bab18a46e3c6770cfe1bca692c62905aa19fc33b8d250de534fe0ea94289a4b34946458d3f05aa18a433b867f0de237546e38f009bab09ec7608603042a3c526e3c5fb1b370e945c14d3f85aa18a433b867f0de209442fd85ff1baa34fc78f86131da60d041a2822b055e3c2473581c11c6534fe5458a8701ee094439087190bf61c4c22f92cb258a34fc9844d8f874a2d8a6b6cd690c5a35ca692c2cd06ae322c16a867706d235b40308d249adb1c844cb8a8b14d20e8c1d98a15942a39b2692c2d50c5219fc33b86f1135a03dc88b4c8b8c520b5433f86770bf61c4c6ef8ab1155a37a43168df10de21bcc882876d135a03dc76a4c698e4217ec2ff834f115e512a286d51d1d2113d63448677282e0a3a271c6890cee0a3c16e82e1114d0b5663485fb1b360b542ea850d0caa48ec99b87690ea20da4670844708da118c2348ebb19163b047998f2b1e3e3c54026812f1c9e052c2a192e1182221d443c8203102e4a6427a84e2992f3c6478684931c0d322e2868d9b0bf64cdc234865506d21da491d8d631e663c542a195108a1b366c64582d518d21c4c286876b1c3e3cfa286c36b0cfe1a1c39087190bf61c4c5438a8b1baa3cfc97d858d0b0a2a4c9848d8b1e3e184c2138ed31a4a229c28680c109bd322e6c78c6894db38fc2a18eda85ab366c2fd8c8b0caa4cdc3b48dcd08da37846cd85fb19161954670933708d23aec231844706d21d446e687690c5231a46e18a6d1b8e30ac34986ad1e663b0478f82030112373ca3c88e111121b8416a8c97242a3ab264bc14f07ba56d47848555068639aa645cc690bf6322c6e195331b8d322e6cd8c691e7e35b497d8c690bf6387c6ea8d6d06d230d45458a8719c23b042b580891bbe51e439a88df10ca325c88b85891b16322c29696a90612151a64bcc97284a3ab270fcd6d19c23b0430195171e29378690a953e9b3717ec3898d9b0caa48ec6e6876f08de37846f6c1e91205378e7608ef5061e393a6f0c5fb0bfa1954389876f0b0a56646f0867f0d0e136cae24de18bf61954389876f08de179c4814dcd8bf636ce03b80750cb136be2fe955a9b3731a4389876d1b1f5ac46b6c5fb1ad935dea8c8eaa9adb35b431d862b1bcd35b62fd918d1bb935ae36e8ee69ac303b41644d458e421c4c19b85fb1e7e3b0477a8e4f061e2e42696ced9285534ae7808cb59dea0f847564c6998d234ac6208dd90bf6378c1b48cb49a570c0c6348b7103a23ab464b92269a53178c0f24c698bf61c4c6348655247634a43b74c699bb217ec6f1871318d134a62378659120601d40f04d2383a23a6268bc6870cee) (q (ReplayFast.packedGroup 6 0x25bc8ec84df1db6078c4918e431db217542ab8e9d132d3b6603b8bcc8a9f3cfc6b58f2a83c73c5405a8d1723b2078c76d868712de19fc26f8ed91e2a25bca8b8eeb0312382c2a78e089dd73c544b795171c8e39242a7c4c50a9d3b6e8ec95170e3e158276cce07031239120f1cf151a2e25bc74280b51d0613140f189228a9f153c2eb899683c73a0c3438f1512de19fc26f95171d0e1c7c03b807b03c615842a789969da33b4478a4ed580f6248a768c0ed1036248a690c16303c134066908d0105de3c547688e618386399a680cf151a02345e68b89229a0302d478a867f0d0e17ec4b784e108ba3a7478a95170bf6117438f856119fa155c4cb85d519f73c542fe928b0839265e78a896f2a2e33e44cb8d01074a33ea2abc5570a9e154c73045579e36155c7324cfd82aa4f5267dc67f0cee17ec67d8cfd1a021a64398878911c22a0c30486290c5618b437892fb0c6d348605a8f150cfe1a1c38f85fb1a421384751845d09923a84a8b8ea52a7e15842a785f119f13b462fe808f095a4e3cacb42ef80a2042c1774d2192de3a9a318c5fb1a4e3484315863126ed3aee082892300f604a274ec4c909963c62729c71f1c4f014402a85649c3f013c9d24e05895216b26f3c5fb2a79378633b871311161e6a61fcc3f03d52a6e0278a9a8ae717ec2fe85729bbf12a42d24ddd8f9a520a6eac57b0f6615fa177c5ff0bfa00fc17748a7848a0abc4534dc78d36536a6cdc2b3267d363e07692269ab7039c9134ccf8e421c4c13d833528c132668fb927a98eb18b4315863695432a840d081a31c2d2f56370925908f92e662fd871319321db25c8c1c913252b0e03c81e09563039c1644aa19cae06d470e4a9b808217fc2fe8095020a00ca536c18f1bf929a653483a70736328a534cb77073a2bea4cbc5fd0e264d3420f493b92763a82431c86308b61164791486390c63cc24b7c5fd2a7124ee74986131d55225644a8f3e91f71a6439895c126e5225676986131e3d222e190951e90033cfc78a86031d8114362868eaa8c5f1cdc561451394da3b82284ce4f12123a320a9c08902a5138e237828c86db390c63442df9116063c0c28e3685ab19fc33b86f30dee542c12a8b98851b094c24741d986ba533a0a9c1530c5e3cfa0a9c28d03b20b7c0a985fb04aa196c284846f05aa1ec46ba42d59562540ca1987210d120e3c0e68f00851b076455882df02a60b5433f8677051a2a8407788fa851b07640a98369188a338416f862f05aa19fc33b828d2826138c77f428d83b2054c1b48c4506da0dac55882df0c5e0b5433f86772a060a34aaf8281004e1bd428980f12aed144e03b851301650a3634487211dfe0e3c1ca8ca283b3054c16a862f05be0764a9085fb1002095432d943300d20a3478048018cfe19dc40082510de52006a198eff074a24ec146c6890e42540c1c781cc83b3054c16a81d9051a1424400867f0cee333a400c92303b114262fd82552bed0a360ec82df02a60b542fe836b06da3d4428482812ab60a32284c67f0cee1bda271c2810de507660ec828d05be0b541408dc6851b0b7c31782d50cfe1c8433b87131dfe0e8c1d28ae5067209f437941d985be054c16a867f0d121c8433b828d03b216548f6838f09c60d0c32887690a12200437b45098ed20b54328836d04aa00fc33f86870e3e17ec07786ef2bca445c91184df153625bc2b289fb0a1228da0ecc15305be0b5433f867703b219443b488951003054c16f803f01e2445c3d88a1c83b30a340a983a903b10a360a9825505be0b5433f8677051a20045cc889585021bda400c28d02a60da41d8428d82a60b7c16a84e3051a03bc16e8996851b054c67086890cee0a32271c2550cfe1c8433b871303b22e6419c827d0ded0b7e0a985fb05be225463a836509c60c945349619100129a65c8815305be225463a84e3063e07fc1ab862f0bf63bfc1cc8d8f18ae29a465048018bf6200432d4b9182a60b7c44a8c7509c60c7c16a80c30c5e17ec6518bdf076a2f54b0c8b9097ab0f447834b9185be054c44a8c7506ca138c16a831f0cee1a24148836715622e441928801973211bc3438677096a3cac7088f150f62366a271c15305be225463a83650c5e0b5434386890cee17ec14782dd09c6196c23486ef096a20045ea83b507a23c22561c69915851ec63d88e4e97ab2f7c5ea8b970c822eda400cca3192a31343208c6a89c70b543448677051e0b7416f8c7502a6138c181862f1d7e3b44758941503de1fe440082171ab60d0c1dd8f069ab71c841e8835498eb054c34486772a8e4bba4cbc15306d218bc16a867f0d0e1c7c33b85fb0ed22a843778051009e01544cb8a9b12de26fc26f85650f4227ec51b96d71051225616f815306d219dc3448ce125dd0b7e0a982d505be225467082e31a45225634486771c7a0b8c9c642df82a60b54344867705be010c0368293051e0ea4030929e85bf0b7c0a983570c5e1a2433b85fb112a0da41d4829303fe0c943088b7716c62dac5ba8a69a97658ca44ac15305be22541a1862f05aa356c1c184f503b20db444e81d1127522560a9862f05aa1a24390867714d24dbcaa3828f09c609441aa815700fe4a7c3288c751e0d18d6aa3828e85bf054c16a8721112a0f249f6859514d2557416f922702a618bc16a86870cee17ec7558dfb1c720954550865b08d2) (ReplayFast.packedGroup 6 0x2d606c8121016a06b46fb40b581b2048405a924701fe383c0698df3114e37fc11a8e070c2615940278c7109e9159604085fb008629c43018dfc89eb036409081a71bf1048605a80e1019e048461b8281011a3be4a1383d71e091316a4987f88243034c0908e32846b134c10c41218242578417781ad1ccd048604680b502424a9210cc5fb0bfa571a090c0b501fe04840d38e8a824302d413e808d097a134c06781a7114e020433f86890e4217ec73a8e731d0655640f794270c2621343d683911cfe315c40381530786086207fc46d0ddd030e1fa8428816b037c6f381ad1cba0bbc0d38e7681033c54a8b8f150bfa556c78a8f390bfa3c440408121046a159405a84c5016a03fc040812104761594116823f09ea17741a280c28bbb184413d8a6d1c7513d634486771aee3aca061c5fb0bfe08ac1a080b501863ae40d58e58818709ec67080c313c9131626285f51cb6068473a81a90356388420f8eca898b0d142fa83451d6209ec76483d706863b2a090c0810aca02d434486770242551c18f8eff0bba0a441eb8f07068639a427a81a91c62107e0748d9a824302d47588341068a3c1c0d58e6881ff02042b280b51aa605747589459068a13d46a98eb1068a08ec72c81a11ce502062b280b5010203fc0ae94591d0e06847218e6481ff020476a8f1b0aca2fbc05a8f151e7225bc79180e11e62218c2fe948d1c9200e4a3e87bf0f9e1f7420f848d095a0484705408181fe3c542fe8d011e2a3ce44b780b514523ce478a896f10c615940408ed51b5e2fbc05a814f06ae37d47018c751c221efc02f87cd10a236942628e4525523a0a262c96f1c12354c0ae89231dd6516403b807d0a0213147398e190dae1b7473b88a705ca39d414b863c9c1312f47238e370a02131436e8e15263e38fa701d3951e2937d679c8f1512de218c2b28ed517de02d40a785fd00721efc3e687dd02423c4470841218aca02d478a8713031e02a400481210606248c3b58dd09b5f2fbc05a814f06ae3c544b780450bfa248c20f806900f612b49238c750f7e017c3e6885109f63c647048da51dd63a140c780a9040e484c715855518e2398a6d2c1852b1531d601c803b006e3b346fa4bef9b5e0d14aa04a29819e30dc923808d2b2d020678a91d9016a3c5479c896f1e5203845f7814f10c617f478e804d0bba383c01b8e410f7e017c3e688511246107c03b848d0152081c27d80812b3e38c22eecf15272a3ce22b2cf151e7217f47268e2d0aca3c4470745659e2a3ce47268e2d0e261dc405a8c7512de218c2fe841f23b212342568e071c163824701804d0eae177407085651c8637d401c8da48acb381c0268e0b0e3e15946fb8555145256d2726c6890e4219dc2fd85ff1c9a08fc120823b046a3b5c75a8ec704f6333c72191329c9b3bcc11e82391dca3afc1b68cce9c5b02d463a8f151e7225bc4318e2d1c8202d406c8f150bfa107c8ec848d1e3a01344f54e41816a3c540c781851c9a3aec7454e2d816a3c547168ed9031e06147208ebb1cf13b6678a8f3912de38b405a80d918ea218c8ec8eed009a17f420f848d13d538b607f80b501b200dc389877118ea3c5479c896f10c617f476d8ed91c92248c20f91d900f6123478d945928fa3a1c3e781851c593b6605a80d9006e3c543ab8ed9030a47644b785fd1246107c03d848d1dd6369402695411c8639126d2c5fb00be56d4428850109f636942e08dac9b4b18ac2e08da49dd7391ca2c8e849db33c544b7867f0cee3b6276dc0b50e261dc478a8f3912de19fc33b818f1db31bc44f240ff816a3c5479c896f01fd3b568ec8f149da314646e64e2d8152081c0428e2d15363a1a123c67f0d1217ec2ff82470456049c1a080f726a93b366fe8d531c05350674481831c9534f63898d3d0ed63502755ce89030e3bf274bc08d05ba0312700c45709f64b442bd4de781be03647004daf809a012c7664d6b877e18c263ac14f029a3bba61bc0e122a130261128c08861b17ec789830d18ea18ec61b4d01891a107a67dc8a70e420d5205ac0b51d5a3c547198ed5293527ce6b58f3e861b17ec1868f12842b379c1b141e38de2480a05acf150cfe17ec2fe81e3016a12f422e82151246107caad951708ca27cc67d94ed25f627924f9cf29098a3c724cbc895144d08562fd84bd08ba3a842628d00816b078c4f98f15042a17f478a955b016a19fc34391d909be3c7433f86770bf6265a4f9c1e3016a3c5433f86870cee17ec21189f31b5e085426f8f29132f2c6c4cb8b189a4303d40f04d178bf61c4c28a85e70caa4cdc3b746ef8bf61bba680c2151d451bbe377920e93e7108c0f180b50cfe1a1c27384df13e63c54a8b84230bfa345caad8d009a2f3a94211871f1cae15942aa8b129a0317ec58d8b190e263aac49d862d163e0d143b849f39e2a078c34384230cfe02d427384df1a02545c38f856119fa27ca680cf1508461a1c33f80b509ce137c38f87130bfa556ca8b8b110ac22c4c680856f0ed62c7a680c1bd1d0d27ce2ab8b12932f18ac3788b1c85bf03b469041e39e2a34040f182df272a3a9a318c6990e6227ca16fce6f008e02d433f86870bfa1c4c6fd803705be03440c695171d4e3a64752896f23b2222c89b8ea309be3a8420f955b1d2e1dc4262848d1d5605443ab863083c7340405a8f150cfe1a1c7688d172a2e))) (q (ReplayFast.packedGroup 6 0xc544b94a29930618ec4c44a2180924c9250ed3ed05f2478c11488ce94131a6434a8a7693f71a543c649e19fda42844ecc1b5219926fe0ea911a92df0e64bda4919a1824fe484b486383aa074448c484d937a24dc0208019002e05bc0bf902e90771aa414747f99eaa40dc0c290268fd30d7482d47e383aa433210ec06d00d601bc038821c8c7b2a9c50c806d00de264c1b98bab06ba24dc036806b00820784b38453d8a7a28e42dd89de8abf1cdc41d453d8b665daa10ec63d00fe4c5caba9577043a157c29e85cb1432172c98b8aad0e6605e49f6971713791d0e34a927e8a7b4c5c31e807f2aee55d410e855f0b9616d429e8a6a8ddf172c2e28a328a7b18f403f95772aea14f40c0821d0abe011498b85cb137a28645438175076e43b420a90f10b42275a2afd31714b2157c1ba83c50302245c0f0979e8abf269429ec17927d9087631e807f262e0ecc1e4853d0abe269452c85d10ba616fc50f89df1472478c521821d14a60e643188a3e843b0ecc50186ef149a14fc93d897f11da0bc40e4886b043a28fa377c5850ddd0c5600082f10629157e29e863d00fe172c2af46ef8e7a5c2c3b7455fa62e16d42e48a6b13ee286498b83c9137a05d41d9803f008a157c4c98c4927e2275c41592b32c2a14143f988e5153e12ec15494790b422dda2afc15300020bc4176831507261f8a29ec3c9076618f403f93170e2a1c6c391871f0a7a157c37789bd0b6a172453589f70da628643a18993062a0e4c46087e3ae3a2ab23a1c17518924fc44eb92b3269a57644728aad28f22a7a377c63d00fe172c2afc3c9262e269452c85d10ba6287c4ef91e3148628fc3a58a0307661cdc37783570abe0da4a0d8a4c8abf1d2c50187370a56157a377c7230a5607242afc97f072a4c4a29ec7230a560f241d9863d00fe4c5caba95770d061bbc1a1813b0392157c0f387430fc6269452c8a4312fe14f450147e38e46172c3f1453d8e960e5429e47e3937a2e4450c85b50b92312453589f71bd6275a3a1c68f0cf600fc0219427051d1bbe31e807f0cf61a0c347871f007e010c377942d051d1bbe31e807f2aee55d41e48181262e1d0c2e58045147e174c4ef84811406271420a86ef037a06e47e047438d0601145438a59137a16d40ba85c914d627dc6f58a1913ae1054377cfd10386422231ed31700a2013c02a86ef0c7a27ec26e91fd09021d0c52e89d9079226fc2e285b502ea28dc537850b2bd62a8c5548a1d2cc22a2a31ed3170dde18f23a1c053009e1a3c34182ca8e4f0f9c70993f08ddf1bbc2e585d313c11bbe02a8053009e1b4caf192f505960b341d986ef00aa013c26e80510b9616fc51d850b2bd6292452794b514811bbe2e885cb144118f62e48a5c88330fd402f884f28b610a2009c60300261062310c24908c6187c32c44cd89a618f40648621090a025c34842af855e0914266463d81d6117c2699545087d184ea5287e32aa117d61df83b7171917768ee936308851596a0680012ae512e63bf87830761099e5048b2881230244578826709724a4457a4513a792315a25cc09109ee2bc2048c4b915ee024427ac5cb15dd12e60008acf0e7a0ec457c8aeb15e60e8c2898af528f2238445084f515f647749b184b915d2315c6778aec89eb13d40008acf0e7a2be41d18af30d321c9c54885d318ae4d9c574451380022b3c39e8af907464a4457d8aeb097213d62e88aec8973000438a84b8898b174c57d44b98b0a15842b191a123b24804bc5409195f64a445798af500021d4457d874300022b3c1ae872726c61e9c62b86d10e8e02441c6426784ce2bea185c69b29f1099e2d98aee80b707842f84059899613248d9400f80b2003c27a81e500b1003e02c800f04ce016c067922684cf020420486870cee12c4ac08f2501ae38ba11ac30b0f62301c2e18c048243020420487b080b731a402c800f007e033c02d808d0112513c06285a70cfe1a1c33b85fb0bfa178c13384db1036110202dd4371c46035c76f4059816a033c02c805b1d46035c0718e1d1d2a366c67d405b801e016405a95e11d4d016600780b51cde016402b8aa080b3016405a800f004e4fbc7534059816a003c38f87211d46035c0718e1d1d2a023402b827d022a016c05a8e91114e3a4c0f78059019e0c0c262941480b7547c6344057807e17fc2fe8e1e801f384406d8121046a12e4aa18573001e3b7472e80db1dc2155405a8e95019e2f3406d80d11c46033c04084091c7e144c5928189014a39dcaaa84bd2639003e63481211c22034405a80cf001e229c90a8e1c801f31a425c80ff046a550c2b98121016a015c02d8059019e02042b292151d4a3a4c49d8ea107ea155421687e9109a003caa5456598d2048405a80cf242a395a25cc1211c22036c06e80b5019e3a8c76f921518d108d609080cf23ca02d475641219c2202d409082350bce1784753423581ba3caa090c71f0ac6384405a8121046a12e42ee85651cae179473345dd9d4a179479744b98102102434386770972179475645658baa036c06880b500ae016c04085fb09ea387474a8ea101fe229c1fa8555127610b465d8d89108e1054439857a89eb179479c42358242384406880dd0cfe1a1c7318e2b09b6033c0dc931d1d09048670880d101ba02042fd85fd0ae656647318e2b1e463ca42a981b91d0a2a6c72385431a79) (q (ReplayFast.packedGroup 6 0x25c43a283bd06ba2e1c47991f514920fa22a4c0352d360b3453883c30d7a0a9c29e81d9062a15244c58745170e23bc91e924b042201b494f83750d3e1e8c10e879b0e2e36122a4c2cd14e20f0c01a853d0d7a0ba4a6783950f420d74a2388290e9a1d2c91e8a2b151e507c92582111d8649e4aff89ef0992467a0eccaa52d361a8c166880f062a098c4c681d9137114f601a8a9b09231a7c23cc73d0f3500d615380350d4611e40308aa488f31a8c1c98a71054e00fc0218745042626e413183a9051e26341de8b87059a0d7496342138e8a0e4c53882a707860964b7488eb23ce0df40b58932806b0ebc01a8212860b01bc0368373008201144db89710fd22682109c3ad072629c410982cd060a26dc4b8874506ba0ef496396e8860b0b3453886bd07860964a26830505d2511c3a28bee860b29c412c86bd08f1084e037806d06e61a7c53886bd007e010c1478f2d04ae1a143148213060a11e647f898b0e8a20544bf430594e21af41e1944d008200fc021804505d2511c37e8745126229f4182847508f241447b09073208a1814a9294492f9e12444e94479823e284223ac04103960f944a4830f20ad0c16a8a8f89031e0faa109ca71136e26ac4b887450e560d74466875a806b0eb41d7869f0efe0e4c538803f008601c439e97f1099a00d462b8971120e1d2c1de8b8711e223cc3dc91f504260b341478685060a0fac0ed89a72f221b8a182c2cd0dee139c1ab83e50ede15ac40985df134d084e538874b170e23cc8fa88eb13561ce41de85f919320fa40e58949060a268446889a4806b01c43bf869f0e7a5fc426683af0726084cae680350c523cb416686ee842701c43bf869f0e7a5fc426683af072600fc02180450e820a3c55e8629006a58bc29e403594e20f0c35e82590f4a223c00d806f043a08ac2a480350e9629b44e691ef141500d653883c30d7a0964a2487a5111e00d4b74944711de1c0c17488a112e623d44c1898708f211d4305861704260baa3a0ca7104b20f0c038877f0d3e1cf4bf884cd01120e4c35e803f008a09cc29e86c52c5e1a442a4847128911bbe53883c30d7a0964a26890b2439152600d806f043a08ac538854905d2511c3a58a6d0d3627322a4c9730d36260a267cbb123d513363608647135e20943bc94f104e61dac91785e1099e12748f5447f843a01ac03783af05ca5a6a1fcc6290c061dc42b58548854f0a9c36b86ef13be2a2c37782a70d2a0fe423f84cd09021b8e4d285c71339133615386ef14661abc337839308fa2384444869515160fe423f89ab13421aa410e806b007e010c02284b509ce1b7c37186290c560b3462b828f0bf61a3434289070c4a188c08f84cd11ce0a7c9ad87070e124d64301874091cf010402180451f4e180c7d6466f8d521a5401f8043008a0a2cb4e82cd096a139cae896cc87f32a2c337806d00d601bc038897112f2239c1fc447f873a11fa545c21d12ba087451982a7151624f4405928912c52a2e10e893f054e56ec46c852505d20e7437786a90dae01ac01f804300de0efc1bc8257138928ce3998731140d277e10e806b007e010c03786a904c62716172828e8ddf29c41de82a70dde27144ef8a110f8a23ac3db96cc93bf277c3778a8a93bf1bbc4e282a70d2a1abc4e987450f8a4d6c475839313be28ca545c2a72eb2236432b87c51487172c52649c58e521ccc50846ef8dde172c4e249dfa9c60a9a377c80b0dde23ac3db975912f20f3c48746efa4f61bbc2e585d31406290c4ef93c90c52190451f4a71843a172c4ac4953873211fa408c11f2d4519be15386950d5e08744058315072611fc4d089b70e663da43a2935a88ff0f0c23f42a790220104021895300020a9c1d491f8854f254c337869d043a29c4153893f13561af41de873126b61d1440589b6854f19bc34e82a7043a3da423f894e94e30e4c18a49538cde1a74153895314e22e445458399285d2a2e3518a8b0726203c13183a312e12a2e1538b9114e21af44a9866f0d3a1e249ad88d911ca1d143a691f513fa195c5458aa3136d2a2e351803f0086098c14782cd15162fbeb44893097231cd44bc4a71854e08744a74953854e29c2337c2a712a620443378a71843a0ef44a7466f94e225e439a8b9126ea19ba5c8c7850e8a2e425e6c6c10ef12e4635180611421254e153831507260ea44a98a718d32281a4a9c21d129e281c7c189a088ff096423f4811854e2832337c21d007e0114b74924f12861aecb178946854f29c44a98aa3043a0a9c4b189b711ce24c2153c66f054e0c52337c66f10220e8c1cc89708cdf087449f853f12790a9e3a2821d1ed21ccc1c99631102224fc29f82a70cde24f417381c906ae2bb6b0488f890231d1410e8f6910225ba24a9caa312a62aa61d4831492a700fc0228953077a2aa447088d91506195cb74927b0e8a2a3c2e9874d13de28acb1793c913a618a48f78a7c955300fc021975927860e4c1d1897304c653fa4a9c21d12c624f41ae83a312a6174c4a349538e8a1ccc10e803f008a58bc4a1869d2eb2237c435875b0eba18a44a993c91522257a551c78515371a8c0304a8b95161d2c5c34a8b8b96174c52192af13bd29c62e58a4494db20945384a539312047c4954a4f8d5e1b82524c3a1120d290634f97f0943f45cc2498f868ddf1e8c37785d1143d28de1df906e9467) (ReplayFast.packedGroup 6 0x26dc4b88c5706ba0a9a00cc3050f2e01c40bb806f0916196c00d821d0456077c0f581d90efe00fc00c8017008a060423a8089067a1eb40f4962f0de21bcc26782730dd107a6036806b03b207a41fc898b130228a40ea914488eb0c140ec85a4867b0874035803f008601bc34286c313890c1624581eb02ee0e4c0ec806d00e2166c182952b03be477400d806f043a08ac03683730032005c38b834d0766060423a847f127a0d7419e448ba6c6077a23fc06d00d607640f48017043a031423f89811472278c1ae817501763f2a23fc47f255616f429289751062478223fc97f06ba26fa23ac1d906c616f44f7433d80e201bc32d821d12ba258c4af82a78c5a464a0f5c06f00da05dc1b981df043a006c94282f907961b243c9417782ee077c1e581ea84af0be41aa417783be0a9c95a83b300da01ac0ec81e9002e0874062873d07261dfc01f8019008601bc03881770d4e1e6426682e5051e095c23a8863067911d60ef86c9043a23e448f88ff120e24ac17483790d260b4435993a0867b087419e9765127d0cf610e806b00de0b9423a82d1131226cc19e8a4488eb010401f9032854f07ac00b801902ee006c037821d045601b403581d903d20a9c1fc89a7120e26940e9977887f30ecc036806b03b207a400b821d018a010401f804310c60cf448b895914fe05ac7d28525216e42e48118831053a277219ec041008605d485b90231f8e0c3c85e83430386420a153c1d9130216d44bf41eb80de087403581df007e010c3d487ad05ca19d478b41df806a0764535806d00d601bc0ef8aa718de264c1b9835d126e07ac0ed911a83bf00d450c803514b2202c01a833c83b31dfc01a821d002e00740ec95cd03be17dc153869f08ea054c4b589d70a92296434d877b07f2411c4fb848b0d7e11fc27388ad04ae1ba4796447fa9e211fa1fcc1df03b2573401a847513ae29641fc87370c5247bc44b886f18de2eac68f447f806a08740358017003a011403880c913ee10fc02cc059201a130c8054475a5220a9a1fcc2a7006a4a4450c42a783be0764ae6803500d600740378071054e28644e08a0d23ba4d8c4ed8523141610fc32c84eb0c562dec8e0842713f90a9e01a82a714b2076423f833da9e62eac42642a783b2006400e806f00e24d8c32c8b7b0a76487439e877f0f4e1eac33f833c83bf00d4036806b00de01c49658a3f23ba17244f441d9806a01b4035806f00e20764965929103bd0a9600094cc83bf076450381d9147e247c15289cb043a2574035804300de0b9493596d31355076610e806d00d601bc03881d912c6077c153865f07f20a944a143f9843a0a9c4b08959129e18ec3498041008a5984bf28415031241c2153c21d006a4a444b541d9806a0764553929103b224c40208045142211fc4c5811f054a5fe44e942a58d4e0874035803f008601bc2d086691389076610e81d900d601bc1728c6f252200d431e41d98e5617dc01f8043054a0b4415383f90d3e0764bc8879f072611d448789c113b649ac147869b0d7e280c30282570ef619ca23ac72b054a0b441fc869f054e1e64000803508ea4a445d54605806a4a444de4475808241fa1fcc043125611fc9358989136628341ae97d4854f010c2d082a701020fe450689cf148a24acb69861687f316842fb877f006a005c00e806f00e21a7cbc8848b1e5a18a432d93630d82275c50c89f714b21a4434d91ef0d7e11cc3bd82570f910a9e2d0806f00e215249b1865b07f21a7c36186f2854b01bc03882a50b420a9c23a869f0a921b0c37993630cb5152601a89d7082a286223ac06f00e2197c10983f9941a10544e742a7808a45ca152c06d008a01bc152869f03b21e64000837322e245941ae8973082a25e2152c03500de01c432f8213153e45ec31693631519084e31d917e83b316843034035843a01ac037803505ca084c53886bd077a0fe416882a504b211fcb4d8393289a0fb41f482a703b2260a153ca7107f20b4410e806b00de00d41728043008a0a9412c83bd0d7a5a6c1c987a511661a4c30242a5854e202c53883f905a20ef410e806b00de00d417282130d7a00fc02186a72d3649ac14783930dc626ac12b8685120e15243498c57054a20dc1f6847507d11b8e53883f905a20874035806f006a0b94020803f12e223fc82b8f8713ea06241c190dc87f30874035806f006a0b94109804307f2185e93589b287f3084c01a8a77054e1cf4538861713121ce43d0839505d220a4413853d1506219440e87071256283452993f5062e0d5c1fc91ef139e573452285b314c9185e40582a7842600d452186170dc611fc15346e3843a01ac037803505ca084c021926a8c2f290c10e806b00de00d4172821314e2010cb1f861724d626aa30bca71148658fc10980352e9a11fc4c14605a832429a2a4c693077a1af4950925724f50a9e3a2803514e226cc4c4853d073624aa109c213006a0874035804300de0a9c1729148854f0a9c01a8a9d05a229c2109c2a7006a2a7453882d1054e00d454e8a71043a01ac0208043008a01bc10982e5077a415c405898d06220c3c1f48837150222243499419149d084e2a482a7154a01b4037969b042626e41d4898d06e60d748b34549806a0874035806f05c914f6174944683b311d448f403594e20a9c01a853d03b21a7c18a85492d36203c1668263136e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xba4297873b2dea207c18b495d807600f439c860c92b31fbc29788652de924963818701006e00e40b7819d124a1faa4aac52f2de9253e34c8e6d25ba2522436c7330a5e5bd44368857006e00f434e93ea929300ec01e82478e62183200bc017048d251e00b8a84913b005c44e48a5802e22924a1c01714bd24fe00b93ac927b005c6424937802e5962499c017242124c600b8b8a9257005c96d491f802e2ada48bc0172589243e00b9562813b005c04e490b802e4ffa483c017275523fe00b942291f3005c983426f802e09ba47ac017259d23c600b930491cf005c93648d5802e445a468c0171525233600b92e6915b005c64948a9802e22a2455c01711a9224600b928090e3005c9384863802e498a093c017024d00ce00b803280ff005c03f484d846208f47f9441988921062412d453052120761c183b0902b16142f446d18da21b24115480faa5e1e6a405d21f038206bc85048058e6e36823f4c7371a651f6634e8c9085d700ec17546138002184a009c23b0025125e3bb8496865700ec195421b8d26086a3e4c77b1ab9159634985648f531c6c0e4479388da345a200c68308011e1e39693a28ef31cdc68f47418d365f92377c69b1a391ba639487868dc71a6ca6f46d981d6568a061c449018519ce1e48a1c8a1f01dc287466f85fa5d1a334c00127111996000937a86670004199433980020ce219ac001066918f600088aa8c2f0f04b8642eb85d20baa309c2f11d6d181e35097d28c0b1ccc8eb45658d5a4a822a4c00112a9148617497b8899f0004a6344cd8ef65042245c77b0db111fe39594be8153309404040198d2e5b72003c01708de094c64940038926001c3e780a90006003400c447588ea44b40e38fec88eb06cc0d89008887b0eac2ca43f9a16606d480b437d83463f0a1bcc1a121650cf6bf18fef0a0e1a8424086c50bfa17ec04095990812137cb1794fd1d2d0cde00b97e31fde094c28386c5090244ac26d95d901d2118c91187130e3e123c2c5916d0ac507be0f78612862b000419b4305a5fa032c06385270a42025c36395dc85ef005cac342e7806e03443da42c382162242153c07700ea197214cc0170ed648fc12a936c843b0d4c9dd834e84271d143a58dac840b1ca43998d4c83ef1ca439a927483d3114422c91b483bf00e401b8f528393057c2b2418187524c9a0bbc0f50591044e833818f1f1d0326064912d07b2446a064c3e52fd101c63548265015e0a3a037c00105ee0ce2036c82b25662214472859f0cca1e32035c26905850186353828b052207dc1074045802e01fc96282530ed9010e00b80f7013a4b143b64041887a044c220861b09c100fe1a788af06a100d600b805125d9007611b84c9053a02f43ec88052b61006e399932b2c99006601e849308a24d1200bc0190036087400e893f0732005c17881c906ae00d44ae8e6d11ca47d457640358036087400e83b7127d00761dd801d0036005c4d58019062a0e4c73688e523ea241c17892650391007600c801d002e00d41da839904b20bc40e48357007e247cb048e132e9100fe00b82f103920d5c00c87290d460e647368a1511be2364166886b0a4a0de4384875b0c523cb200ec0350d4600741da825914fa24c400c83991cda2364292837d02da293201ac019002e2824405803f006a18dc5dd816b125500d601a803f802e0c541c9880b0032282400d89b3136e13644d5820511c100d616883b500320e6412c8a09006a39b43c48733140d00d600b88d911ca14948fa837907d20b9c1ab81c880372aa400b4019803200d4556801b25222a7200ec01900c1006e00c821d12ca0b4400c8a81043a1b5c035806f00e2006c552865f05ca084a00dc80b002f005c02089cb002e010400d89cf043a250c168801d00d601bc1728042803b006c00b801d0082273a00ec01d002e060400c803f13aa010610e806b00de006c172801913be05da01fd80d28f1007610e801b002e07a40c0801912ca25844a389430e6a1ac44ef83b10cdd005e00d821d00d600fc022806f003a005c1728a1e802f07a400b801b13da08741688946803b07a400b801b13da08744a382d100d6006c10e806f05ca07a400d806b00e212342919176802f087400d804112c213ac035807103d2123429181df003a4d8c21f8871043a005c03581e90192404a020c29900820ecc05d806b00e2006c0f4848d0a46077c00b821d019200fc00e8045256a10fc02c849309863d2a020c2a700360a6400c8a9d0d3a06049e289b30176005c035821d03d2032400d806f060a0b9400d801700d608740f480c900da010401f969b12560e0c0f081d11f490c1601f80452006124c7a34299803600641538a9d0d3a060439a87770d7e01ac03881e9091a148c0ef8017043a032403780bb1c524bac47088d92e3e02ac17289b31ff20f2c14c9004854f01ac038801b03d2123429184eb00360874035806f05ca0b448bb41eb8d1e12d20f4d1dd03bf00d400d8a9f043a0604035806f05ca2a1c01a821d12d60064556947911c22224ae782d10087010c022941883b30f2c1d841818036262410e893d05a201ac03782e5002e03140c0897501763fea0c0c03523ba264a0bbc3b12d35006e01a801b252218f200dca9b00330874035806f00320b9494881de80335a6c1d7817703d6122c00c807100de196c03683731356) (ReplayFast.packedGroup 6 0x3dea3b0c6a9096d1d7e3af86fd0ec129b60c78f4c94d703e4aba4a6585e20c5252fc67b2e1d296636b8c2f0c7630b2529c7cf040d29466ed8de51ba5293e6398c5d0b823202526c04d0096011c7fa4a4b807200f401b8f588fab083ca3187d49433286480d8143206929260d381ad211d290e0dc909894731b7451c49cd89ba1184521444b812a13820f4c44b03d123de4e688f6948b08f4118910a90c704544314a39834e28e2521c6cf147f1384243c4dd090e110251cc1ad2115282e0248a389233037c50548f7923223dc7e381c1210527d64fa8a0a947b069c8424141828e05024fac0e313e91f562ff872485cf0b9c3ea80bc9473013402590a29467014c122807e945759fc7dd4a29a2263fec0d490a4943f444c0d090a49017202c804912d035242b250ec1490296463a504ca0906c528660a48147027e425250acee91dce1c924cec04f1339273647b89cd035e06ac7da4a11a62e4774a024a07940e473422791c2940f116422591c681a3281c7ef80d11ee9283e80981a9216105060a681412039283602780e500fd282e88794311ff128263198cc0940f03640698f44940b1a543948bd4940739b4398943493fb0b344fe9302940343e489f81a1216127f61f1940893ef462c1f2913e93d3051c4f449f581aa3fa24f8c4a52c2d27be06a80db1e8504ce07d813293db42d40d4901893d3052c09f909a93cf05040a7901e93bf1a9cac9828e8b6f17543bf915313be169c75445af8b6e16bc5a649df8efe17542d389de93c711842ae81590b31277e2ed8f2693bb058cac749db8e3605540b1856293af114482749d58cee1a1c25a49d3a2b208c48b349d184825cba45dc7f9032622ea4e7c18b031a3d4a3fccf490ff1273684390c103523f3a47bc8f7037606940db8fb691ef24640d181a11f7d1f4e2ad8346802307540e88ada801323dc2a1800900221f4a4e5cf451f5206247e449c983ca1cf44e285e325224d8c3b7876b1b66489a4e2c73d13834ac43cc49bfa3963e7c24991bc937b132426190108007114400149b99f6640bc0da9020936f16cc59b49b58b0a17c24d9c73b27d126be1d6925c935717b42f489a982c203d417b431d80020c724a3c6cd25fd041608293fc907b013c4a3442b87ea20f4420939108550ac601380c484e307d4158805308d209c4438956a934f528ca7445558aaa03ec97149a582c6164a4d1cfc9217606a484241318262440c0d081a91fad268687c85db2199170e59c85c31681267e87690ef09263daa4cec0e900fd26664cc950515e126660b58175168125f64be94f51b0e17146cf499389021b2c26f435380a2014c1a9498fa3c6315a124c053049201fa434d59110d210824c6d40d29a526264c4924c93171cdc39d8c349313159c4bb876b08764cda4c3c5cb0ba62c524a7c5c30b8e2c4a313c6271ef244740ca90388c4f189c0c8894e89d313cc2748b1c93072d4c58284eb162d260686e90f912ff1b74880497d8b7e16e42da8d8292f3176c2ec91c892ef5e143b549758b7e263a411c41520750cf6aba957702fd0ae615c92fd0d210cde19b833d1045189e313905e92e71ca462a497192964fc245fcd71117d259600083690ed9258e399938292c3142c2f847ed8fda4f5a4acc031005a14ea4aac2f106d20c524a7d03903263d5a4a4c52f08ee10549d88949112e175c42c84949293105498793b089db1cec17484ec85971b3413483c904524fb4339964b012a0b2a4a1c07b271524d61278255062924be06082db2ee524a6a1f8c310e76357a492c251049a0a2a049c0932b5d247633d86830942024cac947d3ab1a124c3e9470d8e7a191c4d794f12e2248743b5846b02ca010a1bdc70d06f513061da84c090ab0e6442a490d8e0611f2260c399098123f612197008e031dfc360869f0d2101b61cc96d9256601b447287010f151bae365971124f210ec9e48227049223ec38d88f909124da4272846d01d601fc04c91270dd523ee9e492790492089c21d86cb2e22250c2b0977502720564448894709c9215634a878d0c2f238446c88e5247a14948fa8616903f3f7426f459d8ef65f72123c59d103e23f4486885514ea24a412383a5125d21564928854848f00ec01e8699048d215642a803b007a24d447d891c926b07b401e8081074a253c4e4882313cd24be96e8e6c924b12f42e38963129e0e949488934921b24944868925074a253c50249258e6625549ab96cc90ab1a744b08855108a25244368a04922b03c429148dd87320ee492788eb23ce1edc3c5870311b9241627587d891fb167447e83a5122923f648a859d140200dc01c88fd03a2067a47ec7f511ca4f5a40fc59d125e0e9401c8a4b2e0a1fbc4328a0f0e6625522cec9650b3a283c4b2859d149600dc01d881f13a21bbc53d481fa4ba0e4c1d6881e893300dc01e84770d2e12644aa481f925e24944da459d92e21a9c39e879b0726573401d803918de53cc40f897d122a268c39d82e90b39207e1c9803b00722564482881f11f925661c98037007624944cc86ef1351249601b803902de24944ac819c92e31cf401b803b00721a9c63794f30f3625dc4cf839305d22434500816f124a5b9a4b5c6a325822274823496592ca47744b5496592ca27c24b5caab0b9629424b2c5c914a1258e4f385c91479258601b803d27d5257e1cf9748903f)) (q (ReplayFast.packedGroup 6 0x35c0718ffa80971b5c074804b00f205643d391dd0b2e119c53e40798dae03a403c89dd0dae03a49b18a8d04fe164454785e115b6477498e81a095b703a42c885e1139b1b5c9b18a8d13d909fe074804b13ba27342f7850504fe2b6c5c8d31725452b6e5148fe107ca2a6e85081c31fd92a4e7fd81c722d5012e36b80e900f2012a524c2b90131283e5248a9a8097477436b80e9009611ac54785228097477402580e9151e2fba4e6c0e90b21012e4ee80e926c61b5c4e68289141e0564aab961b0f560d0c525834b149a2a3455b8b9b028e012c5c84a0fa6c603a436b8a8d13ba27b24f7c5ef0b2127760748163151e07824a1c0db01ba45da089c11322490ffe23585e112850c765078ab6841b54ac1d840e981d24c9c3d3867f01d247743c086d7041a29f44aa831d07fe3bc2106c0e9041a09ec4aa420d8f4e03a44ee86d726c619d4342858d00020a3c18f820d0cb21db24eec5a5152503a656d86d723ba1e9c0748a7d1546119c4ee8685262e4ccc4f794ff04962674b158c3182f62ce256dc7a70d0a19d414889ef8dae47743d380e914fa27bc98b91dd019a00ac7784a7d8d0619d44fa84b50bc22b6a4f7caa30dae47743d380e913ba29f459c40d193de034256dd1ff175d2a8e0ac813b005e3bc253ec7ab07065a4477849dd8d0619d450591ff13ba29f2505c5e30bce47ea074c0e9250e05ea4ecc19303223d824d2c5e10a3d113e22a844f236d03a68ee86d701d21cf44d289d91416163463194f694e3051c522c14d20b9282e4ec93170dae52048ff82e493b34774074873d0ec61e9c4eb858f0b1a26943428675262e1b5c2d585ef0a464a8c0988075027600b464549d78dae147c61b49a581d21d8c0b1965123ba55b44d285e3175505060de90128097012c1f282d31f12275c82e40e98f4e19d467080e90f3616aa074caa319c2178c3d3867f262e1b5c0a08c3101d222ec59c49b9835a42420a0cadb262e2a8c0a0838d19c2178c3d3867f11760b4450f4141954633842f187a70cfe4c5c36b8141186203a445d89b918e227620a0caa319c217842f18a7126c61d4412387a70cfe1a1433a91dd05122bb43b4828f29aa093c36888bb1416050493e8a4520893386551858d0f4e1a1433a91dd0dae338467785ef0a4603dc1484cefa3ba4c5ca0287a70cfe22ec1fc4c318b1e16346184ce18f4e19d4bf88ada99a743fc83f81891f3d2a8e8ee91ff0f4e19fc98b8a930b5a272445d80cb167129c6538902915464312538ca71154606147ad4a7194e240f2666ce9f283d2a4e8ff91dd23ca1b5c28f8a9299831b5c28f81e5152532ee7de9124941f30b40c78b9a93db2adc4f68a290dba283a652c1650b2532760fc8354941f283c89f4c93879605ea549d1431f3e472c549907e99231b748dc4b6d81220ec44b7963c90c7218c83f49e189761a9425b84830839268e4d18b6d13c127667b189d91f4932160c1819121d5320689290cd031641125f2c6a904f21a42578c5a717552bb655b898115da060c57843dba2260f6c8b349d7a312275c871404b8096455a522d1351f02444c8668a4513ad23c638987210e3e23c2550caa117c927be06f89ee90c7450c0c190fe811b013ca50808d10c531d60c4818b1f1d31ce354829098e3060c0c78f7298d342d485286dd2161317636e91b093eb19d4bd64919923227d262ac73d279526964d289c908de30de2d18baa9863011403382e48f3b1cf43ce43f987f243fa4fec2b320990f864fe930322260f848b34a0181de01120d0cab7130206845008a1f0dba42d2617c18703064192612cc25219a42840db912c985b3e1c7d086dd1f35309661290f303564242612c1a526912fbe98b80ca97ab01a4032859897372f5482b4079951e01e45cd4943928616625ead0810dba41e25ddccb10b9232925d8c00106421db25d5d1cb22fa1b748e94b91956e26040d190129673278459c8fdb035242425c5c46b0a512db61f28fe08097012c5258f8722e6459c82b90dd0466275a59cc1a303423f124d1c9a31672068c0d08fb896733f7c0da909295ff03a4022437986f2450a578d0570dba420250fca1f21b90de61bc90fe947b2bfc723437da27e41e40c190f8826328f4098837d2205273e4e7914295db260455b818320f12b6e9e683b0957b193c03f4ab7a442444a225d61f20da05e4448844a955b1c8c1a84aa9a13a07047f541eb8cfa07aa553d517153d1216242809e954b092415d80f8950f2a1c816818f1ee12a8e0c1818f1ed929b65368fae953f19dc34384b0953b0bc419a48638e421c7c4314a9ba13e06e48654a93831e13a246bd31711ad01f6233956a80f301f403c4a8f80ee01cc2cb4a8d88de197403cc0790b2d28f6098908c9473292451c8a3c951757cc99985968da307d43684a3d835a28f253ecbaf096920b6141882c939f3dbc81581851eb922ee0ac8a7c8ff322ec3fc89cf1ece408a543c183030a3d7a542c2531339293e4b78a4f074a0e8c5674a818cee1a241494a7f995a344c65684eb199929f63c0958294f738d40594a77a0c2060c8724a758cf6327250cc67526bd260e50c898320812866b42819303223d724c1d6811ef913be31d863319a5110e36b84428283050450c44e98dae260c27484ef15f9210e8218f7f0312432a221c84316d90a26230844284ef09dc1444a718312) (q (ReplayFast.packedGroup 6 0x2ed4ace82c3063a4e1c405431d8dae017c2358319015a5674ab78bb50b36056459c82c388d614a40efc4d5094e169c3bf949f0131017e02f80d18b4a0c6202fc0d11c862e6c0ef947f156e051c01c80ad02b25e1c4f1848d0a9a166c2238aa3156e16dc2ed94a122ee47348dc91c3123208fc02f41df81a202b44f181592f0e526431187a71c8655bc8f286d7156e0c7413385bf0bb62aec8e6410d83122602068c0ad18d255bc8f281ad156d02b60f2858b0b120c6436b854d16da156c2ae810d156e0fd45ac86d7156e521c24684a3015a034489781df1f0241148a29113227644d47f6823f0996017c503842b023a294a056cab7107a08b436b89bd097a44bc0ef8f81208a4514889913b226a281c06d842b05861f3c08e80ac87eb2e2c28f80eb13c216b439e94572439017e02687bf00be205c42783f48587013420c410d8dae0c640868b6d0aba0b0c5c5851f01d627842ac921d0b590b0e36b858906320434a438b6d0aba2d642a6848d094e128c36e82c313ee113c77481b103663fec216916a93ef3d040d881b3203210b48d8444f889e08fc06f804d149651f43da87bf0f9e211c40b83f51f32523c83946dd9e4206c40d99011235210b64de80eb09aa29221fac3f5272210b2161c55b028e29c4728876728ad04365b6855d06322d642a6810d02fa156490e85ad091a05f436e94a1058611d236ecc2d063a2ebc36e917716fe45d236ec6dd13ed2ebe8e691c716ff176cab84b6d86321b5c1448b6d16fe2ada5b6c28906321b5c5b68b7f8b4a27340be84a7137a135404a84d10db20e1c2b487152d1d2db60d68c6896b32ec4a064a9b8ab615742038a2a939b273454d4b41af1e450a578c10b27f92a8e1b1822503a22ca225dc9a509751f6ea3387db151b1f94099431986322a3436b93b517552a3618c846b03ca166c0b29780927b24f41a74a8b8f021f4a521ca8b162e17245a0481f903e1b745214a8b8b6a16f458a4a7d94fa2d642e58b4094fb16d42df8b4c800703740014245848a49a2501c69914051c3634f870c826704fc09949e78ed2566a48ec14713cd1c06345891c8da317ec380410982aa0422121c2430da1010e23580428cc70f143314727872a1c9a463c735118d227e356889e949f43fc0df91ae948b3abc0d38e8e93df450c0d390fe8347405c8a181a321fd200e62e91aa863329143b4880306322bc2401cf391e76162c9498a450ab2450c0d690b28ab30cfcbf74319948a27bc522876710065fc433d86752a5a1dfc2c486d70ab21c9418c88b1041915662ac94a8949b06c47eb4a45a3220794522917c870b0e140bd426baf2616fc1354a4587ca450a2fac3bb0be928ae028855b11490bb62ad82ec94530edcbf94a07a276555489a49ef8ed22eaa4f6d165061e451a4f0c6810d1613924ebd3652b2215a21edd0170992472a064c0c907b645aa4dec0eb175d16ee343867f09c10e163c183848b6726f42dd8b230b662c522ddc5b10b762d324decb59162e171c5a049b98eda487400083b0936f46fc6489172934b119c4f0974e93270ef41dc8b7e929f2b9cba68ad089df13bc4a78b150b9a2cda277cb3f169a170459141a189de068248ad44f283a560424088c0917717f42fd86870cfe602a40fd0bb21961b7486245c385b60b6403f45af8b862d642d78b3e8b87170c2d789b68b33264c2cc4489891256da0fdc02903f623222ccc48123f6207c25d437d9fb20a7486a428984fe43340dc90a084ff069c4dc4185a2863e7c0c290fe83df51e499d91da8343337466b40e9a5621e7a037c9bf10f62bf2025c7a7009619fc3c081c88097477498b86d701d22a2c36b9363009601bc0d089bd01d22a34aab89a5021903a6037804b034205644de87ab027600bcab380272aae4c5c41786d7134a4d8c14487810f4e19fca5388bb00021cf43b392870696293408680ef050209f4172904b045a52042ea8b6d2aa603a2086cab7034e2602074ca07190209fc6428a4480df06840ac891501d201bc3678481130a0f5498c859880df068402589d70f56555c0ac813b06fa0d2c086891501d20a0453e827504fa0e3c037834303dd275e1be81a1009603bc0ac81e081d324541be81a102b2012c36b87ab23ba1e9c09d9557050219d4342867f021a1e7c1c788bb069600043b3827d1546598c07481ef949e218c0f7491580960df407781a102b23a6c09d4141828243e20f7d14d22b6460c83381ef21d50df60d08159122a57e41be8915034205643d3961b2cc524561be81a102b2012c3c086d723ba1e9c09d86750cfe00bc08694a32fe21d9c778966301d24a1c4ee83e086fb012c36b837d08d6477448a437d93da06840ac804b0f021b5c8ee87a7027619d433f97f1294e275c2c68915175509fe13f837c939b06c40d68fc48343012c0d086d7137a4774140944f262e03bc172825114562a6a1ffd44f167106864de804b0dae06844f783ff139a4774a2749efa3ba012c4de944f145211d409893872d062a6a4f6c9bd13dd0ffe25483fe83434774025944f0f4e19fc4de87810dae06844d28bef13da023c3b19186934b12a44d24befa3ba012ca2789bd1671068602591dd289e06824dec2df009521ee4de887a95b71c5c1a84a7da4ba16424eec3b1050e0c5213fc9bd2cba038406b8fec8343405c0e190b281d311ac2f3948480f3) (ReplayFast.packedGroup 6 0x1624491858b0d0e19dc38981df008b53f402241df8cfe19dc37986f71da252aa0bfc051009e41b45504171815a17ec02f839302e205fc6ab8dc91b8a370421687330d322a440a9417f815a079446d417180be0e4c0b88d571b92113c6444171815a169c0f281d51d4d02b6056817f03be05c451d94eb0b9629ba0b8c1710b12162c24181de894f575c26f417f82e2162c2c481df29f605fc241449d83822ce20bfc051009e007c010817e867b013c02a84dc83bf02b402f81b59b3206d42e58dca836b4774bb840ad815a0eb40b894fb03aa1c12056c1b5252206d40ef873d02e202b42c585890382272461841df836a1e040b8805f039253ec0ea82810b4e05ec86489cf03bd06d60da81710b161624a7d82e105ba0b8c241899d07a20cf402888f689070b84171807e836b16fc0da442d80be36642e493cf1a2905c60b89291085a05c402f91dd1a2a17246cc444fae3a3662216c171252205c402f91dd075716d42de8d0a85db07549b0422f8cf61a0c37b417182e2162c2c4822f083216242c58171045e0bb452085a51fde16fcbc942ed8b12162c0b8822f05da16fc6ce83bf0756236432b85d324f634149578d9687570e4c9e142ed8b12162c0b885cb045f08bc1c983ab0ad60bb46de8d9f03aa4f0c47187b90bbe16f42738d110d8a3fbcad985a3089e332a176c56b0a5e16d46e787330b92346c7f782ec883316fcb0343ab8d3e10b41d585b514de10621d5ca5d07563442227cda9082a18bc898862923ca039caf7442d897a16f4bc940f98d3e03e220ccd1b07571b141d586f287eb127437b43c19952105468343ab9f2a227218ec3b52f8d0c66a4c86f685db334434e878911be21942a284151b850b0e1b7807e82e306d40b8877f0392017c0f282c307565db40ea904529620bb408f85b518350bb62da8b4685871dfc0e4805f18de52c40f2976d02f6075482290cd03be047c139c5cb1835077e57a8175168d05c602f85a703ca05c40f2979b16a506d602f817282130ee41de8b8881f35f5c37b8519113901f664f83c117b5017e07c807d0102102402f827b02120a044ea41098bf61b5c795810904e65ac2084cf2b010210242fd87130dae16242c581c1241e16ec4008a7e81f3017c03e827b1a4a03fc04084090bf63cfc4008ead01f228240ed81b481f303fc2fd871301f2077c02a889514e501f6161807d0efe042402f86d729f60bb41fa831905020ebca4f940d06390fd602f807d0e7a0bb4141879885db0b0c03e877f00be1b5c1768319293e1692161c07d0212017ca7d82c305020ebca0684bb063905fe0bf8b38863b269418e42c385da1b5c02f831900fa0eb4ab787970f2a53ec3bf817b058611d497c82aa858727f41614319a66657cc2cd42ed85da01f402f94fb0f2a162c2c481c108e90bb602f858b0b1201f43ca81c10efe53ec9c382c38fa62ce20dbc1b7096d07060278afe80fb0b0c0e082ed00be53ec0848319050205f4a9d95e50da620b4240807d0b5a0c764df895b2eee2c1218cc5a7149d0bb602f94fb0586107c2d389ee8587070402f94fb021213742d3855d11190a6e21b803284e7282427981a08383169c02f94fb021207043c087a7050207248fd8cc08383256cbc941b789065af2084c05f0dae11ac9918a13090204243bf81b709aa20b20dbc6d700be11ac5099323090204240e080f704e611ac0db81df0b3509ce033805523fa0b920e0c8c126650426a5c86d700be11ac50981c102124c8c240827309aa0a0c916882d02f62912139d4b91015077e2c580428383349436b805f08d6284c0e085a7270e068a0e0c2b312ce135414195d48213017c23580f700a2056448b809d021248742cd41b78e7a166a084c10900be11ac0ac805101ee28cc04e89170b361fec4dc41098aba1b5c02f846b2646284c2408109036e0a0c13991dd07a21e0c1c184d10b4e068a0dbc2b323f9063e0de8fe481f311ac389858b002e1db202fc31900be03e42a7846b036e1b5ca4385fb1a4a3cfc7088e4f1d5a063ca8341b796b2517a0dac5fb0dae110cb5840f980be1b5c237923b1b9a37b2068d15d05360a7c7fb405f83ca017a063d06f1f2e0624879407180e2025e04b81b703763f1204bcfdb03824242038d009215a06d4879405f812e017c038960102b205948b1409f8cf21a2c25a409780be01c404b409b86c608946594097ac020564144407181a2017c3b1876908de0c6436b80c7094e01c432c809702fa0b0c04d861d0c36027c2ad8384812f031c2c58071107a0c64251849d00be1d8c04b855b0aba101c1fa409780be1da4063858b00e220f44d1407180be1d8c127809700e20b0a04fcaad0ad1025e18c80c709461b5ca44805f00ea1d8c24e84a708de521c2d3877f012e077c59c40978aba2a6c04b95e3013d025e26880971535031e02f87630b1611bc063831d00be1b5c23780c70cb21d8c2c58319051201442ad855d00fe169c9d3877f05da1c94a3181e7016201c406680f8818f017c3b1842d0aba156c127807500ce0c642d3877f294e1f4c39282fb00e221c454d84ad0832031c23a442d939a017c3b18289012a0b0a215c48125f1106626e848109b6526436993292ab50c76161808f06390fd62d3877f2b7228aa18ec2c3012a29aa161c17d230d02b654587aa80bf0c6402f86d708d602b4ab7859b02b2)))) (q (q (ReplayFast.packedGroup 6 0x1bc414089f30dc915ce0a285e30f721da40b3c2812a1505164fe81450cd6540a0a2c9fd011e020420486870e262af40a280ed2c8629ec3c9876a828b27f455e871f05de003c2b185d50ea2020401e81450bd603c429485730a2255042ab906d1e5e5c8c116893311aa059a55ec713157a03b4913876e957b27f4af085f093fb1c4c3b78d8f0be227f425480890b552ade6e682e495534ee4a8f4a518cfe1a2433b86f71b9a23223dcc7b9259a39bc0c58e3893fb19fc2fd87130ed617cc3b7846d04aa03fc07893372f9e3af491887d2831b39ec5288dfb031a39ba4e9c7132a764aa43b749bd82c219fc33b965103c21bdc6e6466b80420194094448f81de27f4335406780d2019c24749939d5a2fdc72746919f3a26f483d467993262e5c1da8c4c87eb1a841fa869083771a8488695370df106be33c89d2834b06ec0d781a51fb52a8e71e80c886331b0c18c4a719eca424449fc189204108562fd86551e7e3ab40ed82148c2318446fd8e99032a38e247bc8f7069d16de2db91a284cb383475340298052007c0138265127d29be35186c32cd203c40ee42f585ea29c45379044945728ac7f14183a25a41bc0c190f2825712a428f40cd819a04ac0654a9b8cb61be2545c6f7150f1be4360865a889358bc2408fdd089125de2b38a6d0ac601544bb829883f707ec1154a73876229ca519c5a10d4a5a5219ec33d146529fe2c293be88f31cf423c80450edd29de8c99081061e4552539c80305e90c36b588de3061929c6642818b2199276608989d91f0206548224a6f830e40ba510c14314410a9e153852290872a1c42142a19ca23a3c0c18eae81a303448b5915705423fea527c5a12eb524762c2924c918719f446149078c3e2a5a049c0f101251c8e2b18a6d0e46241a19eca4f032259f20a2c91d02890a6e19e829b09b923fe2b3805511fd29b638a856293ef3e344fb90e693d341f48e7854323751b6601c803b206105164f486d9028a406a529c7572e7527564ea8a52856b03bc15a966894d747549274a5d88ae13ec9688a128dd717ec375464d8c9a2af2529ca77223d294673d8e98949f40940c3903483f707d40fd4a49aa3e04bca06951b2dc1281e0448a0693ab27540c3819120512756862818b2079200e1d089d48ff7200c3fd4a3b98120d8a1a4c457069128ce86f905903064452515cfab03063f3209ac12f025a503409a4a1388ae15fa504c5912281281e13186a7143229d43484a0596a218da4fec275095d27de0c4906293c7417487181891f1127860ad956893ab0e5c1d28bea860b0d743a28304928b1d141ae82e9077242fc4a249bd831243f2386c6c10e19190e30186429373060c7d749a5a8ee35224d1c9cf07063e4a220c0310881186630c83ce933b21ac3ae8cf492ab5ccc4aa44b78a2a1a8425b497985ba1b1cbe7495b87423112491c733180d224e06e965c90d3047cb50400baeee002c0c2420d8e7a0832403cc6f180d1f06bef974a8c2b000430a47779c863e42327cf9f2346065483f462586860f82202ca511bad043e087840484430884327862487fb0ff443447598e521d6230ac2c30edd13c6399872918cd12fe3be82e90e7650e2212c8290639085e2fc87770d2a1ca4319874708fa281447088df1142222443596ff0c2a1b7cb7787590462109427884bf02a21f04449880704b2096c10b470ba772072499340ab8a4a0ed438580aa916713ac34b83b52e961c2c05588b292331cbca72437b86f65b2a47bd65706a9213e8d08553215120fe1b483af0c2519262989788841b08343ce445f8d821924af3845f2af520b63198a048a5b14b4a3548039006061c0c59042900740b40c890ca8ff743a461791228c8b1164322883f0a011f4e6a08ea68f734b3474c42ff8d8e0b74b2242f5a0ce44940c190ea8167009c059818484db0ec417a820b062907f613682ff03f90b9e02382e68cf719ec34186f08f2f1a0434584e08e0b200c8b5410d9736043461646f5a5224c5c95c46dd8d4e50b236cc91d13d240fa33cc233047a455a2bac081081227522b8d11920820c3c883456d8ae215d42b68c148ae330142b88c0e864b2494145832506e516f633c89790b7919e64bc91408b331194ab54487890e1664af744878d8a1384af78647090d188e3238a968c3b136cafa84dc8c372b6c3b745df8db200acad445bd8bae44fa0ddd0cd1fda06ec896459988c613720bfc17f15525d72259c4b30b3116de8a181931f3d166e5348bed073e31122accbe915c22dbc1ce8af48a5303c4a2a410980ee5f6203ec10900f9146600094648a0f1ccc398873518150dc6399847c85870dc416144e58e2a1daa26fc89d0ed5132e8a185d923a112ae28395df2d261a1413a9644894f1a8c941444f842a5ac2224c6c50a0e129c7f7442d94da3faa18cc4ab0ded02c6058851901590c161de8fe7170d095e3a283b905d25eac8ed412785f2049c1a741df81d60c120d5c165253d049e0b28e3d1ba2049c12b41a988de11ac37a417f82fe06ac0d4900682ff42ac0d78fc282e31b1427240f9810211542248f1c815b1a8418c4045808a018c05691e502fd01160b880ad2a5a05c42c480ad124619fc34386770e26162c2d281df008a03e20efc58b015a19dc34385891246169461f805f275e3ab20b8c0ad0e3e1c440b88f39015905c62d680ad02e2) (q (ReplayFast.packedGroup 6 0x2634480170e42002401a953b071e354c33b87130f361da4007808108123c04400818c806b0da407c9461002e00241288165150203bc0b8846b107a00d44e6417181f2005ca308a8100121da433f86770de203e4a30801704a205c20e0cf011c9e0c447604171a492165433b87130f3602042048f011c9e3b044008be7062230ca07cc01700873ab4389871f0e423c041f18a14802f3ce400480450e26005c0af888b0086002433f85e10f4e22ec07c40458b0a01120abc88b2a15010e2c9846f0ed9005e389801702ae0b64021415782ae1c4c00b876c82af002400b846f0086020420486870cee0a0425a85a51732002433f86870bf617f438985850b1e1e9cc0481c102e203e600784ee8087542c00bc009001e17ec2fe871302ca1da407c82190bc211ac00b80453012055c02189271236075449d4157abc2055c691421980121da40ab800f0102102433f86870cee17ec2ff85fd0de209540228219301209945ad8b5d112a153cb2b88a7050257a425a8cad1e55099604092071d81095600487690cfe19dc378815702ca003c04084090bf617f438985850b1a1e9cc0488bb02a609542a781c110f6200458c4255967a173458e40f9801203e42f0804508d6329210cc76902ae003c13240f9843217ec2fe8009008a60243b48157001e02042048255050203e444a880116b50996040840910022d3a12ac0090ed219fc33b86f1001e0204204854f16a62d740ea850c843300240ebc67f001e16143d388bb09dd06365b0839915e5055e38f87190e26093418f87d480133ce404480090b4d048634486770c69038e05a8ea301c63a52004ccd90012003c04086770bf61c4c3b589ad024203fc99b815714ce1454aa182190aae2c0459d84151649048600786770bf61c4c3b589ad01fe095499b8a670a3a24c410c80351ca603c62ab891280131c4c3b78aa900110396760832b1da500262ea800925f619fc33b85fb031a0bbc078827d0dee039499b40f181e217543908339024106363a885d51d5a02042848f3281f31c6402988a7068a23c2078c7130ede03c40c6955d1bc20a0407c400981023ccc229800f0ea202047998f2b1c9e0024708418da77203c42ea827b0243003c3a88081007a102479987b11d5a3b04727845302962b544888b2b016a080c96a40f1a7721c4c3b7951f001e02241c98081081219fc2fd83b1250a054c3d88ead1dce2cb45958b3307ba18c2072ca63088e003c3a8808108123ccc3d88f1f1c9e1554735400f83ae03c40c682f702420bdc0c680e501e2003c009953b04c90bde078818d02be0394235800f008a164a0c6c0e5031a18443dc95e11dfa3a9c0c88e4a85b303fc3b6418d81e2003c022867f0f4e25f2090d53b03190396072849d12ca0482072c0f1001e1c7c34485fb0bfa0bdc02285890b1618443dc82ef0ad210fc2dd941d01ca283416c9579049a34b217bc0f1001e19fc3d382f702a51276078800f0ed211bc24e815f0b2603c4007867708f201144e985a704c91276078867f0f4e054c007849d0c22011417b449d81e219fc3d3815308de1da4007871f0e421c4c17b80450e22162c3dc83351402023c4908a5085ef22ec4ba42c3849e313a090d40d01e3075c389876f024203c41b4922881e3336409080f11116063207cc7130ed6095419093310042057433b88f5189603fc9f680f929562ada078c12101e2222c132ceab1d4d03c6090815d0e261dac078808904c903c625480f11d7a0bda132c7130ed609540908d5302ba19dc721866b111604a40138a5101de52ac5508ecf1849048609081d7801e0792090c00f01021c7c09081d704ca3cbc17785631c963a9c73385430bb2154c69d41d783ae19fc38987a70ed61dbc4d682550586550cae4850f00690b0e007897c83af075c007808108121a1c33b84b50b49075e090800f0e3e17ec2fe801305de158c0eb959925f5075e38f82ef0ac654fc04084090cfe1a1c5fe84db0aae513c67c8e9d035a385a090c00f0fa602242d340f98cfe1c4c3b581dd1b99004e0448e04801f004c07c953b1c86003c2f18120801f1c4c00980f92a76390c2c6858f001e0634445849d2a1503e607c80130bf61c4c3b5876f135a09540ae93370cd624c2090ce6703723a2207cc0f90be1004e79c800f0cfe19dc00985850bc617843d386111176054c0eb86f102421b920ebc013001e178c30887691326542a0a2c08108121a1c33b84b50b5504864c9854e8027004c2f280f98e261dbc4de876a802717c400786770bf61c4c3b5876f135a03fc12a933714ce1474ae48219006a155c389876b0ede095447a82c3024227fa007c08108121a1c0a2858f001e04a4013801301f203b42f38a7a81f3004c0a2858f001e1c4ca9d866b281a163407c8aa701e2010c1618ee281f3390cac08b3880270514007953b1c8616142f185e111760ffa007c573028a1e4c3e985fb0bfa1614c0482ef2a82003c2c6858f0ea2020401e87130bde14a4836848d2eb624cc11689030eda03e479b8017049a3b0400988a30f7e190c0eb893a8027485c40b80128f271a1c2b981450b0a020420480ed0bce2a7c53d9581004e38bcb298e608ae705142c2858d0b1e19fc33b87130bc617843d388bb02a615cc8368a0110261b94481854e8ae7051433f87a702a616142f088bb0bc619dc3dc8a3d0ae6) (ReplayFast.packedGroup 6 0x11e600494a0854b0024152446b801212ba04cc0090131041e0048106889f00249294445801248b221cc0090e490f562e585f10b56145428885170a0a0f52213ce4305110f562518427074a0f5447187f3061a0744b8281172fd5109e25495c50c2a04d47c889d9263a4e1c23a440d812a11d21f1d76718c10f766a596fd17590f5e1d2840d29890f563c589fb27350d4e98b9285279a0f2c17c86c92c3e233cb2b8352879b0e949f994c50c6d0db62e98d0e86a72a5c3b94347827223fa19cc9f92ead0cce1d286950d5e27ec46c88e50cae47d41df96fd249e49ec37e8663170a263c62842199a1633ac34a89fb0e66239454891f51a125bf410c432b9a8e35ac6a443278d4253c2190d6c118d50c7e641973521990c362e48cf485df172c17782f78ba235f2177c6af0d2a4cbc2e88733298a0e944728a9123ea35ecb7e8bb90cc60b2c63642d9876243aa16ac0090f06527a15ad6cd28f2248a156cb4915ee0a661cc88be822b04545b2428d8b962d1212ac6c72f7906960d28254850b0e7c33186fd0e062d5213ec5cb1605099e3a383610c721d6a132d36b27b1095eb1886b684ab364c2e28dbc846b174467b4221805a00fa08ac11518ad08661658b9c842b36dc0b681d11ce1078e87991ad225a469c484906e83af070459f85c5169907062e585d1166d06ae1e68f3c834b172cbd3418f82f629ca0c6c6ad2d85061e444928e82cf283c59c8ecf143e28e440f416586965dcc1e841578872247a090c0090241054e17a82811f21051e0048326828b5b3439987291661038e0718145031e43020a2c1a703623f3a090c2850569045642a8ac481ff00241a340f9801222c2078c7170edd0396bdd8aea80b3105402c400f88a2003a071c3b3034902d61a9893c81630e544a240a994fe11e204dc2e3016102261ca825680271acc00940818d9a0882033c49b0b31015e1568aa4808729b44c4403d8d1e277a01ac7371291005e38a829880270ed4921400f89260374ac692d70a01002679c800f00ca004c03195a70012003a009c00f002600d2004ce530012019c02a805300a217ec00b40358012019c02a805300a21c7c2fd871117aa155c5168a23144a289c316950d1275004e004800f00ce015402980510e3e17ec38880130bc2005e2ab89968027003c38f871100ca01a400485970be1003e0448013001e30e401a8043007a004c007800901ca038c00b8056806b0224009800f187200240448013006a010c01e800f0012015ea9a805706c5010e01e8089001e002433f868701fe0a3423184db0e3e158433f87a712ea054a01ec013001e002438f859128be118472185688027010c0078013007a026c308808101f202a405a8ccf150102a600480f08137004c4c9800f015102060048081081219fc343871f0bf6138c07f828d2a7e15d42318363044a355404d856109b6325c69d842719d9039633f867701c903c613380579d5a1764799403d801e004c13e803d00ae19fc33b80e301cb1bc407240578e420ce400484e301fe54fc0e08a3a807b0a04009c03d001e03c4009894d00ad03c633f86770dee0396004844f1e56176c75640b581ee02d2071c00f002502d623589168153002446d82668113010c00780090cfe19dc01e86f3042a015e004867f0cee1bcc9014043801e079201ec0090bf60b5432a40179aa62a02007c00f002e03fc2f080f7007a179402180570a365b141b640578cee1c4c3cd8009010217ec2ff8ead1e663c0479f80b508a6053c65a8145080a354c45783a301c9010e01e80170012045201ec089002e003c07f867f007a53b42d54017801e015c2f280430bca02a400b950a8153010c9f780272abe542a02bc00f0bca002416a803d8bc20632007c009010219fc33b85fb001e00f42ba805701c6138c37880a91e7d038e2f181570085015e01e867f001e178c004867700ae138c37880e30c22480a054cf2b1c2202a4249816481c7002427185e30cfe19dc37880091326480a02bc03d0cfe003c2f186771026253402b403d8cfe003c2f186870e4200f4078953b281a038c13e80ef06665b142c183d50242061a078c00f0cfe19dc01e80f104fa1c8419c800909c61bc400481ab061903c601e800f01c7178c021403d801e178c01e888b02cd00f61408287001217ec33f8677102619542a7808108123c3c2f180e30f4e054c00486370e8a17ec32a8081007a102438f87210e2602247568e4f142a3cfc4008ec1028e279411d80f1080a29e438782d6831b002404084090f6203c4b58414587ae3c22078c0090bf6308c0784115806a0db2007c089001d015e00485fb0caa480a007c145001e05c42f8400f822a17c4076867f0f4e054c38f856300ae540c04084090e42489c19a800f199e08d202bc5f11ac2015a0c3c67f0f4e13ba08ac1150be105c60aa9218822b03b41409227001d015e38f85630cfe1e9c0a987210bf617f408a80570b7611142ab85d3010210243d88ce882cb068466a41219d5a3c040c38e8c81f3002433f867703c503c600485fb1ac900d61289432802f0c84090400f801219fc33b85fb0dee19542a795350c6d002600780170011003e01a8e5300aa014400780f0806b002407c80179a4a005c0eb803481f34bec00480170e2626a43b74017802e4bea01ac1e50011005e389876f137a002600480171a55))) (q (ReplayFast.packedGroup 6 0x4a1c2c685e103ae1e0c0e487850b5604ec17a89d927aa50744e6413b8f0607240c0928705f2190c1318f9108d608d4a0e82810d96137457687632611035e943809f85ee34c203ec0290b0a027c1b4940d029a0874014809f06d250343c283b10ece05ec02b858f0b0a0bdc03e878123ba15cc09d83ff0ff1027e3c280290b56015c2c7858d0b0a178404f940d01ae0536025818e81af087401487850bc216142c6858f00ae16ac0bd809f281a0ec43a885d50ab20bdc03e91dd0bba091c06b813b8c722cf206bc7ab076612343a8833d0ff22754a2784ad1456011c06b813b0ff607a412085010c8a218434c89d1029a40dc08e83c482771d8c50083e0813f08543c083d10c2652cc4aa813b050e00bc20e809e842b072410a4643a7aa17f640e9500842b000417889650bfa16442b9893507a209b49b188d680af0874014858f0b1a16142f08057079216549f693d50c860e1202bd31700ae0da4a06818f8f0a063a02bc17b0f0a16ac98b866300ae0ec4a0681450d2a0bd457d8299169905165b88db7174a59ca02bd3170f0a07340bd856b05e2015c10a8695028a1cccbe8878911be21942a285470812045c04f89dd264d085610a8b708cc74cbc98b87850e66198ca06818f831e075a331c78512ca18a402b82f70d5e496c75783e51ded015e0e480568c871d9ca80405780020bc44b285fd0b2215cc4ee805680fb327c03e8d6f16e22f6c1cf82590c0a36da31cc5c50b9e342a0a2c1451aa10bde2e582f68c6b44b40d690ac8c3b602430e46318a3a146c31846118d8a28fa2fec0010ae652ca02bc05706a1087601492910b0a07b43c285ab066e08d204dc1ed0df2194c3b18769113a15cc10e83d101f25b9404d4385a7ce0e1211ad5c5046a172cae244458d461112289c2ff09db134497e92be89532eb4bfe8d3887c721545d643c5976630349e28c64871b17142e48ce8863f489483542b58d964da4565843b280214e444841e382ea1ccc174839d0f12006c46c86711919051614c8c6a817318a43198512805300a40338145252216840f180b915de2d1c58183b723ba4c5c58a838d04b20b449ce87bb117a4a3a05cc1e302f6168405c9767188d02e60bd81d12eca07440f18c7d0d2e477498b8c51170a13ac1dd8c6f17c60e8405c41e38b425df40f191dd0b922bf20f1d77d056a078c62491dd0b920bbe6378ad2856b47742e48b1083c747742e48ae880cf00a40f1814500ce0ad418f8b4c856b00a40f1814500ce168415a85cb05de2c3a15ac5cb15f5019ebbe817b0b420f8c63784ed02d60f1415a81d12182431c25483d10a860bfc36392ff00ce430a276cc6117c6074408f83a109da31fc1ae9125208a222c88d44ed8efe1cf46308c470a1247cc4118c78895331bc0bd90c120460f4409697950d8e4c0497f43e399063544b9a97c107360ba408f81d1076e30f218fc961130d0ad62e985f10a1633aa0f1c029028a0ad418f8a29005216840bd877f0baa172c5778b2718de2b64bdb853f09da2d2459b873d16f629fc52485f1051211b41a194e703c50db60e883972d650c7e15a817b077e0744bbd83e306da43340b5831f18fe1f1447991f518de503c5f1431f8efe1cf418f436d83a231f41cb816b055a5efa18fc17b219a05ac9dc8be314921bea15ac5a1056a2bec5878b4d05df2cd462497c2856b05ec0e8977d063d0ab6174811f1879051601485a1022b0eb4a4b86a704c6502ca91880f00ea092c7f8402980524a4417785fd054e17c40148289056a390c8ee931725460cbc3d386ab26c6139c15685ab094612a45258115169617245904115822a0db40a28b4715ea05d403641458d2a18cc8f8814486db2b1c55a8ab90732085a156cb730c6e1a5415642b58f560db49dc8343056917f6177817a86db03dc37a43339a5e0b445d342a7854e17c401482ef02f616ac2548b910eee2ce2177d28700510a9e8ee8028840b11b4153402985de081401485f10b5614141b642ef840a00a46de42bfa67e273211ac5d304690ad61d883e084334a8c15f82b8840b17c42fe80290be2139c17785ab09520ad41028b47169a2d2434a814511c22224bd9863b168508162f8802905de16ac25482b5040a141427386110432174c6854219874a174c10c83328c2336dc6888dbb0d2a1ac4b6688e111121b7c31d8da8856b144428b84e70c2a18445a38b4d0d2a0ad447088892f6618a4318c8d50ee5184628b85110c2a04d428288d52b961dcc48e81370c9a10fc9378f9085df00a42f885ab0a0a0bbc59b8b4d0b9a2c52177c2ef2b8917fe5e789cc8bfb14542d54029805217c42d58505130e0f562e48b22805317c42d5850507aa172c8674009801200a2247c009091d024e004809287eb00241fa431980120c62224c009089117ee0048a6e8bb70024b3345bb80121dd22ccc00913c11646004870a8b17002436e44ab801212aa253c009094d146600485188b13002439f457580122f921c2c009070915ce00495828ad30024b344277801209da15cc0090571155e00489a684e30024138455580121c020efc00903bd153e00487a8839300240e4452980122292287c0092be1143600492768a130024b7044ef80124a32271c009293d13460049626896b0024aef44af8012199224ec00909a10aae00482aa8223002408842b780120ada24dc0092465) (q (ReplayFast.packedGroup 6 0xc3e23189070c3e1102171d1d92b95003600681e48207040ca4a41f39826174461041b788da092203cc0f5244d00368be800d22f2178c187400d801a4294028856b005207cc2a68e43001a429467e90dd1dd2415c03c81b71f0d01e600690a519fa43740c4800d214a33f486e80791422075a0f9c00d214a01442b580290bca45dc0aa81f3247233f45788f871286526c82b814b0072115c2b5800d214a17541978ffb09922a4c1a1834b035e56d41a4965d26165fb424696f283e7003485280510ad600a486e800d214a05540de949b1ff506de23c8079837a3fea006c30f001a06e486e400da2fa00348b9833f0baa178c8bc81f32472415c8bb8ee901ce11e437695bf1f0e1b4c25e894300f2123440d95b280f3115c2a980fb027e51a427d400d881248e400697ed0bc645f2006d23920ae04fc19f9177064e175477483c1001a11e47c3894322fa178c0db9178801b0cfc8bb83c1064e11442ea807909f6218442f8841082e0034a4582e2878312f4adf84c91ff50b8e7c382e324310c9e2468493064d0cfe2f2917c864f590c7c3430fa22606c60d881ad214906c60d881a703663fec86e916b02160d0c04a81cb24360f82004c6a300110b8e0aa90a503e7070c7fd41dd81f651bc18797e6836f154c7004167a0e63d8483c84fd1f65026e34f84ee80b3009402c809b2522171460b40ef8a3a077204dd291013502b609883831ffd026e02c80250046018c02c83a310da00942ea87510f22171451a83ff1b15018e2e2821c80b34a4401280232fa2332c34e8c211b5210549ac8b4c80ab0c846a840258b0a00943b9805902c20154b2886f880b31614012899b0e2a389c15880558b0a00944cd87151c4e18c2012c05500464a440318ccb0c8e331435a874b19622c0c01280591991009602a80232522018c6658651004a16145208a7f005222a4bc885d31951018e2e580232522015404d85850b56018c032409b80464a4402a8651004a16145208a7f005222a4bc880658b9232ba02ac0230ca2108401286530c8e4a442c2805500ca1cf434f8a4114fe00a40b088a91ace4f6cbc886f720d61b1c1a1809b022a05ec2fa899f02da059a04dc5cb00a901a634e85070f11019601185ab0b0a018c32886530c8e20542f6892b20d5018e28585e880b30efc3f64055804a194432985850046015439e8a6d0a0224ac6df40558046194421080250ca6191c948858503da1dbc4d580550a7214dc02d89a9119a525400b85ab01ce5e44835843f06864ee402c89872782174c5fc83c1077e41a202ccda91a2201646a8405b804a161428040558b0a10e419f8562804b16142124023a522008c28a83270d4207b401285f10b0a112411a4025a522009402d86510ca607b402a85e3066e018c03f801702aa158c11a406383da01542f183372522008c02d8515064e03cc056845d2dca158411a40558046016c32885150d4206da012c02500a7019403181e0804b216c01280690b0a4a4411a40258a2a016c3b485f08047008c28a85f1004a014c010804f00a2008c02d85852b2a0d4417c96bf1671009602d85150046194c01285f10b0a01cc07797cf0d861b1c193809a804b23442f8402380b619443298515064e03b44bc81f32f9e3fbc361802311a2005c03f88d502aa186c54b895722be08d2011c1f32f9e016c28a80250046178caad966280470154010801f00460094028851503e6230c076805b2b9a4ee403495130eca2324af583b10a7603e20f9c05b0ca2194c0f982e1919a0194b2841f380b61b9c28a81ed0ec6123c2f4406980a2014c30d405b8a2a1a8433d805b096207cc0348025083907cebb485150cf6016c25b80ef03e60b8446892270ee507ce28a867b00b61a8425885f303e6009477841f3aed2145402d85f30b1e1634241405b83e61dcc02d806502c200a202dd76903e61454171805a83e75f8c28a81f30c1f161411a45eb87765fda2eed7351905000e0c48543000515662c285ec8a834774678452d8b0a012a280c0290bd908961b182250789041e083898c89f345b42b944cd8732185c23e44c18e8a2b64bdb816b1b4e2de427185d317f110ae1d6925d0229109602892de87ff237c43288e110ae2a0c297869d0e6610549d891ef0ef2576c9f585450476116427c431d876a333418e43c5ac0e58346ac433583920cd21b8c965264e4ee432894ae86d701149dc433d8732096426086ff0e06133421242f787320dc2150c6ad10590876150821d197d0bd63948745296d0afe1df94b6856300a42f542a18b9632e2123d1e70f6e243418e421da3ba329c2e48cb8842b49742d097cf0502181a0f4c5f90e9e14b4462418f83022b0479e8ab5157e07940bd81750fc5060655f94e1157e150455a9291158e1a5414c414d829a2d1a0b3d73515f505362e58b7081af17242e58d34811b023401491dd2522012c06b408d8052178402b808d030104eeb9a8afb02da320a046ca8f03ae08d404681670275023654786d30c1e4c6494b898502be02340bd926f029902367c882a1011906063c285aa82cf2a3c94b9653056213720a6c42b267e4c74165861c828b1fdc6b9413b857e0a2206bc6391afa01f62e48cfe80af0874014858f0b0a178402b807d0f060be494381c90302035c3b4876706d603e42b993e72ec2059c17b814481af161406b85850b1e) (ReplayFast.packedGroup 6 0x10f423c84cd07a21484a2a922701c5148623c80ed01c60444b5f44cd8da615a416d8ec5097d10f610e951f087a1b4c0bd84451f2112fe369892e888b0584913965101ce3b14bb9443d87a219e40bd80c6843b08742df843c843b10f410e84170d4e31bc5f9826f06c602a4254421d887a087463785cb17e1087608a843d088a172c2e8821d14fe331a254c5d1043911161378ae70a7e02c221ecb0f087a11146728c6f17ea0e841ae84a9075a0a8c62644a9961e31bc5fa83a12305111666886a70efe1cf4a7980a92fe205ec27c876f0bc60a2221ec5b51995106639b96db0a890ffe52c849287c7136446043dd8b6a0f146e186e319a10e5e315830a86db377443a432b8a7e31f210fc21f2ee50c761ca84be860b055494942b583a205acbaf83b712f509be1df81d10f8a4754a07414f8f4e19d42c289c900525fc2058c0b123ba2eea058c26f196d0226395874507720e54174835d0162022429e90bf0a42053c41888cb04060fa4bff80df0c7e0b5a137c5cb002709bc6a882b51a96026c6a7801304de133215ac26f25223542137c26f0136353c1c986a081370c146a6831d1aa20cac04d8d4b004a4ab204dc3051a9a0cac18e8d5104de0e4c04d8c610d5e201c1d782e9164e08340bd816b03a217445aa90cd1a721d2c2e985e50bc6352415a8cea86570f1459381db013631840b593d0863b4c5c5d6826f0726026c63091dd19d61afc05d880705d20c743d382d10d86352a182cb2704de0c141d78c06860b09bc1c9809b18c20a8e1ae83b703a2252cb714013975a1acc34a809b18c20b44123880d116a004c37082110c525a946a396231a91091e1cc824684df09bc6a682a31aa21b7462a8d4e854709bc6a6809b18c20a8c6a789c9164e05ec1b642a381363184948931707c6352a137c26f175a13341378bad013631841dc830511d61edc4b982a31a9d0c163a2924f24f61aec6a48ceb23c64cba151cb270e8a09bc5d688ed11d621ac8f382a31a961b9cbff88068547026c630869f0f360004b718c0684df026c630826f1aa20a8c182426fa522026c1378c60860b026c63086bd0e8a237429e88071a9d0a8e1cb8b2684df352c168858081372c9c1828c6f060a0cacb3d84cf0416351c6a783a5013639b447291f504de3544257861d07ba1b0c222426f860a351c6a78699065659ec26781ff0e620e9473688e11506182c31488d90cae4dbc1d9826f0002026c5d684190dca12a2137c09b175a35341378d510e8a2e1c47587b7087a353c1ff8d4684df353418282f300020cac21e8d4f054634e41379610887b31bc182c32b060a58ac6a84305860a1d2c3a68d491a72174c1e08cea860b026c5d68c07074207441828d4d0d7a0caca6482d11a961b742488d4e86574a1c6a886dd075a353a04dc4cd0b2a0b2c6a4874b077e026c6a59251075a5a344758d4f29c6301a04dcb2703a20efc1658d490e961ad49f6961f0656353c21e809b180e18742c48d4d14d6503a195c2cb0b2a0e4c19542a38a9a4ab46a8929105451606b4c8b268547352c15186e707a6133698b8d508547153415192ad1aa10a8e5d687291a96133463093cf175a352c67580bb04c60eec17c83cb05a21bac1c8847d119e238410882a28a430ba41dc83950b021482375c3930732584463046e78c5218cc4d246e58b0a00943b897311a960d5cb098c068dbb4904350c32b0ba6174467583c11a711a263149477031d06063448b352522161459886a115d64d8c5969317165e0604168974d15aa1b746378b328dbb1ab41cc882c8d431a249438b348d131614598856b0e8a0efc35086dd0d12232c32b924f24f62cb435d83c116211a263a291db0eb22b543448b328dbb2cc43a2856b15d6022456a8b270dba2ccc3bf81c90dca23b4435875f06ae0ebc54e46e5970e49ec2e3818f165a478c58846dd8e8a1ca48c087588d430efc2c28b310e8a15ac31486a1249e1b744768b3310d6476c6378ad48d1353bc3448b2e8dbb161459886290d421d1492788eb0f6e4dcc59546a18d6a1aec59693c916211a2652a8b2a8cfb1a1433e80eb01311a1e0ff84ce85630b44006401f803e0ac2280c01f0a01019e00f8066856b007c15a408d803e0232153c01f054d00a600f802880af007c02b4615803e185233fc01f1351193600f864c8cef007c39144df803e137a241c01f0905170e00f85c28cd7007c4b54017803e005a003c01f000d14a600f85288ccb007c4994663803e24c2328c01f27b5191600f890e852b007c14a409d803e0272321c01f121518c600f88f884df007c137461d803e239a30bc01f11a9184e00f88d08a77007c4564507803e22aa26cc01f112112c600f88708067007c019407f803e01fa1bdc16f0d2a530c46c887d0a4a0dea1bec7330fb10d268f884d8842f1ac410b405385f20d4200fc053003d01461d6838e809f0df486d40218d3612c200fc021003e013c0288348865b174c19642a3a47a0a8a27ec69709e61f043d044ef83a20ab225bc96f096e200c57c44b790060e8c1cc8ace896314bc23b9350892730742e58c430b924774600448f8926224a231d317031d11763608214889332f46dd444182da1772212c37502f60794bb3841794fa477452143ff8d320e9426c43c1a3c61baa1a4c17916710cfe22b9490864f261c0d8c3d5169900360d8800d2225))))) (q (q (q (ReplayFast.packedGroup 6 0x11c465f84a7279200d202ac8870fea0aa201accdf0c56338a00ac005004200d4301805510ce005465b8b0f00cb14bc4d9401580aa23644338853000a00d4301802104060804300803b05d21ce423b8069002a14bc9f589b30ef211442a2849501ba0c4422d89390f7e1f34a4180a7010e581200ac4770c52286c59a8d7527d6029424a80a308b25b8c41588852f1219242da85c90a6614d46a18d59002a2dec11d8851184613fa02ac06500aa0082032c02100ca21f4b9a967480cb149443e8cb7161e140c338811a806b0194338811910fa00d465b8b0f023714bcb9b403582320194338866700420ba4002873900aa21f42fb877b0a5e105401a86e327621bbcb5c88090832225c2a8875310b221bc24a845101ba0db4509405586ea2cd41cd80548233019412d825d0cce008417480050e72223c3f5881903e218344ae93b10822102c59a8a1b02de0e6c18b83130236046412087af039e1ed2032c02105d2001439c80650a5e14c40588d4308ee097c40c88d900d22cd46ba816f0736140c189882b06ae22141ee8a7f047635b212fc0650a5e00842928503166901960328021111e07c49d8825f166901a61ce806884bf5e2495b850283e320641748cb7161e0e6c2174065804214942818b0f00421494281887d2d8e2cd2002c005161e32dc0f886930042019408a8ce703434d1c0cdc8e30fe60aa2032ccb7189a078c67381a100c900162e2877b004207c40cd852f0e82157c39c8477061603748f7888f10fa59d444b886f0ef2114420a89b3010a211445b889923ea15ac273849904ca1ecc00f94830f961f34b6381bf000a1c241848306800b072c22b86930e7217dc4048755214e0fbc36d82d30f7a1efc002825e860f0c1c23f42658a5e1d042af873908ee0c2c06e84f308ae47bc447887d2cea225c4378451082a26cc042857f10ea1f34053423b8b9205d467a859f0a5623ea0cdc1f100422cd411d8d750136066a11dcb3502da186429885c91a8633d43498739079e2384541860911120e9cae781d1176e09948f183771ad107c6010873903e235bc058869b047635d41d1878911be21ac59a816d0c3210d438397ff1ae508ee0f880b10042026c59a819b98d60e6c0b782e90d36285c50d8739064207441db888f0fd630f4304860b0336046c08c84110816080410180a3152907c601081f119c608ec58783fd19ce0aa41d087eb2d82045462643fd823e1ce434c8059074633943c4835d11be231c43587092ffd08ee0f885b519a107c629780210e7211dc20a874123de157c185888f112e115c2eb887d10de59d422889b3010a08ec0f888790b8a375211dc02123de225c4378779111e21f4b3a84150a5e26cc42c855f08ee1a6c5d2823b2f921a7c3bf8169037a0c9c09d86c507fa4fb42ed900e8477190458341f181ba1f42010cbf5182200848f7888f10fa08ea010cbf5004230440f88883047759d40b68ae483e318a4608898b0d36105423b8991132a2a0c42b93b1092a4fac11d80dd08b2110404381f1242e1ff43df87cf08a2029cb5688668883304420a869b10ae4fac23b849501ba139c2ea898b132226542fb859d09161aac2638c4109fe21dc220885f188a1f34402845110ce21f4a41964c88a314bc20a877902961512220c69f0de10086608845117ea30ac2d88c030a5e262c010855f09ce110431487e91882311434f86c50de111465fa8c111856262c20a84770ad61ecc24985d70fd2371c622862927c911262f685ef0ad6139c0104441985613cc5fa407b83c201ec09b906a886b16d42e283c5004a350a04dc09b0b6a10ac1e24353829e14b41a943f188a2123a0f9c5cb03e50ebe396872f0e56302a1a6d40d146200a2111c16d031d08762e585bf1b3107a6556856283cf185403d84de82cb05945c68b8523ba17245c041658b962e1206bc1b724ba0eb40db8c6f03ce573424681650342035c2e5877f04de13045f140d781ae11220f3c48d03420c9a0dbc48d034209aa0b2c1a104d606840db81e702ca1684220980083cf1b5c353877f075a098c2ca86d5292e4f8c000944308d61e7a0dbc1a104d606840db89af18be172464141b7834206dc6378c030b9230820dbc1a10dae0c0c0f4826b269a1c5c2d0925d06ea05ec11a81350cde079c1e881b7043a38f491380cb01c50876337834f069a04dc11182270cca12c43b08281175506de08496b52afa07841a681b70bdd079e13081e728ee251c1f89311096107a6ae6826a82cb0594ae685b282cb2cd420b84cd075a2bec3be83af15ca0ba45ba821d0dae07a49a68717169a2d8c29785f70c7624643a38b6b2c8e079ca3b89472d6e1b34544843502124be4afe8164899b497420b41e996ea1cb459187c7167e2dac55d81e8887b0f449e942ed8bea44b213ec3c112f906860d0827d0efe0bb41d6826305f20e3c0f28c6f292e510c057847902f2042c4e642ed834209f43bf84e305da0f442fa883f082e079439e877f020e05ec0c142ed84fa1dfc27183d10bea0bb4112427da4ba1dfc51984810aea1b2c14085050b42573436b8655175508765668afb16ea5d3457241a198de04540d0827d161d068610e86d70d4e1dfca8f843d0e7a374471e962d244e13342909647034205ec421452187a219e47c987950c4d133671e922708f2515426683d101c510f610e86a70efe) (q (ReplayFast.packedGroup 6 0x2ddc59a8bc116c5046e3a386970c66063442596c8803303949ef84170236039400c8b7316661e040b7852d091a1b5c8e5934f09365d54bce401982360464358816f0d2e061c0cd975911c2215c44480190dbe102431481a10f0214b43b981472f39066e59385c90231061e08c816f091a1b5c28f8187033e2ca20c3cbc1033e2d3a08dd36301ca05bc08c811b0e5a061c4828462830f0394246875102de1b5c5b491cb0c6608148e9411b96661ca43588697113e4bac0ce8b2c81cb04640c3819b023603942e48b4281cb530404d93cb18de03940e6411b8336046c08c847302de2d7c5988737072e4d8c5b3419b823604640cd8b750b8e2d220cdc119036e066c2e394c11685073610d94c1116a026c8f380911166118a0dbcb6329822cd20c3c11b0232061c0d0c5c91691061e08c8327030e17240094187a9824c5c0d0818f030e20da0d0c3930f564c5c1d9818f05a20fa41ae8c6f15b9066e00985c71669046e08d873d2a55046e19389c90236105a0ccc9c9023714b4014411982322c840cd8b1f02362c8c24686d703420a5c168800d18f6066463794f3162e2b4c27e8ae88343046c2318b22823705bc34b86af014e23bc44481a102362c6a0d0c16f0d2e029c477888906ee2c620cdc1a102322c845918c6f03362b4a0d0c11916424df408c8b2115d24c5c0c7974d05dd06764708889023504660ce81191645067e0f2913c833b4c5c0c7816f06fa2c420b7c4eb162a13ac0b785c5162505be0b78785091a13a42738dbf091a13a4275819d164605bc2b58585163e21749b18b1a816f02dca3c419d89d604640b74199939214b400f416f89d62c840b7819883371d1405388ed10d65ffc31d8b18833313ac5698b15091a13a4588842b18922ba20b7c4eb18de2c8208cc0b72eb22c4205bc8d90cae02da053c0a7077e1abc0b7924e814f0efc93d8119031e1e8c05383268233066408c898683332e1c0b7c74d014504662e583bd0231046e36f974b0d11046693d80f787822d1205bc5d30b96174459b8b15077e49ec1e0828c814f478c14640a596c600145a640a381462c4c05291dd167d02962e58b368147172459b40a18d9e1432045d3332572594401480f70be500d60be813b1d1d00862f28028803739b446c85252db2237c43588e115061cc41da86992dbe096435c862d04ce125c501963301160fdc175401585ba09848cc4005814200540bd816d0036001401081cd0762029473e8515006a0cdc05190268043028400a817b02da006c00280210b42085436383d10bea43c2010c00500361dfc01040a5839a169c1d890e6802b0284572800500360054297898b014a29f44bc9740814b2bec2d9802316ea2c8c17485f70ef625e40c787a11052209c3e493bd0d322dac22e8b768143006c00287830142098c25a83268147005408f80a281431e0c00d800504c612d4135801b0f06001413184b5002a1b5c4c5848d0856145401a8087219e0284051c5c91805028634c878911c61fcc46f88650baa14bc08f93590a8e104c2b585f10396067c0cc808527ba41e2043c3a512b501a6a4b820e80ab5f3c36085150df2008c98a80552cb617c202ac51500462a1cbe74035a81a28c42f8401b800a005401a80550142021c00d80690746028c57d813b076221a2051c6a904c60292034c0150142015404380a30baa01a43a8801b0a5e262c5558aaf17be2ddc58382d1074205b40e8970507761fc43f787eb0fe648f4432887d107217142cf83e70ce20d641ad95c3016e5c92052d47911c61fcc154947911c222243c18f3d0aca2dac55983d4814702842d381e51a7e450a050c06900aa00d400295cd036e327c6e58b71174a098c1d681db07420c0419140698036015401a801500d2021c34980a117be37c45bb86b305a218ec1ae83a103a251d2050d47911c222240508afb1e7a58ec5ba40a1833651e2043cdef16e21a640d04069806a01a42da8a990856327a034c0d70009006e034801b075a1652034c035193e001406b801b80aa00d400a852f000a01a464f8ca30d2604ec3548afb14d2047c9a39359003616d4471840908f6323c3f98c5f0a0a0ce2034c055002a262c0028069010e1a64b84852f01462c8c08f9347074e4d642da88df11c6006c2048d1b10ca1fcc2388547033a0664227856b0142072c01489f4814711ec9f6859502d20e4c00d4087a19e01a616a800480ab015401a8bed000a1e0c2e484e31805019632a91d280ab31040028b7d15ca035c1eb8c44806b0dd40bd8175002a001402a80350b360b6201ac03501ae310201ac17505d20e6c01a87eb0551015600a800515ca2dc434980d703c62dda01ac87d0a4a0dfc08d4015800a00546ba803501ae35ba01ac77f00421684255830c80430cdc1354015802a31ac608839d0d320ba439c817526f1005604d8d750f0600141318b350b9233d427184b5176e0f5c6b74005802a001431485c51a86172467a93c91ad218b43158d73086a35ba00ac035082a14bc00a802100aa2bec4d9813b2d9e219a02ac035082a11dc29780210e72098c02a888311022214541886511c64ec4032854b062210cc0348b7680ab00d400280552ce901a61d686a72cd90156314816d14fa0c9c0eb93c916d62e0c315802516e100d62978015000a18a40108c4d0f06098c587816d00aa17242cf85c5195e) (ReplayFast.packedGroup 6 0x6dc04f97910d3e0b340e68d7f0e8a075c0d6839307421e6c000818c835b07441df94c9193219b435e8d7b056a06b20e6d7910a161b1434f86f104a61dfca7884910e7a4d0c1c284f90c220b842c58c24836f360c1df877f12fa06dc39e84f918de06342158c5518da05ec0eb839302d609fc1568012836f35fc6378d83031a09bc0eb41ad98da19cc5dc41ab857648120d0c06515ca172c56c414392de00ea032cad900ca171456b4065882e47749488ae100322b449b1814315c61684ae6849314b201920a1d29115c24c5c0c782d123ba2b6456987a30d2a0cf40068acf2666050c2c296510a0106163a88a0882872b9424992852c560f2c0d586c907262b7c168975105422b8a06ac18508f22ce2065c09b3006004a059c4d70efe1234353879f2fe202cc0d0847905020a1c0d680cb2c8603b4b2d968b05be07842108155002605b47eb90d921a243d481590e121f6423406a84530285032e0659142835b1a9c3cf81a1050e0a043bf84790166032cbf8848d035a41047f591110db2441c08e811f008e035411b81b722625d54ba785f3033d06de20a840f041106b60d080b3091a596c16f97a283431a9c3cf83ad02f6334c059c48d09ae28c405940cb891a135c0e580cb01672984097812d00e602ca0cfc4cb0449032e353879f075a05ec0e588628133032c36280988067101c019419d8002079a0cdc395054506363d181f2831709f41354187873e0dea001c14b0005050e0a181dc82df1e042fd406198de01820aec9a31305055e3c18a06828f1a3433e4125875e24a2010c5e10041048e17e802d021623da089c481096503c60ae8324800f03c438b80070ed90276003809d0bd1040e879818b20dd03f633781570ac103ee0b695288103020432686130ee5037606e8f3b08f1037606e818481d7135415c867d093903860b6816b18f9037e3f2833e81bb2ac466940d9808a1dba061c46f049102a603a8ac281430624b7b404d8b325a2a01dc0a900760134892403b814200ecbb140a19e0611e40548f8f01ba467c05081e48153030c01d8cbb22a602a2061c0a90baa020c8d08f030bae467c0618447089a06340ef40c38106468405485d7233e03ac8d185d9224a00ec42785d52152034c833813f0072012478180c32f1a1194251953901c2077cac883f30f6a12f4218919c8187020c8d080a90bae467c8d185d9224a00ec42780d9097a134c8ce80df0852030c1f995392335037e041803b109e468485480d320ce03ec09f80390092212442387dd10e6048c092857d01be460c1af87b481b300ec85495bf01b10386232822d01c2058403f40a9810600ec42780a881bf040c07e40a98152037c01d810301fa32ea081c03b1ab65d8a054c0df015200ec85480d320ce03ec01c91831442020c8d0803b2152034c833813f01c25e342bd8a8d10e502a604191a101a6115c229845b0152467c8cd91a52c2e27c4251864e81bf020c06f81030076159c05140df8106468406981030226468cbc6803b2152564424684a3095a467c7c7845701be06e487581470f9e218410384fb200212f4adf4147807642a406987e720cd037e04180de822700ec85480d30fb6419a081c0830076213a041c147010503f60698f0308f2044a072c1d1082d034e01d90a901a603660dc90ea81a748e4041c03b215206b4892404d81b2034c7c7403b80764494bcb81b3034e465c875841f0c4900ee081819b233e00ec80084c9009900ee01d90671e0611e40ce8c7521d501360a391a120ce052c0cd919f08ae05540f0965101ce03b400690011f1e01348cb829f05ce08f411880e52305013600683430696456c0d7829d05cd00ee04190eb1e0600ec7c78479030d00ee0a3816f0a9a46840cd919f08ae175c833808321d603f4aa4978d029600e406e81a12b161234ac8919d009a130c0cf81bf10c2465c27f83430dae460c171803b01c2294c8a6954f234906863e7819f828e46840cd919f08ae05bc2a685d720ce052c4dd857f010643ac3ef96f7037e465c1a1835d2305020e0a3819b2342419c0a58039233e115c2eb816f0a9a042c9fe8f8f01ba067419790010106071c3e7919713761f0c1a1857b01c25e320cec6ed0b2a4c6a041c19b233e03740a391a1029600e422b85d702de153419790010106071c103958d232e12348cd834301c256d4b798c1883370284182418d89a646720b7ccfd21d605bc0c3c1bd200105beabf906719fa43ac7818a1103ae11e463a414783ca178c8d1411982aa526a080c4610b2503868c182390202453206fd1a30052105a069cf0301c2037c069919f22d24004ac086a9093e09d424e82ab105d04068c18f03046608f4120915b22d24694ad082708077419c01d81ff23061e3c19882392aa224049c240e5868a456a054c44d08a646741fd919a814317948d1406d844a4a44072841700da47740508101023205ec05485c905a23452054c9c923ba0a5c0e890bb209a31bc3538fc7015202ec1ab8bfb18a60eec3934119a9e601b2080c42529e631da050c06d02d2502c4cc406d882e01b40b68d9d01423662036c5a700da3674072841703ca41241dd965f192644a2036c06d014303941eb841680db039420b8d9903ca07441d283bb0b9234540368c89014216a408040e5884a4c5c5df81650b924f3c5cf40198232174c07280190232))) (q (ReplayFast.packedGroup 6 0x1a8c2874037807a5944b2d80a903c2194407380f5000601bc09780370082018404f80550cba08a4912405580aa044408640558c6e05445d280551881054631b94b100d209ca08acdb7000a376204fc037025e01bcb2d80a90ca20eb41e8817b013d04469c3975102f5010601b800303c203d4b2d80a92ca208bc37c88c30da2196a01bc12f00060784b2d80a90ca200f4b2880f501ce003408a803723224174088918b1ffa3e246948a1d103a463c8c284c908ae0a7c17381af047e08dc8c997af229500de08a80e702a20034020881d006e0f648044037801a03d401b83d9235500de006823d01ce0cbc07a81e50baa13241ec906f029200dc8d784571a5246b201bc037019e21dc36b81090e09054600681510083010401d4151903a0f647cb411581ce278c08a81bd1f6606247a74115801a08f407a882101ce0cbc06781e50baa40bc7ed80390292334c69490fd0992115c43b86d70212043207ec1bd03723f1207cd421069d031e95383d080df02a4b2d81e101ea5944001936315361974328803d025e01bc086815700f34e1c3d5406f8c6e011c0268069823e01561ae905c809b004c2e48540808f306c2e491dd17fd000e0f0965b0152194401e8003139204bc0238d290f56334c40e864e808f1dcc94893631b65010602188028007078407a80e703ca00f4001873d0ede34a40fa4003825e0784b2d80a90ca2594400180410b56079401e965b0152194400180470b0a555c32785fd02f5011e0f080f50bd20792020c0f50152596c0db961f03f1000e3a881e101ea039c067965b015219440f285d5007a59446698d290ee648fc2d580551b660104525949903d637ac2428047139608d407e884d10421a447ed8fb31e9e000c8074047808e00344f188210d2208f411a815108ae1534ada404185c644e411a403daca2596c05481e106e61944034804d2a3e00f49e687a7139219d434283b1052100f607380f5019e010408a8d2901ce03d401e80cf008219bcb2d806f00f2027e2fa80c680f30b041149649068a0f8c835406f81ce596c1a1834107a212fc18f4041a9e600f40f282f927da153469481950ea21754b2d97610b560d0c24686770ac60e04272853710761aa4314841d03fe5d5c41086910082132452e806f0296059a020cfc503723f6a01ec1e5032a596c1ab81cb013e08d408684dd0c521d9401e878327da0be407c8557061e100c1aa804107661a3c1c7839307d620dc41994f314be2a0c3db81a503fe58cca3c8078807b07940ca809f021a1d9411a81150efe155c244803d0da60f44038403d8eca1dfc2ab81e52b9a1374b2d84e1147e111401e861f07a2327208ac3b103e1013603481e101ea039cb2d80a90ca20dccb288115009a04d4340868b0f02138411a411583ca07d408a93cd032a17a44f38585021a027a0fac9c90f3a5fc42f48951008a08d208ac3b1100627da034d61f00d20794054837302f60e1cb2881e101ea596c32881f5022a07e6107883a822b04542d541f58bd207ce022876703c501a6034817a83e3200c01d4069aca202a4b2d865100d20a2a0dbc1eb24de10720cac0f313ce1be20abcb9b185a065401d405384c65884b158052817f0e34009405384c6010cb21962901da07840b18d8f01521aa464d838906a216543c19579011e07ec0fa8ab311fe08d2021c26302ae31ccb158053008602fc53a8a19036e168c0f885b714f907c6692958509c106de2c281a500c65d3c06981b71a4a26fa0dbc585036e0f84492864481a7178c02b40bf8c1e09aa021c0bf04c60a2c06981f9071e010c00f889b03cf276420b40d3817e0f82034c0a900d102fe0f2804304c631cc0ab8dbe80f30684a628c3280df003419997e117420f5c58c404380a602fc3b98079017e014c3b980532c56098c6ca8c73051607e41c5834300de17b428f804312f901be1318c7302ae01ba05fd62b04c636546398a7514320a2c127846d0cb202fc28f94a9087625f205fc0530516140433f876f292e18f2037c0290b59018e25480631995014e037828b017e034c19d920100a5034e05f806f04c631cc0ab800d2cf60bcc3c180d3066a079c2d483df2321079e91c8500817f01bc1318d9502ae28641458669067602fc32a81e7080a07cc0f841e783ce00ea0f9c3a30075044601d8f89032a4172078c443253618da037c2630516365450c806f04c607e41c58341017d01be078962b04c60a2c0fc838f071629d450c81110b2a1bb403783432cb6489c07a84e120d608d2037c26318e629d450c8d2509c20794b2d85e324de193c20d843f00dd04461318925051607e41c5838f068603c40f992450f06000408893fb139907ce2ca89d9139a2f3c00f841683e30ffc50241e7801a0f7c8c941e382f64f9c07c41dfaeaa12940bd8cd281e7077c01281e30a16489c07980e7090d078e94880250469077e00f851d0a36185a0eec025252208d40ee979103ba1c3434f85e10b1a163c0128611150a411a0eec0230b55073e013802d068d07361e886d32d6e0d440d58a3e835b07340d68d80839b075c1d281d71b06073404f86af0d2a0a1463681cf0dfa1d2c23e8d7b11ca0b2c8fa96fd1771073e6c181cd013e0afc3988d78839b360c1df8d7903ae0e944be82350a1606dc0e586c51cda23948fa83ed059a59120dbc08d0bdd06b66c1823512fa) (q (ReplayFast.packedGroup 6 0x10e2028c26300a102c6018800503ca17d421e80e10299026e353817b2c3e514c0bc83ad011e2094149824b101d025e002826a81131cf43bf823080f3079423a406582b215ca027c04f077e0edc5f6404f80560efc1db8ca0808f047c1e2402b8ea20014112802b0ea20c0c002835d03aa013c330933900f2011c8a0800500c901e600280790f66004a03cc04f060600143a8866103aa00143a8830326724502032c7b301362baa015c1d3000a07943a8830300560d7488d8dd11c7a4ce4102929123ba149a015c00506061d4403281e503b60d7488d85b52672547c015801280cb00c42df8303000a07941ae911b000a07943a88005166a4ce43d99140809f075400281e506ba446a023c39502ea0edc4b84031800a0392015c11f0f6640fa00cc3430511001601580050062168400c91dd029e02cc94882288033001401893630b4200ac98b87ab252247740c783b301620774637842b0a5e019400c8b650c6e2bd42fc87470639006611c8019129d00c603c8005009e477402384d71462272401593630bd24a44288851719361954078906b011200c420e89e9017d022602380050056135c4e4804f269a4d8c054968b252203c432a8a3100ca54bc53b4079809e4d3400280471392179c0b184bb0f4e03b4b318c9b23b2119cbc18596809f0014948800523ba00ac0028047139201e49b180f10caa03a40b181dd05be59440f080e7262e1eac3d389c1031e4e1c33a868508560a3c048824302ea013a03cc047000a596c2f480f523ba4a442914047812e01e400291dd00560224ae69363149e513c32a804680f3497403c80048113001404480970d4a497493793872d2e1a0c3d640898112025e2f780970bd902c659780190161025e00289c5000a477426b81250056001404b9317252206040c78c7b03ba0ac4584844916b9025e00295f925224d3a044c089097617ca044ca330c0e5734352802b000a1dfc9b187ab01e2195410c87fe808f03c43ff402b80564a44002402b98de00ac0028047011247740a78d0b0b9e35f2044c0470056306c31b819b085631f2023c005262e0224002842b18de05ec0158013008e4d8c0fa865510c600dcb3781631756077cbce4089800a10ac637817b0056004c0238021069a4d8c98b91dd012e047c817808906ba03ea04bc1ff2dd62de2044d05d1c7a00f40f8821a808f00140598353040500ae637842b005600140fa817b0112011c0b6811f012e18dcb39835d007a409204bc11f000a2724b39408988560224059820c811310ac002817b03ea00ac9b1816d205e047c04483ff220100ae04d802b009a0012015c02b0196025c059c1990009025e00285c9040d02260e88209219900ae3a8800502f64d8c32a8cdb02da4402002c02b0b9631bc015842b000a029461a83a103a206da040c00105e216ea015c0e30efe31bc353842b02f600ac39e95cd2fe2022404b914f136a02041e885731849020601586a72fe2038c637873d2b9a022404b80290b1a26d48a7842b0efe09842e1808109f202cc6188915051d02ce39e877f243a0934a8989590fa9020601586a72fe2038c637873d2b9a022404b80290b1a453c2e18261136a10ac3bf946d09f230c448a828f06760b0c04089470182100204bc0130bc6596c12984212ca20784001800d01ce2d0c5818b4703ba0b4420a84dd031e26dc31084be81130654015c6a70856038c015925d0b4208bc3038979042a117414083d12cc61be42348a8b2aca02a4064402b885605ec63780e30efe02241a6818d043e0454059826101f2245404b802b00522bb432a96b50212030c36680c7293900ae63785e32b26596c01b8555005605544a388c1087e159c11a409785020b6c0908153007607840818155012d03e67c885e3007a596c05480370d22197c0398155021a29c42a981ad03d2091407c418d8112038c17f80b398de0d34009842b02f6087c1e880b3023e5f041df818c81670f440bd902f146e04ea044c42b18de08bc10f86d701660222071c02101c610ac117c4d70406045406b821f0166332c663826f17e1087e5a6824903410456009811518360cac31b40e38a16038c2f388e90a3602a44958a6d046902264e18cc319962fc44e38c470112331a071c5ed045e161c331851b0a161a7c3bf842b0906038c28986c70432087a071c17b07a24a8c071422f8a1608d204ec5ef0bd208bc33d81630139094e0b0876e84a313d457d42499692004c29f8aee831b060c0c685e3007a00dc120c15501f108fe2e58b46847717442e581ac84730064585423783ca03948a14231868613e47bb80fe845b0cb468785cb1a6d08a60ee8b1d0b822cf210dc6d7003e0c6c5cd4209acb602a432e4207a50e081c8ee8175076e33cc6378493163e0e542774207a3ba316a0d9c1c503664282102c5d503ca16f2101c4d70419080693d85d31b560f0468541ff97c217245f141fb8d2a0d220fcc0dd149a43220d3d119034e43820fad40d069a28c42f641f184a20b920f5c55b0a3107765818019168d06de64a8d63186a0edc0b582ac832b290439e81dd01e61dba0b3c2d12ca200320abc2f3099e0e3a03fc35106ca0d9c03f41518776063a0a1c3b10285034616080d1031d04be1d083a5185104467218862813f0be40bd403d82c200f2037c0f30ee501560aa81b91ec901064b38ecf0566) (ReplayFast.packedGroup 6 0x228444496ff2cf20844166806a822b09641e186bd0f49044e07a93171b2103d63d1823a8197172406540ed808a140206dc5ff051102fe092932d0721024e36386a304c20bfc049801480ef03a45ba872925d623948fa869d05322bec24682f900ee05a49f6818f017e023c4f740bf8776072c05f82cd04c6309c1f640bf801a0b445b886a314ce0c9a03bc0e916ea1ca497588d910fa11dcb268b3480db17245a64069918a2daa033c11500c7026c01d402d969a0066016801900c6019cbcd406383a200b403b401983a200b403b81d1005a02fc076801880b306f486440199b7615ac0e8802d017e0e9401d8059270e43342ee83a918420d7400c911a80b33abc05f912d076e0eec6418bcb07520b2c2898c211b6236dc3a381ee805b454c6cf806900b216149dc8017806e00b4b2d8073002d016605f83a500264f0c47291f522a6367c01d80690396018c04d8059006e00f46db81550bd601b45e5406380024ee40f185e300c60b7c6694069817e004c1d28a5714b636ec9f9803b11be2364432886b0a4a01a46c1856f0e925a8c3ae8f350f0e204408b811d06ae0d8422a8c2114ca0ea4143827b1b52320c0bd813b1ee60034564895f01b60b5a034c0bf00260e946dd91531b3e00ec03480f5075205ec09d90fe81eb308409a979880d3004c2f181cf292a03d4610803d00d103d605f83a527e623948fa803b0752320c0bd813b076e40bc74790fd2c1214642a1875721ee5b9488040ed80ae450a03bc0f92285018e16480e701da03d403b91ff0bc6153c51882a5046a44e408989bf00c504ae26e89510c866022044ccd32b020222094d09103863f6a092c26926e10016002822c824300140a1411f800a04ba08dc00512dd045600284b6821f00141534087800a021a086c005034904260028bc8820f00145a54105800a2be2081c005166504060028b2081f7001458640f9800a169a075c0051b7103a60028b7681c700146f840e1800a2f7a06bc0051bd1032e0028d2e818f001469b40c3800a339a060c0051bdd02fe0028dbc816700146da40b1800a3112056c005183d027e0028b60813700141d84097800a16b2047c0050b5501ee1a1957f153900fe1b4807b0416023c54e83a9007e025c28c81e5013e4a4404d409f800245b4a59409b800a0f44268861d021e169c1bc4097800a4b6201fd3b900f60da40478a9d04f6082c35182f10002164c22f81a9007e1a04032403f869e0d4401f88fd057a06a2047c07b06520dc203dd3b906d20bc418a815f02022f3403d81291c86088203dc36905e20c540af81c90d021a8c0d48592808b4a1c02291dd26c6023c2f480f500f5023e022931723ba50143d386850cea4d8c9488781011e596cb37906b02e20a42047c005039e52549c3965b0b560ec483595b90a320d0c1368630808b178c8ee9317280a023c02283830111023e0b187a703c259440768a18811343fc0de9016808b178c2f391dd262e50149488089011e01145e285c91745023e1ed8c58808b00149488045011218dc9b18393011e36ac6da8a470036368a047c00504b24a448ee808907260ecc2e48cf10c0a34ba044c0450bc6477498b80890726072c1d9808f012e05945e38187031d025ebfb88330f6e091c278847c811f0014655408987961e9c16f8a0b0b06179c0b191dd262e50149b1808902ce00145eb8ba7172a21ec211811a8113477498b9405065e4d8c1c981cb07661ca423e88e523ea5fdc0b2808913ae26fc4a08b8f042e2e4a044c0050bd2156c15281d880c33fac044817b00c205fc056819103263ebc0828f4c80c3390c03040899fd604c47eb8e43137101b617c83c9069d0186578842c80bf2bc4088404fabca2a8a018c4dd0aba2732016c0370b0e2f4a015c08f0706010a013c0eb04310016002802712fa00ac3d594f3011205ec4e4802d122a2ce2016c02b0e7a31bc01694f302f61dfc08389c91f2100ae013800500560d8c2dc85b51afd00ae637802b006200140f28027044a15b40c24027800a009c20b402d800a105a013c027013e009c38b93cb18de009c38b805f000a07947c88005004e31bc38b805f005a01b43538799075a1dfc1408279009e018418c816e80c313dc070404fa3ba001403681e5252204ac4d0402d875a0014016828104d600b448a800503ca013c16385f5030500b600281e5012e013cb43802d0be9017e3bf8508809f0f44016c8c105f60bf426c4027804e013c948800518de079403691dd262e00b4074805f0b7a5224095947b00c1017e0029397267255bc17283e0805b00140168c6f009e009c3d591dd026a4a440f2806d075a4e1c04d8bb500be03844d0409b833e3e4409585bc809f00140f2802700da315402293e523ba1cf43bf87ab26c616f4118846d20d500b601391dd000a290a013c04f0a7200b4013405196ea00be2e58b48805b1dfc059402798de00140278539004e00b4017877f039e04e42948135272e4ce4ab0952f2b7a0d440bd926b031622ba027cc6f0d4e001404d80510162169405f97f1000a169401881e5009e44a205fc0b101360144637812d07a200142d281e50d4e1e7c04b83e32c6e0a1c4e78a7c8163026c02880050efe02c405f83d08163026c0288031000a0794058826105d902c606b805101621dfc25a8096816300143bf80b1017f138c13540b38e7a)))) (q (q (ReplayFast.packedGroup 6 0x98c8f68393003e07dc03d928700321e2c47187f305960be41c881690126139c08a80950262018204acc3b055235a2040cb7d01c202045db407b85f2098c1c8926f003e01ecb45809d012a046405a409d80f602a400f968b05f2098c1c8961f250e0d3c4d88cfd01a20c9c1e082c7045501ee23a82f904c602ac1c8402b80b6023c04e401f8752007c01580439a8a59440ad866880570ea4029801f803e0ea4131967b246e107c4e683431c8619a200fc263075248dcb3d802b0086165400f941d00f62732098c6ad0c6607ea00bc97f002d04be0aa8036825b058c01b40ed93da4152045c29701160ac2009c6d70025022e36b808a800f03b4003412784aa001a090c6d7055d047636b966e813b0274003406f80de001a04cc099000d046e8cc8006802b005400340238046001a012c025000d045e2898006822b13b400341058376001a004c009000d040654d800681ef1b5cb5a40f39186001a078c623000d0366253800681975e9400340c1896a001a059d291000d026e36b865c81071b14003407f8d46001a03ec2dd000d016e2858006802f1be40034013800e01f400b85cb0212172c00987330b961a542e98b9d078200fc5e14017a50e01f400b800700b62f2c2e48ba90baa03845ee87290d2a25b44b48bb72d9a238446f888910d601fc24693a917b21ab442e86e90c6659e4b7785770af208cc0cb86de80ff4a1c0708bcb176e2e5c11187f680b72f442da8bca802f4a1c5e5928700fa16d45e8928701c2024402d83a9002e063a03ed28701ea2f2c2e585c5177901de17c976080b3587c107404d85e201fa01fc02d1521007e1d48076800f001c00f804d1add007e2e58013000f02cc00385d5005a00fc03e801e807f01f400385b503aa17540f2803f00b22d1a01fc007007e0eac9c388b880fb001c2ea80f8807f001c2ea80d8800f001c03e85d1007d001e03e8007007e172c6be407d800e020c03e8d7c8107477431c407d800e17148ee807c810300b40b682a90fd61fd443e88e512c500fe6988007800e00fc6db8007007e02cc01693c311b25c4c64f88e30fe600ec5b882a90752310201fc0b30b960efc01687330f16236432b8200800f00fc0599287000d00fe05981b5007e18dc0228501005a020c3d583b30f020f340e881c911ca41148a191f500720474010960907da44fc1b092871a32026c040913a802f161400b40b38166032c05991dd0b960302046c08d021903be2c2802880071614001850081db230c36083f481cb107c02140d9843a05ca022c0450f55034e3d583cb005d02e6340868d0589000e01e8241000502ae04a81790216028e0d98634813f039c4bb4093889614e408581cf095e049a048c02d007501de13187830a32055c105863080c30514672402d874a01dc04883a300c206841c9967b26de0ecc0eb8327005a0f042e58b8316c61a1cbf0402d874a02440168b430d321cc493f80f681235be40304077874a0e8c03081a105e200043c1839306d20cd43b74061874a00ba02cc0dd00b20182036c1e501f2105c06e8061037a07e2017c007005e018e05c810080a356e449b402fa3ba00ba01ac0a30ba203a2017c0070037041c2e580e8800f001c017806d0069001e00d8007082e014401a93b90a5a17245a34051813602441cc803a806b00d4017c7a3005e02440a685cb014e004c47587b705ed00d6017801b082e02441cc803523ba0244090896527720da4178862901a63cec0e4854916c500d658e8b230a5a4ee4031402f800e006e00d802f0b962c542e9802f805e06c400dc01b082e014498b802d006a01dc5874035806a138a028c0510036105c048839907720bd411f86a305ba299a028c051005f4c5c00dc02f031e02449b1929101e2006c12388b52b9d006e1cc8b650c6e24b400d8b5c805f02440c783b504b20e640178091166a1814016402f8122063c1cc811511b24fcc017406981f208da01fc7ab0b0a03b200fc1e501ca4482003c007012204840f68001007e4ee4178836901b20cd2003c0250146008c048877d003e001c07d809f0126068404d811b05d21ce407791dd01d21d3403485e32e9e477c08140698bee008c07d80f30ee618a4b328102800f0094051800700d22c642e08b428127000408b810480d302441cc800700465ec400f8025014639b447088a1012606840008117020a1dbc3b68afd1a4a18a432380ab252201a208bc0f30ed20dbc2c68d250a761be2049c091073239b44708a8300465ec40f68c870126063a082c02323e61dbc3b685e31a4a194c14a89be800f1b1428591dd003e19ac17f964502c205541e88007069d02ae048895305fe063a00fc0ab0a16007c2c7866a81570094051802301562bf42e08b028157009405180ab01df04042e6929101d102e62e481068157024434e80ab0172063c4a99291164502e6048839903da2c6473688e11506024e0499639145d02ae34e81ed01220e6401d878d01362364055818f0d8e0bfc0498a2f01de093c283819c8123041404884170172045c02b812d09ea2bec3c0817b09f20de2096c105082e02e408b80570ab1045e0968ae90152596c26280b901224c5c94882e1031e0ac457a40b981722ba42e48aee8173045c57b91dd025e028c0828afb15ea02e41e9412fa3ba174457d4117822e04b68ee8250822f2ba494884c480d7) (q (ReplayFast.packedGroup 6 0x1e007802900660004054965b001206e40de801f00da001c01b96511a4200742f4801903d63f12003c00f001206e40de8001000e594401bc1551f89001e0368021003e00dc003808e806f0004b2d80a9005201b40108100803b4d8c080400f80520004054965b00da003c3d59363008204040108016801f002403680370002039c0f081630232159c00f847900aa021455880a9037e06e42ea801d215a40840108041031242c40798327001e0adc21b8105215d00de00c800880530024014806c806700240368027005302cc0128018804f0014033401983ae03d40b68018802f0004558801f08f2007400b8cd301a50076036800101ce07840b185e91562046400f8479008a159c2698cd3064d005e06e81d680130004b2d80a900120554328965112560464721806d0baa3f6c19790f9205e003400b8f73038e132401c90f306860d2c87190d7035e052414e801d07e202f417390d321ee1f5c22b805d21fa178c66940098252000403680090bc6008401380a9003e11e40738ab11ab601040f0813d21fa00348488f7321c643e48178553009204cc11e80de8013002401380010152596c1fc80e7142203740eb8327009a0f040d54009803e019c00480050002166401481c3212100a63a8800100da3ed47d183f9027e175401085e31fa63f5422b85532585002603382f927da4f3401380010152007c0738d5b280a0314004801306a206ac1e0810d07ae075a013c02700ee019a013c00100e2356c91a4017a1f2005c006401f803e009c3c0871d0f060004036965b015200a403989db02aa058411a81cd00423cea014c78300ce1c6cb2881e101ce00cc70d81c31ca9007e00f87830f02000409d816d02d61e0c07a85d313b6314469081e101ce1e5a013c001004e06fc0de81b91cbe0464712402780023a040e281c71caa046470d401f8f0600ba000ca4500da140400f81a3003e2ce40008067250e009a000c1590001009e00f8b39004e05640338001800207ac2b9402780da023401b806c803f109c23c806d004e007c01489cf005d007e00f802700ce07ac144402780da007c01380378b0a0012013c02700da00842f64027803e01b44da8004803f007c01b806700da17bc943808c803f00dc033847900da00842ef92fd139e068400f9261004e19d401f838f008e0d0c13b828301da15c41f281a6808f01b40108378807f0be4033403780da00dc2f68037000201941bc4037851201b4014800100c900ce152800101fe0d2c05c401f8d0a1a3c0928269028e136a00ac1d3008d002e1c183a900fe098c3c1847900160264af2807500b2046a005c0150676032a002d287001609ac005803f07664a1c00f803307060c9c01b80050b96174c68692e917f100de043803a8067002c9438327001600fc1e4928705f2007c3c1806b00665a2cb2d812d006e056c0aa82350cde0d44835856700c2023c1138050806700fc943800b0f06007c1e4806b16720d2c90082f904c60e3c11a87770222023c3378287094200a425695b903fa51742ad803280d711e4a0280cd1f21018601b815507f1017e1d9815d24022232018c03b00d616fc043402b823a014a005c06104c61e0c00580d9018200aa005c03f0792002c0c78031023a0ac2018c061007e098c3c1850100be008403c804f2c3e49bc4e68031021604aa03cc0610a02007c02f8021250e00fc1d9800b0792063c0d0807904c61e0c1448159011e1aa4559929709ba11e4bab961b03021cec14685cb0e86041a02fc03f13de013c5a0400b80c200fc1e4801f00f6141401080890a02036c02f800a811305dc08e80890706014a03dc03f0792007c03d8037023a0554029938701ee02064c081b918d101ee030803f250e007c3c185010bde5034046803108f2013c7c84061a50e01844be407996ea5dbc074406183ca00fc17c82630f0601841c78289069604e420b81110eee025c1438479015e377c0fe829a80c3079401f801f009e27349008af100c101ae08f841680c300fc0f2838303cd013e1c1878308f2039201fc2f9003e098c1c8803f052e01840f28079009e4cfa030c061007e0a5c17c8263072201ac03d83c1024610340bc407b80d601ec17c826307220204aab810f0bd90206051806b80f6007cb45803702aa5402030c01f04c60be41c8803f00c201ec03580812d1633f4a804081878e2d5a035c2f9052e02fc035847480c30be401f807b003e018403581d1077644b2035d68b006e04dc1a74061807e4a1c03580c707760182035c03f00f64a1c00f83bb00c234d46818c0306ba1adc4ce883480c30be414b80bf0176402201fc061007e01ac2e5810880d701ec03085cb007e098c8f68393003e0efc5e3825716f100fe13191ed0726007c165806b03ee020404a8695077e00fc2e982f51a4d020603585cb003e07dc165826323da0e4c10982bf05f2098c1c886d30f06045404980f480d701ec00f85cb012a02b413780ea80c301ec943801f00320204030806b000902563c1811680d74a1c071801f01621cbc1ae82cb01ae1e0c27186d30186045cb77869700d6234a030c07b250e006413191ed0726007c0fb878b0b92238c3f9806118060aa467a406180f64a1c00c826323da0e4c00f81f70f16171446f886b05961e0c0308c17022636341ae87472dde1d6c08a8629024d0186369878309c6) (ReplayFast.packedGroup 4 0x8401397610066063c0a882d12fee022c00681cb2aae57944054033802e00bc943801f00662cd439996cd2ec2233c10888e111420b2c5b5874f24ce2d8a019c017005e4a1c00f8b3e8043005c01792870b5d005e0178029002e00841d4803280434a1c0524017804200dc00b803a806f00b401040338f061642010c0d300d200a407480a711d621fc2c2808b031e00bc0108062805300140174021820e1e0c27180fb02065c24b3a401f802e024200ec07d00de03c430d4019800a002200bc02f016e0ea40d0400183ca05ec000401382220352007d287001305ec003c001001206e40df8013023242b400481b9000202a4003806d001e0084009801f08f2046455880e703c2015449f85e32cb60104069808100320c9c04f83c10135004e00481b9037a3f14000806d001e178c01080070152596c00481bd1c860554b2881e10ca2033c00b93b900ce04bc9f6800d065e050480a8fb31e9e023c00984570296123416789ea802f00040aa81e1019e596c05486512ca2390c036800f0bc6008400481bf037a009c1979009028240547d9800d1e9e0c0c1a184570072052c0508ffd0fc208f494c400f800202a4b2d8009003e01b400b800f01fa24ac2f4858503d6009a007c017000e0024000806d0152596c0dc81bd0032012c2f4892b1f89))) (q (ReplayFast.packedGroup 3 0x48432580c880130044001800700120e0c67e83a9007a5402008c0030012001c1c185012aae07cca80400386d6019c00880070706000a008c36b0972079407c801322862984008801520fd002e0058474801f00c4006c00d001e006a006c017038200340148025082d005e20b8017001a02cc0eb4017801a02cc01780170f0614645a685390b922c8c041805b0896001a00bc00d016600bc00281a10e6a00b40068417004a008c59f8b0f0d3a1e2446f8865166a2d8c20a862f26fe18a42b5806e801b005c0179287006a00bc048800d0706001a006c02f05f200bc9b78017005e4a1c00f8b350e665b3447291f5005a) (q (ReplayFast.packedGroup 2 0x351429d812f00390026003800502f60004b148009009e002c007805701de0432007c05f15e22232005c007000205f42c84005800a0004004800e800b001c0be80010009002600380012c5605ea002c591003100060008018800700140bd40018006002400082f9000e0e0c46781e50016001c0f284750146) (ReplayFast.packedGroup 0 0x6800700060014003800102f6165400480a92cb6014c01594970086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37738 : (runProg 6 (evenMask 217) (s37738,get4 s37738 0) p37738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h114 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37738 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R (R Z7000 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z873,(R (R Z4557 u106 106) u109 109),Z873,Z873⟩,⟨(R u65 Z1698 65),Z5370,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2573,Z5982,Z2573,Z2573⟩⟩,⟨⟨Z175,Z3737,(R (R Z7172 u64 64) u128 128),Z175⟩,⟨(R u86 Z1116 86),(R Z4686 u114 114),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u117 Z1900 117),(R Z5564 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2743 117),Z6260,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z404 1),(R Z3987 u78 78),(R (R Z7397 u64 64) u128 128),(R u1 Z404 1)⟩,⟨(R u121 Z1280 121),(R Z4840 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2056,Z5723,Z2056,Z2056⟩,⟨(R u57 Z2917 57),(R (R Z6566 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4286,(R Z7693 u46 46),(R (R Z651 u79 79) u109 109)⟩,⟨Z1475,Z5224,Z1475,Z1475⟩,⟨Z2268,(R Z5794 u109 109),Z2268,Z2268⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6792 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3570,(R (R Z7052 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z950,(R Z4592 u109 109),Z950,Z950⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5396 u109 109),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2658,Z6050,Z2658,Z2658⟩⟩,⟨⟨Z228,Z3789,(R (R Z7201 u64 64) u128 128),Z228⟩,⟨Z1146,Z4719,Z1146,Z1146⟩,⟨Z1959,Z5585,Z1959,Z1959⟩,⟨(R u117 Z2782 117),Z6322,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z461,(R (R Z4027 u78 78) u114 114),(R Z7449 u46 46),Z461⟩,⟨Z1326,(R Z4857 u78 78),Z1326,Z1326⟩,⟨Z2078,(R Z5740 u114 114),Z2078,Z2078⟩,⟨(R u121 Z2943 121),(R (R Z6652 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4382 u106 106),(R (R Z7762 u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R u32 Z1512 32),(R Z5262 u114 114),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2388,(R (R Z5823 u109 109) u114 114),Z2388,Z2388⟩,⟨Z3209,(R (R Z6883 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3635,(R Z7078 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z4628 u109 109) u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,Z5414,Z1815,Z1815⟩,⟨Z2681,Z6126,Z2681,Z2681⟩⟩,⟨⟨Z317,Z3835,Z7298,Z317⟩,⟨Z1176,(R Z4777 u78 78),Z1176,Z1176⟩,⟨(R u47 Z1979 47),(R Z5680 u109 109),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u117 Z2833 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4205,(R (R Z7482 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u91 Z1372 91),(R (R Z4876 u78 78) u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2145,(R Z5758 u106 106),Z2145,Z2145⟩,⟨(R u121 Z2979 121),(R (R Z6712 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4474 u106 106),Z7821,(R u15 Z722 15)⟩,⟨(R u15 Z1567 15),(R (R Z5286 u109 109) u114 114),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u47 Z2412 47),(R Z5839 u114 114),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3352,Z6909,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3691,Z7131,(R u68 Z159 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4651 u114 114),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1853 68),(R (R Z5543 u106 106) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),Z6206,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3877,(R Z7349 u46 46),(R u4 Z352 4)⟩,⟨(R u86 Z1221 86),(R Z4795 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2027 u111 111),Z5702,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2881 u64 64),Z6474,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4238,(R (R Z7622 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R u32 Z1412 32),(R (R Z4892 u78 78) u114 114),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2236 u111 111) u123 123),(R (R Z5777 u106 106) u114 114),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R Z3078 u64 64),(R (R Z6747 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4524 u109 109),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1618 32),Z5329,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2491,Z5864,Z2491,Z2491⟩,⟨Z3417,Z6935,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R (R Z7008 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z890 u22 22),(R (R Z4568 u106 106) u114 114),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1712,(R Z5375 u106 106),Z1712,Z1712⟩,⟨Z2581,Z6006,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z188 1),Z3756,Z7180,(R u1 Z188 1)⟩,⟨(R u86 Z1120 86),(R Z4691 u114 114),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u117 Z1913 117),Z5568,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2748 117),(R Z6278 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3996 u78 78),(R (R Z7410 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1296,(R Z4845 u78 78),Z1296,Z1296⟩,⟨Z2062,(R Z5727 u109 109),Z2062,Z2062⟩,⟨(R u57 Z2922 57),(R (R Z6598 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z657,Z4298,(R (R Z7711 u64 64) u128 128),Z657⟩,⟨Z1485,Z5231,Z1485,Z1485⟩,⟨Z2276,(R Z5802 u114 114),Z2276,Z2276⟩,⟨(R Z3180 u64 64),(R (R Z6838 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,Z7062,(R u65 Z29 65)⟩,⟨(R u91 Z961 91),Z4609,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1787,Z5401,Z1787,Z1787⟩,⟨Z2666,Z6077,Z2666,Z2666⟩⟩,⟨⟨Z250,Z3805,(R (R Z7256 u64 64) u128 128),Z250⟩,⟨Z1154,Z4728,Z1154,Z1154⟩,⟨Z1965,(R Z5655 u109 109),Z1965,Z1965⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6336 u46 46),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4033 u78 78),(R Z7457 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨Z1331,(R (R Z4861 u78 78) u106 106),Z1331,Z1331⟩,⟨Z2082,Z5745,Z2082,Z2082⟩,⟨(R u57 Z2947 57),Z6666,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4397 u114 114),(R (R Z7781 u64 64) u128 128),(R u15 Z710 15)⟩,⟨(R u86 Z1531 86),Z5267,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z5827 u109 109) u114 114),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R Z3259 u123 123) u128 128),Z6889,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3644,Z7086,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4636 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),Z5525,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2698,Z6150,Z2698,Z2698⟩⟩,⟨⟨Z330,Z3854,(R Z7303 u46 46),Z330⟩,⟨Z1180,(R Z4781 u78 78),Z1180,Z1180⟩,⟨(R u47 Z1986 47),(R Z5685 u109 109),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2843 117),Z6410,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4211,(R (R Z7511 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u91 Z1381 91),(R (R Z4880 u78 78) u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2160,(R (R Z5763 u106 106) u109 109),Z2160,Z2160⟩,⟨(R u57 Z3002 57),Z6723,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4489 u114 114),(R (R Z7836 u64 64) u128 128),(R u15 Z726 15)⟩,⟨(R u91 Z1590 91),(R Z5290 u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u47 (R u15 Z2416 15) 47),Z5848,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3359,Z6920,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3708,Z7137,(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),Z4668,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),(R Z5549 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),Z6226,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3881,Z7360,(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R Z4815 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2032,(R Z5708 u106 106),Z2032,Z2032⟩,⟨Z2895,(R (R Z6492 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z599,Z4249,(R (R Z7651 u64 64) u128 128),Z599⟩,⟨(R u91 Z1424 91),(R Z4896 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z5782 u106 106),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3098,Z6769,Z3098,Z3098⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4530 u114 114),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5336,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R (R Z2501 u111 111) u128 128),Z5868,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3430,Z6940,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3543,(R (R Z7021 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z917,(R Z4578 u106 106),Z917,Z917⟩,⟨Z1724,(R Z5381 u106 106),Z1724,Z1724⟩,⟨Z2622,(R (R Z6026 u64 64) u128 128),Z2622,Z2622⟩⟩,⟨⟨(R u65 Z207 65),Z3776,(R (R Z7187 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u86 Z1126 86),Z4702,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1931,(R Z5574 u114 114),Z1931,Z1931⟩,⟨(R u117 Z2752 117),Z6294,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4011 u78 78) u106 106),(R Z7430 u46 46),(R u65 Z430 65)⟩,⟨Z1305,(R (R Z4849 u78 78) u106 106),Z1305,Z1305⟩,⟨Z2067,(R Z5731 u109 109),Z2067,Z2067⟩,⟨(R u121 Z2931 121),Z6610,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z664,Z4309,(R (R (R Z7729 u46 46) u64 64) u128 128),Z664⟩,⟨Z1499,(R Z5248 u106 106),Z1499,Z1499⟩,⟨(R Z2289 u106 106),Z5815,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6848,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,Z7068,(R u65 Z33 65)⟩,⟨(R u4 Z976 4),Z4616,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1796,(R Z5405 u114 114),Z1796,Z1796⟩,⟨Z2670,Z6094,Z2670,Z2670⟩⟩,⟨⟨(R u86 Z270 86),Z3823,(R (R Z7282 u64 64) u128 128),(R u86 Z270 86)⟩,⟨Z1162,Z4732,Z1162,Z1162⟩,⟨Z1971,(R (R Z5664 u106 106) u109 109),Z1971,Z1971⟩,⟨(R u53 Z2809 53),Z6350,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z493,(R Z4038 u78 78),(R Z7464 u46 46),Z493⟩,⟨Z1335,(R (R Z4865 u78 78) u106 106),Z1335,Z1335⟩,⟨(R u57 Z2095 57),Z5749,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2951 57),Z6682,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z4404,(R (R Z7796 u64 64) u128 128),(R u47 (R u15 Z714 15) 47)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5272 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u47 Z2403 47),(R Z5831 u109 109),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3319,Z6899,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3663,(R (R Z7094 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4641 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),(R Z5534 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2709,(R (R Z6168 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u4 Z335 4),Z3861,(R Z7316 u46 46),(R u4 Z335 4)⟩,⟨(R u32 Z1191 32),(R Z4787 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2007,Z5692,Z2007,Z2007⟩,⟨(R u117 Z2847 117),Z6442,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4215 u106 106),(R (R Z7545 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z4884 u78 78),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u47 Z2195 47),(R (R Z5767 u106 106) u109 109),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨Z3052,Z6732,Z3052,Z3052⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4501,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5297,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z5854 u114 114),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3376,Z6924,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3715,Z7150,(R u68 Z167 68)⟩,⟨(R u86 Z1103 86),(R Z4674 u114 114),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1871,(R Z5553 u114 114),Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z6236,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3885,(R Z7366 u46 46),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4819 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2040,(R Z5713 u106 106),Z2040,Z2040⟩,⟨(R Z2906 u128 128),(R Z6518 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z612 15),Z4258,(R Z7663 u46 46),(R u15 Z612 15)⟩,⟨Z1436,(R Z4900 u78 78),Z1436,Z1436⟩,⟨Z2248,(R Z5786 u106 106),Z2248,Z2248⟩,⟨(R Z3102 u123 123),Z6777,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R u1 Z817 1),Z4545,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5355 u109 109),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R (R Z2505 u111 111) u128 128),Z5872,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3455,(R (R Z6958 u64 64) u128 128),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R (R Z7036 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z940,(R Z4586 u106 106),Z940,Z940⟩,⟨Z1735,(R Z5390 u109 109),Z1735,Z1735⟩,⟨Z2637,Z6038,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z214 65),Z3783,Z7196,(R u65 Z214 65)⟩,⟨Z1131,Z4707,Z1131,Z1131⟩,⟨(R Z1949 u46 46),Z5580,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2758 53),Z6310,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z446,(R Z4022 u78 78),(R Z7440 u46 46),Z446⟩,⟨Z1315,(R (R Z4853 u78 78) u114 114),Z1315,Z1315⟩,⟨Z2072,Z5736,Z2072,Z2072⟩,⟨(R u121 Z2939 121),Z6630,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z675 u46 46),Z4373,(R Z7744 u46 46),(R Z675 u46 46)⟩,⟨(R u32 Z1504 32),(R Z5258 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2293,(R Z5819 u109 109),Z2293,Z2293⟩,⟨(R Z3205 u128 128),(R (R Z6862 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3618,Z7073,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R Z4622 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,Z5409,Z1805,Z1805⟩,⟨Z2675,Z6110,Z2675,Z2675⟩⟩,⟨⟨(R u15 Z290 15),Z3829,Z7294,(R u15 Z290 15)⟩,⟨Z1169,(R Z4773 u78 78),Z1169,Z1169⟩,⟨Z1975,(R Z5672 u109 109),Z1975,Z1975⟩,⟨(R u53 Z2819 53),Z6366,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4047 u78 78),Z7472,(R u91 Z535 91)⟩,⟨Z1339,(R Z4869 u78 78),Z1339,Z1339⟩,⟨(R u121 Z2125 121),(R (R Z5753 u106 106) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4414,(R (R Z7807 u64 64) u128 128),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u32 Z1557 32),(R Z5277 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u47 (R u15 Z2408 15) 47),(R Z5835 u109 109),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3337,Z6905,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3677,Z7118,(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),(R Z4646 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1837 4),Z5538,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2715 u114 114),Z6178,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u4 Z345 4),Z3873,(R Z7339 u46 46),(R u4 Z345 4)⟩,⟨(R u86 Z1209 86),(R (R Z4791 u78 78) u109 109),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2022,(R Z5697 u114 114),Z2022,Z2022⟩,⟨Z2865,Z6454,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z581 68),(R Z4222 u109 109),(R (R Z7587 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u32 Z1405 32),(R Z4888 u78 78),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2217,(R Z5773 u106 106),Z2217,Z2217⟩,⟨(R Z3073 u64 64),Z6740,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u32 Z772 32),Z4512,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1611 32),Z5306,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u47 Z2461 47),(R Z5859 u114 114),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3385,Z6930,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3729,(R (R Z7162 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u86 Z1110 86),(R Z4679 u114 114),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u53 Z1881 53),(R (R Z5560 u109 109) u114 114),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2739 117),Z6250,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z384,(R Z3982 u78 78),(R (R Z7387 u64 64) u128 128),Z384⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4824 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2050,Z5718,Z2050,Z2050⟩,⟨(R Z2910 u128 128),Z6546,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4274 u106 106),(R (R Z7681 u64 64) u128 128),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1469,(R Z5200 u109 109),Z1469,Z1469⟩,⟨Z2258,(R (R Z5790 u109 109) u114 114),Z2258,Z2258⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6784,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4551,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1677 1),(R Z5365 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5966,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3488,Z6976,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,Z7001,(R u1 Z8 1)⟩,⟨Z879,(R (R Z4558 u106 106) u109 109),Z879,Z879⟩,⟨(R u65 Z1700 65),Z5372,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z5986,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z176 1),Z3738,Z7173,(R u1 Z176 1)⟩,⟨(R u86 Z1117 86),(R Z4688 u114 114),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u117 Z1903 117),(R Z5565 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),Z6266,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3988 u78 78),Z7401,(R u65 Z415 65)⟩,⟨Z1288,(R (R Z4841 u78 78) u109 109),Z1288,Z1288⟩,⟨Z2057,Z5724,Z2057,Z2057⟩,⟨(R u57 Z2918 57),(R (R Z6568 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z653,(R Z4290 u114 114),(R (R Z7696 u64 64) u128 128),Z653⟩,⟨Z1476,(R Z5225 u106 106),Z1476,Z1476⟩,⟨Z2273,(R Z5795 u109 109),Z2273,Z2273⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6797,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,Z7053,(R u65 Z26 65)⟩,⟨(R u91 Z952 91),Z4596,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1765,(R Z5397 u114 114),Z1765,Z1765⟩,⟨(R Z2660 u123 123),Z6054,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z237,Z3794,Z7220,Z237⟩,⟨Z1150,Z4720,Z1150,Z1150⟩,⟨Z1961,Z5586,Z1961,Z1961⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6326,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z462,(R (R Z4028 u78 78) u114 114),Z7451,Z462⟩,⟨Z1327,(R Z4858 u78 78),Z1327,Z1327⟩,⟨Z2079,(R Z5741 u114 114),Z2079,Z2079⟩,⟨(R u121 Z2944 121),Z6654,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4389 u109 109),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u15 Z707 15)⟩,⟨(R u32 Z1513 32),Z5264,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z5824 u109 109) u114 114),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3211,Z6885,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3639,Z7080,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R Z4630 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,Z5416,Z1816,Z1816⟩,⟨Z2690,Z6130,Z2690,Z2690⟩⟩,⟨⟨Z323,Z3837,Z7299,Z323⟩,⟨Z1177,(R (R Z4778 u78 78) u114 114),Z1177,Z1177⟩,⟨(R u47 Z1982 47),(R (R Z5681 u109 109) u114 114),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2834 117),(R (R Z6400 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4206,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u91 Z1373 91),(R (R (R Z4877 u78 78) u109 109) u114 114),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2151,(R Z5760 u106 106),Z2151,Z2151⟩,⟨(R (R Z2998 u106 106) u114 114),Z6716,(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4481 u109 109),(R (R Z7822 u64 64) u128 128),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1568,(R Z5287 u109 109),Z1568,Z1568⟩,⟨(R u47 Z2413 47),(R Z5842 u114 114),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3353,(R Z6913 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3694,(R Z7133 u46 46),(R u68 Z160 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4654,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1854 68),(R (R Z5545 u106 106) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),Z6210,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3878,(R (R Z7352 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u86 Z1224 86),(R Z4797 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2028 u111 111),Z5704,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2883 u64 64),(R Z6478 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4242,(R (R Z7632 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R u32 Z1413 32),(R (R Z4893 u78 78) u114 114),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z5778 u106 106) u114 114),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3092,Z6749,Z3092,Z3092⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4526,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1620 32),(R Z5332 u109 109),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2493,Z5865,Z2493,Z2493⟩,⟨Z3418,Z6936,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3536,Z7009,(R u1 Z13 1)⟩,⟨(R u86 Z895 86),(R Z4570 u106 106),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1718,(R (R Z5376 u106 106) u114 114),Z1718,Z1718⟩,⟨Z2582,Z6010,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z193 1),Z3762,Z7182,(R u1 Z193 1)⟩,⟨(R u86 Z1123 86),(R Z4692 u114 114),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z1919 u109 109),Z5569,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2749 117),Z6286,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4002 u78 78),Z7412,(R u65 Z424 65)⟩,⟨Z1299,(R Z4846 u78 78),Z1299,Z1299⟩,⟨Z2064,(R Z5728 u109 109),Z2064,Z2064⟩,⟨(R u57 Z2927 57),(R (R Z6600 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z658,Z4302,(R (R Z7722 u64 64) u128 128),Z658⟩,⟨Z1495,Z5233,Z1495,Z1495⟩,⟨Z2278,(R Z5806 u114 114),Z2278,Z2278⟩,⟨(R (R Z3181 u46 46) u64 64),Z6839,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R Z7064 u46 46),(R u65 Z30 65)⟩,⟨Z966,Z4610,Z966,Z966⟩,⟨Z1788,Z5402,Z1788,Z1788⟩,⟨Z2667,Z6078,Z2667,Z2667⟩⟩,⟨⟨(R Z251 u22 22),Z3806,(R Z7261 u46 46),(R Z251 u22 22)⟩,⟨Z1158,Z4729,Z1158,Z1158⟩,⟨Z1966,Z5656,Z1966,Z1966⟩,⟨Z2806,Z6342,Z2806,Z2806⟩⟩,⟨⟨(R Z490 u106 106),(R Z4034 u78 78),Z7459,(R Z490 u106 106)⟩,⟨Z1332,(R (R (R Z4862 u78 78) u106 106) u114 114),Z1332,Z1332⟩,⟨Z2083,Z5746,Z2083,Z2083⟩,⟨(R u57 Z2948 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4398 u114 114),(R (R Z7786 u64 64) u128 128),(R u15 Z711 15)⟩,⟨Z1533,(R Z5268 u106 106),Z1533,Z1533⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5828 u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u128 128),Z6891,(R (R (R Z3260 u111 111) u123 123) u128 128),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3645,Z7087,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4637 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),(R Z5526 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2699,(R Z6154 u46 46),Z2699,Z2699⟩⟩,⟨⟨(R Z332 u79 79),Z3858,Z7305,(R Z332 u79 79)⟩,⟨Z1181,(R Z4782 u78 78),Z1181,Z1181⟩,⟨(R u47 Z1995 47),(R Z5686 u109 109),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2844 117),Z6414,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4212,(R (R Z7521 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u91 Z1384 91),(R (R Z4881 u78 78) u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2161 u46 46),(R (R Z5764 u106 106) u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3010 57),Z6724,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z758,(R Z4490 u114 114),(R (R (R Z7839 u46 46) u64 64) u128 128),Z758⟩,⟨(R u91 Z1592 91),(R Z5291 u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z5849,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3372,Z6921,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3710,(R Z7141 u46 46),(R u68 Z164 68)⟩,⟨(R u117 Z1065 117),Z4670,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1862 68),(R Z5550 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3882,(R (R Z7361 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u57 Z1253 57),(R (R Z4816 u78 78) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2033,(R (R Z5709 u106 106) u109 109),Z2033,Z2033⟩,⟨Z2897,Z6494,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z602 15),Z4250,(R (R Z7659 u64 64) u128 128),(R u15 Z602 15)⟩,⟨(R u91 Z1429 91),(R Z4897 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2242,(R Z5783 u106 106),Z2242,Z2242⟩,⟨(R (R Z3099 u123 123) u128 128),Z6770,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4532 u114 114),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5338,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2502 u111 111),Z5869,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3451,(R Z6942 u46 46),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R (R Z7026 u64 64) u128 128),(R u1 Z17 1)⟩,⟨Z924,(R Z4579 u106 106),Z924,Z924⟩,⟨Z1726,(R Z5382 u109 109),Z1726,Z1726⟩,⟨Z2623,(R (R Z6028 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z208 65),Z3778,Z7190,(R u65 Z208 65)⟩,⟨(R u86 Z1127 86),Z4704,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1937,(R Z5575 u114 114),Z1937,Z1937⟩,⟨(R u53 Z2754 53),Z6298,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4016 u78 78),(R (R Z7433 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1310,(R Z4850 u78 78),Z1310,Z1310⟩,⟨Z2068,(R Z5732 u114 114),Z2068,Z2068⟩,⟨(R u121 Z2932 121),Z6622,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z666,Z4310,(R (R Z7732 u64 64) u128 128),Z666⟩,⟨Z1500,Z5253,Z1500,Z1500⟩,⟨(R Z2290 u106 106),Z5816,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3201,(R Z6852 u46 46),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,Z7070,(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z4618,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1797,(R Z5406 u114 114),Z1797,Z1797⟩,⟨Z2671,(R (R Z6098 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R Z276 u78 78),Z3826,(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1163,(R Z4768 u78 78),Z1163,Z1163⟩,⟨Z1972,(R Z5665 u106 106),Z1972,Z1972⟩,⟨(R u53 Z2810 53),Z6354,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4042 u78 78),Z7466,(R Z517 u27 27)⟩,⟨Z1336,(R (R Z4866 u78 78) u106 106),Z1336,Z1336⟩,⟨(R u57 Z2100 57),Z5750,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2952 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z4406,Z7797,(R u47 (R u15 Z715 15) 47)⟩,⟨Z1553,(R Z5273 u106 106),Z1553,Z1553⟩,⟨(R u47 Z2404 47),(R Z5832 u109 109),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3325,(R (R Z6900 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3671,(R (R Z7106 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4642 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1833 4),Z5535,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2710,Z6170,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z339 4),Z3862,(R (R Z7319 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u32 Z1200 32),(R Z4788 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2010,(R Z5693 u114 114),Z2010,Z2010⟩,⟨(R u117 Z2848 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4218,(R (R Z7556 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z4885 u78 78),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u47 Z2196 47),(R (R Z5768 u106 106) u114 114),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3060,Z6733,Z3060,Z3060⟩⟩,⟨⟨(R u15 Z762 15),Z4502,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u15 Z762 15)⟩,⟨(R u32 Z1607 32),(R Z5300 u114 114),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u47 (R u15 Z2421 15) 47),(R Z5855 u114 114),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3380,Z6926,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3725,(R (R Z7151 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u86 Z1104 86),(R Z4676 u114 114),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u53 Z1874 53),Z5557,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),Z6238,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3886,(R (R Z7369 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),(R (R Z4820 u78 78) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2044,(R Z5714 u106 106),Z2044,Z2044⟩,⟨(R Z2907 u128 128),Z6526,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z614 15),Z4266,(R (R Z7666 u64 64) u128 128),(R u15 Z614 15)⟩,⟨(R Z1446 u96 96),(R Z4901 u78 78),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2252,(R Z5787 u106 106),Z2252,Z2252⟩,⟨(R (R Z3103 u123 123) u128 128),(R (R Z6778 u64 64) u128 128),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z819 1),Z4546,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1659,Z5356,Z1659,Z1659⟩,⟨(R Z2506 u128 128),Z5954,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3456,Z6960,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,Z7038,(R u65 Z22 65)⟩,⟨(R Z941 u27 27),(R Z4587 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1760 u106 106),(R Z5393 u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2645,Z6040,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z218 65),Z3784,Z7197,(R u65 Z218 65)⟩,⟨Z1134,Z4708,Z1134,Z1134⟩,⟨Z1951,Z5581,Z1951,Z1951⟩,⟨(R u53 Z2759 53),Z6314,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z452,(R Z4024 u78 78),(R (R Z7443 u64 64) u128 128),Z452⟩,⟨Z1316,(R Z4854 u78 78),Z1316,Z1316⟩,⟨Z2073,Z5737,Z2073,Z2073⟩,⟨(R u121 Z2940 121),Z6634,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z676 u46 46),Z4374,(R (R Z7747 u64 64) u128 128),(R Z676 u46 46)⟩,⟨Z1506,Z5259,Z1506,Z1506⟩,⟨(R Z2294 u106 106),(R Z5820 u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3206 u128 128),(R (R Z6873 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3619,Z7074,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R Z4624 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,Z5411,Z1808,Z1808⟩,⟨Z2677,Z6114,Z2677,Z2677⟩⟩,⟨⟨(R u15 Z301 15),Z3830,Z7295,(R u15 Z301 15)⟩,⟨Z1172,(R (R Z4774 u78 78) u106 106),Z1172,Z1172⟩,⟨Z1976,Z5675,Z1976,Z1976⟩,⟨(R u53 Z2820 53),Z6370,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4048 u78 78),(R (R Z7473 u64 64) u128 128),(R Z541 u79 79)⟩,⟨Z1340,(R (R Z4870 u78 78) u114 114),Z1340,Z1340⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5754 u106 106),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2956 57),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4416,(R Z7813 u46 46),(R u15 Z719 15)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5279 u114 114),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u47 Z2409 47),(R Z5836 u109 109),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3339,Z6906,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3680,(R Z7124 u46 46),(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),(R Z4647 u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1838 4),Z5539,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2716 u114 114),Z6182,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u4 Z346 4),Z3874,Z7341,(R u4 Z346 4)⟩,⟨(R u86 Z1211 86),(R Z4792 u78 78),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2024 u111 111),Z5698,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2869,Z6462,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z583 68),(R Z4223 u109 109),(R (R Z7596 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R u32 Z1406 32),(R (R Z4889 u78 78) u114 114),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2219,(R (R Z5774 u106 106) u114 114),Z2219,Z2219⟩,⟨(R Z3074 u64 64),Z6742,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u32 Z774 32),(R Z4514 u106 106),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1612 32),Z5309,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u47 Z2463 47),(R Z5860 u114 114),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3412,(R (R Z6931 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3730,(R (R Z7166 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u86 Z1113 86),(R Z4681 u114 114),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u53 Z1885 53),(R Z5561 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2740 117),Z6254,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3984 u78 78),(R Z7388 u46 46),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4825 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2052,(R Z5719 u114 114),Z2052,Z2052⟩,⟨(R Z2911 u128 128),Z6550,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4275 u106 106),(R Z7683 u46 46),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1470,Z5201,Z1470,Z1470⟩,⟨Z2264,(R Z5791 u109 109),Z2264,Z2264⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6787,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4552,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5366,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5970,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3489,(R (R Z6981 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3501,Z7003,(R u1 Z10 1)⟩,⟨(R Z885 u22 22),(R (R Z4565 u106 106) u114 114),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u65 Z1703 65),(R Z5373 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2579,Z5990,Z2579,Z2579⟩⟩,⟨⟨(R u1 Z180 1),Z3739,Z7176,(R u1 Z180 1)⟩,⟨(R u86 Z1118 86),(R Z4689 u114 114),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u117 Z1907 117),(R Z5566 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2745 117),Z6270,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3993 u78 78),Z7402,(R u65 Z418 65)⟩,⟨Z1290,(R Z4842 u78 78),Z1290,Z1290⟩,⟨Z2058,(R Z5725 u109 109),Z2058,Z2058⟩,⟨(R u57 Z2920 57),Z6578,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z654,(R Z4291 u114 114),(R (R Z7704 u64 64) u128 128),Z654⟩,⟨Z1479,(R Z5227 u109 109),Z1479,Z1479⟩,⟨Z2274,Z5800,Z2274,Z2274⟩,⟨Z3158,(R (R Z6805 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,Z7057,(R u65 Z27 65)⟩,⟨(R u91 Z954 91),(R Z4600 u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1771,Z5398,Z1771,Z1771⟩,⟨(R Z2661 u123 123),Z6068,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z243,Z3799,(R (R Z7237 u64 64) u128 128),Z243⟩,⟨Z1151,Z4722,Z1151,Z1151⟩,⟨Z1963,(R Z5653 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2787 117),Z6330,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z464,(R Z4030 u78 78),(R (R Z7452 u64 64) u128 128),Z464⟩,⟨Z1328,(R (R Z4859 u78 78) u106 106),Z1328,Z1328⟩,⟨Z2080,(R Z5742 u114 114),Z2080,Z2080⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z6658 u46 46),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4390 u109 109),(R (R Z7768 u64 64) u128 128),(R u15 Z708 15)⟩,⟨(R u32 Z1516 32),Z5265,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z5825 u109 109) u114 114),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3233 u64 64),Z6886,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3641,(R (R Z7081 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4634 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1817,Z5417,Z1817,Z1817⟩,⟨Z2692,Z6142,Z2692,Z2692⟩⟩,⟨⟨(R Z328 u79 79),Z3839,Z7301,(R Z328 u79 79)⟩,⟨Z1178,(R Z4779 u78 78),Z1178,Z1178⟩,⟨Z1984,(R Z5682 u109 109),Z1984,Z1984⟩,⟨(R u117 Z2835 117),Z6402,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4209,(R (R Z7488 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u91 Z1375 91),(R (R Z4878 u78 78) u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2157 u46 46),(R (R Z5761 u106 106) u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3000 57),Z6719,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z4482 u109 109),(R (R Z7826 u64 64) u128 128),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u15 Z1569 15),(R Z5288 u109 109),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u47 (R u15 Z2414 15) 47),Z5843,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3355,(R (R Z6916 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3696,Z7135,(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4658,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u68 Z1857 68),(R Z5547 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z6214,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3879,Z7356,(R u68 Z361 68)⟩,⟨(R Z1233 u96 96),(R Z4798 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2029 u111 111),Z5706,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2885 u64 64),Z6486,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4246,(R Z7639 u46 46),(R u68 Z592 68)⟩,⟨(R u91 Z1422 91),(R Z4894 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2239 u123 123),(R Z5779 u106 106),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3093,(R (R Z6763 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4528,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1623 32),Z5333,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2495,Z5866,Z2495,Z2495⟩,⟨Z3422,Z6937,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3538,Z7010,(R u1 Z14 1)⟩,⟨(R u86 Z901 86),(R Z4574 u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1720,(R Z5378 u106 106),Z1720,Z1720⟩,⟨Z2585,(R Z6014 u46 46),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z202 65),Z3763,(R Z7184 u46 46),(R u65 Z202 65)⟩,⟨(R u86 Z1124 86),Z4694,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1924,Z5570,Z1924,Z1924⟩,⟨(R u117 Z2750 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4009 u78 78) u106 106),(R (R Z7422 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1300,(R Z4847 u78 78),Z1300,Z1300⟩,⟨Z2065,(R Z5729 u109 109),Z2065,Z2065⟩,⟨(R u57 Z2928 57),Z6602,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z660,Z4306,(R Z7723 u46 46),Z660⟩,⟨Z1496,Z5234,Z1496,Z1496⟩,⟨Z2285,Z5810,Z2285,Z2285⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6844 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,Z7066,(R u65 Z31 65)⟩,⟨Z970,Z4612,Z970,Z970⟩,⟨Z1789,(R Z5403 u114 114),Z1789,Z1789⟩,⟨Z2668,Z6082,Z2668,Z2668⟩⟩,⟨⟨(R Z254 u22 22),Z3808,(R (R Z7264 u64 64) u128 128),(R Z254 u22 22)⟩,⟨Z1160,Z4730,Z1160,Z1160⟩,⟨Z1968,(R Z5657 u114 114),Z1968,Z1968⟩,⟨(R u53 Z2807 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4035 u78 78),(R (R Z7460 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1333,(R (R Z4863 u78 78) u106 106),Z1333,Z1333⟩,⟨(R u57 Z2086 57),Z5747,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2949 57),(R (R Z6672 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z4400 u114 114),(R (R Z7790 u64 64) u128 128),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u86 Z1535 86),(R (R Z5269 u106 106) u109 109),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5829 u109 109),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3263 u111 111) u123 123),Z6893,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3649,Z7088,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4638 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),Z5531,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2700,Z6162,Z2700,Z2700⟩⟩,⟨⟨(R Z333 u79 79),Z3859,(R (R Z7306 u64 64) u128 128),(R Z333 u79 79)⟩,⟨Z1182,(R Z4783 u78 78),Z1182,Z1182⟩,⟨Z2000,(R Z5687 u114 114),Z2000,Z2000⟩,⟨(R u117 Z2845 117),Z6422,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4213 u106 106),(R (R Z7530 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z4882 u78 78) u109 109),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2189,(R (R Z5765 u106 106) u109 109),Z2189,Z2189⟩,⟨(R u57 Z3011 57),(R Z6727 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z759 15),Z4494,(R (R Z7842 u64 64) u128 128),(R u15 Z759 15)⟩,⟨Z1594,(R Z5292 u114 114),Z1594,Z1594⟩,⟨(R u47 Z2418 47),Z5851,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3373,Z6922,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3712,Z7143,(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),Z4671,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1863 68),(R Z5551 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3883,Z7362,(R u68 Z371 68)⟩,⟨(R u57 Z1254 57),(R Z4817 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2036,(R Z5710 u106 106),Z2036,Z2036⟩,⟨Z2901,Z6506,Z2901,Z2901⟩⟩,⟨⟨(R u15 Z603 15),Z4251,Z7660,(R u15 Z603 15)⟩,⟨(R u91 Z1430 91),(R Z4898 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2243,(R Z5784 u106 106),Z2243,Z2243⟩,⟨(R (R Z3100 u123 123) u128 128),Z6773,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z811,Z4538,Z811,Z811⟩,⟨(R (R u32 Z1630 32) u64 64),Z5339,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R Z2503 u111 111) u128 128),Z5870,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3452,(R (R Z6945 u64 64) u128 128),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3555,(R (R Z7030 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z930,(R Z4582 u106 106),Z930,Z930⟩,⟨Z1729,Z5387,Z1729,Z1729⟩,⟨Z2634,Z6030,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z212 65),Z3780,Z7191,(R u65 Z212 65)⟩,⟨(R u86 Z1128 86),Z4705,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z1945 u46 46),(R Z5576 u114 114),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2755 53),Z6302,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z436,(R (R Z4017 u78 78) u109 109),Z7434,Z436⟩,⟨Z1311,(R (R Z4851 u78 78) u109 109),Z1311,Z1311⟩,⟨Z2070,Z5734,Z2070,Z2070⟩,⟨(R u121 Z2933 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z669,Z4311,Z7736,Z669⟩,⟨(R u32 Z1501 32),Z5256,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2291 u106 106),(R (R Z5817 u109 109) u114 114),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3203,Z6854,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z7071,Z35⟩,⟨(R u4 Z980 4),Z4619,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1799,(R Z5407 u114 114),Z1799,Z1799⟩,⟨Z2672,(R (R Z6100 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z281,Z3827,(R (R Z7292 u64 64) u128 128),Z281⟩,⟨Z1164,(R Z4770 u78 78),Z1164,Z1164⟩,⟨Z1973,(R (R Z5666 u106 106) u114 114),Z1973,Z1973⟩,⟨(R u53 Z2817 53),Z6358,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z523,(R Z4045 u78 78),(R (R Z7467 u64 64) u128 128),Z523⟩,⟨Z1337,(R (R Z4867 u78 78) u106 106),Z1337,Z1337⟩,⟨(R u57 Z2102 57),Z5751,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2953 57),(R (R Z6688 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4409,Z7801,(R u15 Z716 15)⟩,⟨(R u32 Z1555 32),(R Z5275 u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u47 (R u15 Z2405 15) 47),(R Z5833 u109 109),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3327,Z6901,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3674,(R Z7114 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4644 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1834 4),(R Z5536 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2713 u114 114),Z6172,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R u4 Z340 4),Z3866,Z7330,(R u4 Z340 4)⟩,⟨(R u32 Z1202 32),(R (R Z4789 u78 78) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2013,(R Z5694 u114 114),Z2013,Z2013⟩,⟨Z2857,(R (R Z6448 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u68 Z577 68),Z4220,(R (R Z7566 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z4886 u78 78),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2198,(R Z5769 u106 106),Z2198,Z2198⟩,⟨Z3062,Z6738,Z3062,Z3062⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4506,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 Z1608 32),(R Z5302 u114 114),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2454,(R Z5856 u114 114),Z2454,Z2454⟩,⟨Z3382,Z6927,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3726,(R Z7159 u46 46),(R u68 Z169 68)⟩,⟨(R u86 Z1105 86),(R Z4677 u114 114),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u53 Z1877 53),Z5558,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2737 117),Z6242,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3911,(R Z7373 u46 46),(R u68 Z378 68)⟩,⟨(R u121 Z1270 121),(R Z4822 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2046,(R Z5716 u106 106),Z2046,Z2046⟩,⟨Z2908,(R (R Z6530 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u15 Z615 15),Z4270,(R (R Z7672 u64 64) u128 128),(R u15 Z615 15)⟩,⟨Z1447,(R Z4902 u78 78),Z1447,Z1447⟩,⟨Z2254,(R Z5788 u106 106),Z2254,Z2254⟩,⟨Z3105,Z6781,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z840 65),Z4548,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z5362,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z5958,Z2507,Z2507⟩,⟨Z3458,Z6964,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,Z7042,(R u65 Z23 65)⟩,⟨(R Z942 u27 27),(R Z4588 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5394 u109 109),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2646,Z6042,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z219 65),Z3786,(R Z7198 u46 46),(R u65 Z219 65)⟩,⟨Z1135,Z4714,Z1135,Z1135⟩,⟨Z1952,Z5582,Z1952,Z1952⟩,⟨(R u53 Z2761 53),Z6318,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z453,(R (R Z4025 u78 78) u114 114),Z7444,Z453⟩,⟨Z1319,(R Z4855 u78 78),Z1319,Z1319⟩,⟨Z2076,(R Z5738 u114 114),Z2076,Z2076⟩,⟨(R u121 Z2941 121),Z6646,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4378,(R (R Z7753 u64 64) u128 128),(R Z677 u46 46)⟩,⟨Z1507,(R Z5260 u109 109),Z1507,Z1507⟩,⟨(R u47 Z2310 47),(R Z5821 u109 109),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R Z3207 u128 128),(R (R Z6877 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3620,Z7076,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4625 u109 109) u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,Z5412,Z1813,Z1813⟩,⟨Z2678,Z6118,Z2678,Z2678⟩⟩,⟨⟨Z304,Z3832,Z7296,Z304⟩,⟨Z1173,(R Z4775 u78 78),Z1173,Z1173⟩,⟨Z1977,Z5677,Z1977,Z1977⟩,⟨(R u53 Z2821 53),Z6382,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z546,Z4190,(R Z7475 u46 46),Z546⟩,⟨(R u91 Z1368 91),(R Z4872 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2138,(R (R Z5755 u106 106) u114 114),Z2138,Z2138⟩,⟨(R u121 Z2973 121),(R (R Z6709 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z4418,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u32 Z1562 32),Z5284,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z5837 u109 109),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3341,Z6907,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3684,(R (R Z7127 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u53 Z1043 53),(R Z4648 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1848 68),Z5540,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2717,Z6186,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z347 4),Z3875,(R (R Z7342 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u86 Z1212 86),(R (R Z4793 u78 78) u114 114),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2025 u111 111),Z5699,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2878,Z6466,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z586 68),(R Z4230 u114 114),(R (R Z7604 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u32 Z1407 32),(R (R Z4890 u78 78) u114 114),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2224,(R (R Z5775 u106 106) u114 114),Z2224,Z2224⟩,⟨(R Z3075 u64 64),(R Z6744 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u32 Z777 32),Z4520,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1614 32),Z5311,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2472,(R Z5861 u114 114),Z2472,Z2472⟩,⟨Z3413,Z6932,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3733,(R Z7168 u46 46),(R u68 Z173 68)⟩,⟨(R u86 Z1114 86),(R Z4682 u114 114),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u53 Z1891 53),(R Z5562 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2741 117),Z6256,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3985 u78 78),(R (R Z7391 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4838 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2053,Z5720,Z2053,Z2053⟩,⟨(R u57 Z2914 57),(R Z6554 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4281 u109 109),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1471,Z5207,Z1471,Z1471⟩,⟨Z2266,(R Z5792 u109 109),Z2266,Z2266⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6789 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z859,(R Z4554 u106 106),Z859,Z859⟩,⟨(R u65 Z1692 65),(R Z5367 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5974,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3491,(R (R Z6991 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3505,(R Z7005 u46 46),(R u1 Z11 1)⟩,⟨(R Z887 u22 22),(R (R Z4566 u106 106) u114 114),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1706,(R (R Z5374 u106 106) u109 109),Z1706,Z1706⟩,⟨Z2580,Z6002,Z2580,Z2580⟩⟩,⟨⟨(R u1 Z181 1),Z3741,Z7179,(R u1 Z181 1)⟩,⟨(R u86 Z1119 86),(R Z4690 u114 114),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u117 Z1909 117),Z5567,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2747 117),Z6274,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3994 u78 78),(R Z7407 u46 46),(R u65 Z421 65)⟩,⟨Z1291,(R (R Z4843 u78 78) u114 114),Z1291,Z1291⟩,⟨Z2059,(R (R Z5726 u109 109) u114 114),Z2059,Z2059⟩,⟨(R u57 Z2921 57),Z6594,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z655,Z4294,(R Z7708 u46 46),Z655⟩,⟨Z1481,Z5228,Z1481,Z1481⟩,⟨Z2275,Z5801,Z2275,Z2275⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6828 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,Z7058,(R u65 Z28 65)⟩,⟨(R u91 Z958 91),Z4604,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1782,Z5399,Z1782,Z1782⟩,⟨(R Z2665 u123 123),Z6074,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z249 u22 22),Z3801,(R Z7253 u46 46),(R Z249 u22 22)⟩,⟨Z1153,Z4726,Z1153,Z1153⟩,⟨Z1964,Z5654,Z1964,Z1964⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6334 u46 46),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4032 u78 78),Z7453,(R Z487 u78 78)⟩,⟨Z1330,(R (R (R Z4860 u78 78) u106 106) u109 109),Z1330,Z1330⟩,⟨Z2081,Z5744,Z2081,Z2081⟩,⟨Z2946,(R Z6660 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4394,(R (R Z7775 u64 64) u128 128),(R u47 (R u15 Z709 15) 47)⟩,⟨Z1519,Z5266,Z1519,Z1519⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z5826 u109 109) u114 114),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u128 128),Z6887,(R (R (R Z3258 u111 111) u123 123) u128 128),(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3642,Z7082,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4635 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,(R Z5524 u109 109),Z1818,Z1818⟩,⟨Z2697,Z6146,Z2697,Z2697⟩⟩,⟨⟨(R Z329 u79 79),Z3841,Z7302,(R Z329 u79 79)⟩,⟨Z1179,(R Z4780 u78 78),Z1179,Z1179⟩,⟨(R u47 Z1985 47),(R Z5684 u109 109),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u117 Z2836 117),Z6406,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4210,(R Z7508 u46 46),(R u4 Z557 4)⟩,⟨(R u91 Z1379 91),(R (R Z4879 u78 78) u109 109),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2159 u46 46),(R (R (R Z5762 u106 106) u109 109) u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3001 57),Z6722,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R Z4483 u109 109),(R (R Z7832 u64 64) u128 128),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u15 Z1573 15),(R Z5289 u109 109),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u47 Z2415 47),Z5846,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3357,Z6917,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3707,(R (R Z7136 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u117 Z1062 117),Z4666,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1859 68),(R Z5548 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),(R Z6218 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3880,(R Z7358 u46 46),(R u68 Z365 68)⟩,⟨Z1235,(R Z4814 u78 78),Z1235,Z1235⟩,⟨Z2030,Z5707,Z2030,Z2030⟩,⟨Z2892,(R (R Z6490 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨Z595,Z4248,(R (R Z7642 u64 64) u128 128),Z595⟩,⟨(R u91 Z1423 91),(R Z4895 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z5780 u106 106),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3094,Z6764,Z3094,Z3094⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4529 u114 114),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1627 32),(R Z5334 u114 114),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2498,Z5867,Z2498,Z2498⟩,⟨Z3425,Z6938,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3540,(R (R Z7015 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R Z914 u114 114),(R Z4577 u106 106),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1723,(R Z5379 u106 106),Z1723,Z1723⟩,⟨Z2613,Z6022,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z206 65),Z3775,Z7186,(R u65 Z206 65)⟩,⟨(R u86 Z1125 86),Z4698,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1925,Z5571,Z1925,Z1925⟩,⟨(R u117 Z2751 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4010 u78 78) u106 106),Z7428,(R u65 Z428 65)⟩,⟨Z1302,(R Z4848 u78 78),Z1302,Z1302⟩,⟨Z2066,(R Z5730 u109 109),Z2066,Z2066⟩,⟨(R u57 Z2929 57),Z6606,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z663,Z4308,(R (R Z7726 u64 64) u128 128),Z663⟩,⟨Z1498,Z5247,Z1498,Z1498⟩,⟨Z2287,Z5813,Z2287,Z2287⟩,⟨(R Z3183 u46 46),(R (R Z6847 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R (R Z7067 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),Z4614,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1790,(R Z5404 u114 114),Z1790,Z1790⟩,⟨Z2669,(R Z6086 u46 46),Z2669,Z2669⟩⟩,⟨⟨(R u86 Z264 86),Z3809,(R (R Z7271 u64 64) u128 128),(R u86 Z264 86)⟩,⟨Z1161,Z4731,Z1161,Z1161⟩,⟨Z1970,Z5662,Z1970,Z1970⟩,⟨(R u53 Z2808 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4037 u78 78),Z7461,(R (R Z492 u78 78) u106 106)⟩,⟨Z1334,(R (R Z4864 u78 78) u106 106),Z1334,Z1334⟩,⟨(R u57 Z2089 57),Z5748,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2950 57),(R Z6674 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z713 15),Z4402,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u15 Z713 15)⟩,⟨(R u86 Z1544 86),(R (R Z5271 u106 106) u114 114),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u47 Z2402 47),(R Z5830 u109 109),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3317,(R Z6897 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3651,Z7093,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4640 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),(R Z5532 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2701,(R (R Z6166 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z334,Z3860,Z7310,Z334⟩,⟨Z1189,(R Z4785 u78 78),Z1189,Z1189⟩,⟨Z2004,Z5691,Z2004,Z2004⟩,⟨(R u117 Z2846 117),Z6430,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4214 u106 106),(R (R Z7538 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z4883 u78 78) u114 114),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u47 Z2194 47),(R (R Z5766 u106 106) u109 109),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3013 57),(R (R Z6730 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z760 15),Z4498,(R Z7844 u46 46),(R u15 Z760 15)⟩,⟨(R u91 Z1597 91),Z5296,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z5852,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3375,Z6923,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3713,(R (R Z7144 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),Z4672,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1864 68),Z5552,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),Z6234,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3884,Z7364,(R u68 Z372 68)⟩,⟨(R Z1256 u27 27),(R (R Z4818 u78 78) u109 109),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2038,(R (R Z5711 u106 106) u114 114),Z2038,Z2038⟩,⟨Z2904,Z6514,Z2904,Z2904⟩⟩,⟨⟨Z609,Z4252,Z7661,Z609⟩,⟨Z1435,(R Z4899 u78 78),Z1435,Z1435⟩,⟨Z2245,(R Z5785 u106 106),Z2245,Z2245⟩,⟨(R (R Z3101 u123 123) u128 128),(R Z6775 u46 46),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4542,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5352,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R (R Z2504 u111 111) u128 128),Z5871,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3454,Z6949,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3560,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z938 u27 27),(R Z4585 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1734,Z5389,Z1734,Z1734⟩,⟨Z2635,Z6034,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z213 65),Z3782,Z7193,(R u65 Z213 65)⟩,⟨Z1129,Z4706,Z1129,Z1129⟩,⟨(R Z1948 u46 46),Z5578,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2756 53),Z6306,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z440,(R (R Z4018 u78 78) u109 109),Z7436,Z440⟩,⟨Z1313,(R Z4852 u78 78),Z1313,Z1313⟩,⟨Z2071,Z5735,Z2071,Z2071⟩,⟨(R u121 Z2934 121),(R (R Z6628 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z674 u46 46),Z4312,(R (R Z7740 u64 64) u128 128),(R Z674 u46 46)⟩,⟨(R u32 Z1503 32),Z5257,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2292 u106 106),(R Z5818 u109 109),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3204,(R (R Z6855 u64 64) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3617,Z7072,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),Z4620,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1802,Z5408,Z1802,Z1802⟩,⟨Z2674,Z6106,Z2674,Z2674⟩⟩,⟨⟨(R u15 Z289 15),Z3828,Z7293,(R u15 Z289 15)⟩,⟨Z1165,(R Z4772 u78 78),Z1165,Z1165⟩,⟨Z1974,(R Z5671 u106 106),Z1974,Z1974⟩,⟨(R u53 Z2818 53),Z6362,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4046 u78 78),Z7468,(R u91 Z529 91)⟩,⟨Z1338,(R (R Z4868 u78 78) u109 109),Z1338,Z1338⟩,⟨(R u121 Z2123 121),Z5752,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),(R Z6694 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4410,(R (R Z7802 u64 64) u128 128),(R u15 Z717 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5276 u106 106),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u47 Z2407 47),(R Z5834 u109 109),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3331,Z6902,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3675,(R (R Z7117 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1023,(R Z4645 u109 109),Z1023,Z1023⟩,⟨(R u4 Z1836 4),Z5537,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2714 u114 114),Z6174,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u4 Z341 4),Z3868,(R (R Z7331 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R Z1205 u22 22),(R Z4790 u78 78),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2016,(R Z5695 u114 114),Z2016,Z2016⟩,⟨Z2859,Z6450,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z580 68),(R Z4221 u109 109),(R (R Z7577 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1394,(R Z4887 u78 78),Z1394,Z1394⟩,⟨(R u47 Z2207 47),(R Z5770 u106 106),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3072,Z6739,Z3072,Z3072⟩⟩,⟨⟨(R u32 Z770 32),Z4510,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1609 32),Z5305,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u47 Z2459 47),(R Z5858 u114 114),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3384,(R Z6928 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3727,Z7161,(R u68 Z170 68)⟩,⟨(R u86 Z1107 86),(R Z4678 u114 114),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u53 Z1879 53),(R Z5559 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2738 117),Z6246,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3967,(R (R Z7376 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),(R Z4823 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2047,(R Z5717 u109 109),Z2047,Z2047⟩,⟨(R Z2909 u128 128),(R (R Z6532 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4273 u106 106),(R (R Z7677 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨Z1453,(R Z4903 u78 78),Z1453,Z1453⟩,⟨Z2256,(R Z5789 u109 109),Z2256,Z2256⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6783,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4550,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),(R Z5363 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5962,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3460,(R (R Z6970 u64 64) u128 128),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,Z7048,(R u65 Z24 65)⟩,⟨(R u91 Z948 91),(R Z4590 u109 109),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5395 u109 109),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2649,Z6043,Z2649,Z2649⟩⟩,⟨⟨Z225,Z3787,Z7200,Z225⟩,⟨Z1137,Z4718,Z1137,Z1137⟩,⟨Z1954,Z5583,Z1954,Z1954⟩,⟨(R u117 Z2781 117),Z6319,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z459,(R (R Z4026 u78 78) u114 114),Z7447,Z459⟩,⟨Z1325,(R Z4856 u78 78),Z1325,Z1325⟩,⟨Z2077,(R Z5739 u114 114),Z2077,Z2077⟩,⟨(R u121 Z2942 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4381 u106 106),(R (R Z7758 u64 64) u128 128),(R Z678 u46 46)⟩,⟨Z1510,Z5261,Z1510,Z1510⟩,⟨(R Z2320 u46 46),(R Z5822 u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3208 u128 128),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3633,Z7077,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4626 u109 109) u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1814,Z5413,Z1814,Z1814⟩,⟨Z2680,Z6122,Z2680,Z2680⟩⟩,⟨⟨Z310,Z3833,Z7297,Z310⟩,⟨Z1175,(R (R Z4776 u78 78) u109 109),Z1175,Z1175⟩,⟨Z1978,Z5679,Z1978,Z1978⟩,⟨(R u53 Z2822 53),Z6394,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4198,(R (R Z7478 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R u91 Z1370 91),(R Z4875 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2140,(R Z5756 u106 106),Z2140,Z2140⟩,⟨(R u121 Z2976 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z4420,(R (R Z7817 u64 64) u128 128),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5285 u109 109),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u47 (R u15 Z2411 15) 47),(R Z5838 u114 114),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3351,Z6908,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3690,Z7128,(R u4 Z158 4)⟩,⟨(R Z1044 u22 22),(R Z4649 u114 114),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u68 Z1851 68),Z5541,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2718 u114 114),Z6200,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u4 Z351 4),Z3876,Z7343,(R u4 Z351 4)⟩,⟨Z1218,(R Z4794 u78 78),Z1218,Z1218⟩,⟨Z2026,Z5701,Z2026,Z2026⟩,⟨(R Z2880 u64 64),Z6470,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4234,(R (R Z7611 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1409,(R (R Z4891 u78 78) u114 114),Z1409,Z1409⟩,⟨Z2230,(R (R Z5776 u106 106) u114 114),Z2230,Z2230⟩,⟨(R Z3077 u64 64),Z6746,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4522 u109 109),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1617 32),Z5312,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5862 u114 114),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3415,Z6934,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3735,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u86 Z1115 86),(R Z4683 u114 114),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1893,(R Z5563 u109 109),Z1893,Z1893⟩,⟨(R u117 Z2742 117),Z6258,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z3986 u78 78),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),(R (R Z4839 u78 78) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2055,Z5721,Z2055,Z2055⟩,⟨(R u57 Z2916 57),Z6562,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4282 u109 109),(R (R Z7687 u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨Z1472,Z5223,Z1472,Z1472⟩,⟨Z2267,(R Z5793 u109 109),Z2267,Z2267⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6791,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z864,(R Z4556 u106 106),Z864,Z864⟩,⟨(R u65 Z1694 65),Z5369,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5978,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3495,(R Z6997 u46 46),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37738 ok37738)
