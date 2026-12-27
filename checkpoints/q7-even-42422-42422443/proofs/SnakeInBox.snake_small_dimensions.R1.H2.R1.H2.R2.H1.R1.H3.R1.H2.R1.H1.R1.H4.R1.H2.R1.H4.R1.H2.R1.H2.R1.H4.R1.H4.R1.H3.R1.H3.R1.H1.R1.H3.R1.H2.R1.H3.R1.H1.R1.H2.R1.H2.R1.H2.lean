import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s25650 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035930175722176517) (lf 90117) (lf 90117)) (node (lf 3020251171) (lf 1026922977675739194) (lf 3020251171) (lf 3020251171)) (node (lf 53331750412365) (lf 103363622977550) (lf 53331750412365) (lf 53331750412365)) (lf 2089211)) (node (node (lf 9597722763) (lf 1035953267547095140) (lf 9597722763) (lf 9597722763)) (node (lf 1466515) (lf 1144039658134208596) (lf 1466515) (lf 1466515)) (node (lf 123709890977997) (lf 1153029267484344352) (lf 123709890977997) (lf 123709890977997)) (lf 3162395)) (node (node (lf 12013756563) (lf 1135020364117164060) (lf 12013756563) (lf 12013756563)) (node (lf 8523341883) (lf 124809334915092) (lf 8523341883) (lf 8523341883)) (node (lf 57731273252903) (lf 140753059151976) (lf 57731273252903) (lf 57731273252903)) (lf 3244369)) (node (node (lf 6509830173) (lf 9371981911925203976236) (lf 6509830173) (lf 6509830173)) (node (lf 14564270277) (lf 17181728830) (lf 14564270277) (lf 14564270277)) (lf 8523735119) (lf 3473789))) (node (node (node (lf 1597575) (lf 112159112495180) (lf 1597575) (lf 1597575)) (node (lf 11068262641749675245580) (lf 1144026463994544204) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101206673) (lf 846773496901402644) (lf 15101206673) (lf 15101206673)) (lf 139104127525053)) (node (node (lf 81000834017446539126980612) (lf 138546787581959) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 9298194960918998990938) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690018385) (lf 103365099372580) (lf 53332690018385) (lf 53332690018385)) (lf 3326245)) (node (node (lf 1252013892092182534) (lf 1135030259721961500) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 13624729795) (lf 1022407286104293408) (lf 13624729795) (lf 13624729795)) (node (lf 15638257893) (lf 140751984640088) (lf 15638257893) (lf 15638257893)) (lf 3473755)) (node (node (lf 55528894341157) (lf 98964100251700) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198019) (lf 124809335472216) (lf 13893198019) (lf 13893198019)) (lf 958515) (lf 102263641554972))) (node (node (node (lf 1613957) (lf 123151745449989) (lf 1613957) (lf 1613957)) (node (lf 8707655931444491223180) (lf 1144026463994839116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308434414017740820) (lf 120957016735766) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17249067233)) (node (node (lf 1171595) (lf 837768490630152220) (lf 1171595) (lf 1171595)) (node (lf 1458342) (lf 1135032458745413732) (lf 1458342) (lf 1458342)) (node (lf 141302345441441) (lf 120958896963632) (lf 141302345441441) (lf 141302345441441)) (lf 3277113)) (node (node (lf 14563942553) (lf 8264979109117012951084) (lf 14563942553) (lf 14563942553)) (node (lf 8412634141899923931268) (lf 124809335046180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1007659) (lf 3539301)) (node (node (lf 1324080283297005574) (lf 918836584202731578) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 121509793849541) (lf 990873291277369356) (lf 121509793849541) (lf 121509793849541)) (lf 1126034062429536434) (lf 138546786828295))) (node (node (node (lf 1646727) (lf 1035947769988956250) (lf 1646727) (lf 1646727)) (node (lf 1369121227708629008) (lf 9371981930616901648462) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 15101272265) (lf 1153029267081691162) (lf 15101272265) (lf 15101272265)) (lf 3326217)) (node (node (lf 11879456911) (lf 1026922976333217820) (lf 11879456911) (lf 11879456911)) (node (lf 11585104749883086422042) (lf 1022424876948422668) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 59930430971941) (lf 107764756545598) (lf 59930430971941) (lf 59930430971941)) (lf 3490115)) (node (node (lf 18143888236565) (lf 8265123224305089069100) (lf 18143888236565) (lf 18143888236565)) (node (lf 1646665) (lf 124809335210040) (lf 1646665) (lf 1646665)) (lf 7315693613) (lf 3424627)) (node (node (lf 3825541157) (lf 1035930175722389562) (lf 3825541157) (lf 3825541157)) (node (lf 52232238784583) (lf 120955674804236) (lf 52232238784583) (lf 52232238784583)) (lf 8121147495) (lf 837768495663366196)))) (node (node (node (node (lf 155659) (lf 102263507845178) (lf 155659) (lf 155659)) (node (lf 1417387) (lf 9298194943326812946490) (lf 1417387) (lf 1417387)) (node (lf 12396576851988690042896) (lf 120956211347476) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1711436586065756268)) (node (node (lf 10403045515) (lf 1144039658134208517) (lf 10403045515) (lf 10403045515)) (node (lf 29140480991253) (lf 138546787582036) (lf 29140480991253) (lf 29140480991253)) (node (lf 1135030266232520908) (lf 1153035864554209312) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3490077)) (node (node (lf 46732801122323) (lf 125351037141020) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259873) (lf 124805575901206) (lf 4228259873) (lf 4228259873)) (node (lf 128108608413863) (lf 17181671486) (lf 128108608413863) (lf 128108608413863)) (lf 3391829)) (node (node (lf 15100813465) (lf 8264979113515059462196) (lf 15100813465) (lf 15100813465)) (node (lf 15638143177) (lf 1022435875822960708) (lf 15638143177) (lf 15638143177)) (lf 15906513073) (lf 3383707))) (node (node (node (lf 1335443) (lf 113258623828046) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786243596) (lf 9371927886321861476428) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5704933395) (lf 120958896734228) (lf 5704933395) (lf 5704933395)) (lf 9445872513899808129212)) (node (node (lf 918813498284261508) (lf 1144052852273938437) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702859460773) (lf 9372081016405773746266) (lf 134702859460773) (lf 134702859460773)) (node (lf 1585320401457315920) (lf 990910676283883556) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309863)) (node (node (lf 1677910037) (lf 1135032458745249820) (lf 1677910037) (lf 1677910037)) (node (lf 46734412128323) (lf 1022431475360464928) (lf 46734412128323) (lf 46734412128323)) (lf 15638241449) (lf 3244383)) (node (node (lf 88255274414894044227608580) (lf 9371927873127721943092) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14698504331) (lf 15235514462) (lf 14698504331) (lf 14698504331)) (lf 974899) (lf 113258623778844))) (node (node (node (lf 581639) (lf 125353251864660) (lf 581639) (lf 581639)) (node (lf 11879669927) (lf 1135020364117213262) (lf 11879669927) (lf 11879669927)) (node (lf 1769682) (lf 17181409302) (lf 1769682) (lf 1769682)) (lf 3227907)) (node (node (lf 1140973581) (lf 981883680853491740) (lf 1140973581) (lf 1140973581)) (node (lf 8120639529) (lf 1144040757646000230) (lf 8120639529) (lf 8120639529)) (node (lf 1153045214430691488) (lf 120958090723376) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3440955)) (node (node (lf 50029725442067) (lf 8043699245025388494892) (lf 50029725442067) (lf 50029725442067)) (node (lf 1630279) (lf 138003474595878) (lf 1630279) (lf 1630279)) (lf 2056429) (lf 3457383)) (node (node (lf 1384615) (lf 8486421110491804434490) (lf 1384615) (lf 1384615)) (node (lf 130306960662733) (lf 846761401736445964) (lf 130306960662733) (lf 130306960662733)) (lf 8121131093) (lf 810742499852582956))) (node (node (node (lf 1646725) (lf 1144034161046044762) (lf 1646725) (lf 1646725)) (node (lf 11879686313) (lf 1008926169741606996) (lf 11879686313) (lf 11879686313)) (node (lf 12765696389844703002698) (lf 846773497706709024) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162383)) (node (node (lf 14026940557) (lf 1144016568389681180) (lf 14026940557) (lf 14026940557)) (node (lf 1126003273486450842) (lf 1044959917515800588) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 107598678076771388835266596) (lf 17181409342) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342661)) (node (node (lf 1279039888305635348) (lf 9371927868729675431980) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 7047028807) (lf 124807724630084) (lf 7047028807) (lf 7047028807)) (lf 1941733) (lf 3375481)) (node (node (lf 7046897705) (lf 8265123232001670463546) (lf 7046897705) (lf 7046897705)) (node (lf 52232104501263) (lf 1153029266142167052) (lf 52232104501263) (lf 52232104501263)) (lf 66528440164409) (lf 1026919680013271092)))) (node (node (node (node (lf 548883) (lf 1144016568860000314) (lf 548883) (lf 548883)) (node (lf 1400995) (lf 9372080998813587701818) (lf 1400995) (lf 1400995)) (node (lf 123709085573325) (lf 846764700808249364) (lf 123709085573325) (lf 123709085573325)) (lf 1711436586065756268)) (node (node (lf 1155085) (lf 126452763656294) (lf 1155085) (lf 1155085)) (node (lf 11363716796102272647188) (lf 8486511200076538052698) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 138553499295948) (lf 1044956070567280672) (lf 138553499295948) (lf 138553499295948)) (lf 3244321)) (node (node (lf 83417800140907063963435012) (lf 1008926169741606940) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 175926021586976) (lf 15235514390) (lf 175926021586976) (lf 175926021586976)) (node (lf 1908841) (lf 1153040265016705092) (lf 1908841) (lf 1908841)) (lf 3539285)) (node (node (lf 2885984291) (lf 8265060178308352278580) (lf 2885984291) (lf 2885984291)) (node (lf 6107537483) (lf 140752723673156) (lf 6107537483) (lf 6107537483)) (lf 17248690353) (lf 3506559))) (node (node (node (lf 1089541) (lf 1035941172919189582) (lf 1089541) (lf 1089541)) (node (lf 103915728511141) (lf 9371954907919625748556) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728659) (lf 990899680093700116) (lf 1728659) (lf 1728659)) (lf 14093884496544902529118)) (node (node (lf 1171471) (lf 837764092583575580) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 1035951067651424352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709890961617) (lf 103365233590310) (lf 123709890961617) (lf 123709890961617)) (lf 3457325)) (node (node (lf 2214797333) (lf 1144040757645852700) (lf 2214797333) (lf 2214797333)) (node (lf 55531042086981) (lf 124805307940896) (lf 55531042086981) (lf 55531042086981)) (lf 1007725) (lf 3408225)) (node (node (lf 99517413531813) (lf 9298167918430513791028) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249124497688531386436) (lf 17181925596) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2056437) (lf 119855693643804))) (node (node (node (lf 204817) (lf 138547525812308) (lf 204817) (lf 204817)) (node (lf 11812552870) (lf 8486511193479468286030) (lf 11812552870) (lf 11812552870)) (node (lf 1777753) (lf 1153009475872096282) (lf 1777753) (lf 1777753)) (lf 3514795)) (node (node (lf 2214731789) (lf 98964099989532) (lf 2214731789) (lf 2214731789)) (node (lf 12416622745) (lf 1022398488668962828) (lf 12416622745) (lf 12416622745)) (node (lf 843875) (lf 120958897029176) (lf 843875) (lf 843875)) (lf 3309887)) (node (node (lf 10404224881745549475850) (lf 9371864818334892130348) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12027736546106405347334) (lf 138001327194160) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1859755) (lf 3441003)) (node (node (lf 15503515811) (lf 927843783457488954) (lf 15503515811) (lf 15503515811)) (node (lf 130306960629901) (lf 990879888347234316) (lf 130306960629901) (lf 130306960629901)) (lf 8389566517) (lf 94566926155820))) (node (node (node (lf 1384601) (lf 1035951066443415559) (lf 1384601) (lf 1384601)) (node (lf 3959840803) (lf 1135026961187029076) (lf 3959840803) (lf 3959840803)) (node (lf 104576584825607806998102042) (lf 972880884343177248) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195157)) (node (node (lf 1204243) (lf 1135019264605519900) (lf 1204243) (lf 1204243)) (node (lf 139100906021045) (lf 124807187382286) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229124) (lf 140750777450566) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342663)) (node (node (lf 10738679950) (lf 9298167914032467279916) (lf 10738679950) (lf 10738679950)) (node (lf 5973352521) (lf 16846127292) (lf 5973352521) (lf 5973352521)) (lf 16980484325) (lf 3473785)) (node (node (lf 15637749927) (lf 9298140900131284402234) (lf 15637749927) (lf 15637749927)) (node (lf 114912858300559) (lf 1153035863212032012) (lf 114912858300559) (lf 114912858300559)) (lf 13872496543863466033208) (lf 1144013270325116980)))) (node (node (node (node (lf 1204357) (lf 1008918475643289676) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 9371873843126332932172) (lf 12550758539) (lf 12550758539)) (node (lf 14027432137) (lf 846766899831537684) (lf 14027432137) (lf 14027432137)) (lf 141304224522429)) (node (node (lf 42334217707533) (lf 1144040758115811430) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915996995733) (lf 1026940569861783642) (lf 103915996995733) (lf 103915996995733)) (node (lf 69825364451407) (lf 846773497975144484) (lf 69825364451407) (lf 69825364451407)) (lf 3178789)) (node (node (lf 83572884127876) (lf 1144034160575987740) (lf 83572884127876) (lf 83572884127876)) (node (lf 97322144410151951708749891) (lf 1022424877887946778) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500738633) (lf 990910679236673616) (lf 66527500738633) (lf 66527500738633)) (lf 3342681)) (node (node (lf 8338730055520019054755) (lf 9371873829932193398836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893214411) (lf 124809335406672) (lf 13893214411) (lf 13893214411)) (lf 140753327751344) (lf 94560953008135))) (node (node (node (lf 565253) (lf 1135020364855738446) (lf 565253) (lf 565253)) (node (lf 103915460010125) (lf 1035940072535146572) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972369429) (lf 1153040261795479572) (lf 48933972369429) (lf 48933972369429)) (lf 115457101795695841518534718)) (node (node (lf 1216014781350232070) (lf 1026915279751708700) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 12349489318) (lf 9372081019704308629600) (lf 12349489318) (lf 12349489318)) (node (lf 123709890896033) (lf 882808892869345328) (lf 123709890896033) (lf 123709890896033)) (lf 3424565)) (node (node (lf 10805780629) (lf 8264952087519248678956) (lf 10805780629) (lf 10805780629)) (node (lf 97926681115943860034904068) (lf 1022413883442593828) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 909387) (lf 3391845)) (node (node (lf 8412490009117514285188) (lf 9371981916323250487348) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124497688531337228) (lf 6789068428839538032652) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2056403) (lf 126450682527751))) (node (node (node (lf 598057) (lf 1008926169741606919) (lf 598057) (lf 598057)) (node (lf 11409866894) (lf 9298185947122674466894) (lf 11409866894) (lf 11409866894)) (node (lf 66526426865689) (lf 936852086921494554) (lf 66526426865689) (lf 66526426865689)) (lf 3211529)) (node (node (lf 5436088337) (lf 927843783054671900) (lf 5436088337) (lf 5436088337)) (node (lf 32439015923739) (lf 1022407284762116108) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892579) (lf 990906279579484216) (lf 1892579) (lf 1892579)) (lf 3506497)) (node (node (lf 12550627467) (lf 1008900880974118956) (lf 12550627467) (lf 12550627467)) (node (lf 127007486173379) (lf 138003474677808) (lf 127007486173379) (lf 127007486173379)) (lf 1126029664382959786) (lf 3285391)) (node (node (lf 3288670247) (lf 9298086856935755857978) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132620) (lf 846777894411108364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980549861) (lf 1035922481221517356))) (node (node (node (lf 1006739467) (lf 1135030260460388448) (lf 1006739467) (lf 1006739467)) (node (lf 12148170915) (lf 123153356161108) (lf 12148170915) (lf 12148170915)) (node (lf 1126020867820241050) (lf 120957016981536) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3227927)) (node (node (lf 3422773267) (lf 1008919572671741980) (lf 3422773267) (lf 3422773267)) (node (lf 1135011022429913260) (lf 138003474399246) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003074083391570215076) (lf 14765490270) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490125)) (node (node (lf 1261710) (lf 9298185928430976794668) (lf 1261710) (lf 1261710)) (node (lf 14027399367) (lf 17181925564) (lf 14027399367) (lf 14027399367)) (lf 16980484269) (lf 3375485)) (node (node (lf 12416589993) (lf 1008908579166224442) (lf 12416589993) (lf 12416589993)) (node (lf 114363102478478) (lf 1044956069225103372) (lf 114363102478478) (lf 114363102478478)) (lf 1040507) (lf 102263641767994))))) (node (node (node (node (node (lf 155653) (lf 1035930177802911802) (lf 155653) (lf 155653)) (node (lf 3959791659) (lf 9298185936127558189114) (lf 3959791659) (lf 3959791659)) (node (lf 53331750412361) (lf 140750105985038) (lf 53331750412361) (lf 53331750412361)) (lf 2056411)) (node (node (lf 10403029131) (lf 1035953267681312868) (lf 10403029131) (lf 10403029131)) (node (lf 12550824099) (lf 126451891093588) (lf 12550824099) (lf 12550824099)) (node (lf 139103322218715) (lf 990900780410650656) (lf 139103322218715) (lf 139103322218715)) (lf 3244315)) (node (node (lf 14161240211) (lf 1144027563506122780) (lf 14161240211) (lf 14161240211)) (node (lf 174830805049402) (lf 138003474448404) (lf 174830805049402) (lf 174830805049402)) (node (lf 108203214782563847118798918) (lf 972885277557686334) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260753)) (node (node (lf 6509830169) (lf 1135001672419835948) (lf 6509830169) (lf 6509830169)) (node (lf 15638012101) (lf 17181925438) (lf 15638012101) (lf 15638012101)) (lf 17248919785) (lf 3506557))) (node (node (node (lf 1204363) (lf 1144026463994478597) (lf 1204363) (lf 1204363)) (node (lf 11068532859376786292772) (lf 8265123241897275113548) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8265082710607389065360) (lf 990888684977258516) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 9445872513900345131228)) (node (node (lf 112711552835723) (lf 138547525812344) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025317) (lf 9371981937213971415130) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332690018337) (lf 972880884611612708) (lf 53332690018337) (lf 53332690018337)) (lf 3162407)) (node (node (lf 152833727062022) (lf 1144037459110920220) (lf 152833727062022) (lf 152833727062022)) (node (lf 14161633475) (lf 1022413883174158368) (lf 14161633475) (lf 14161633475)) (node (lf 15638257865) (lf 1153049062452035672) (lf 15638257865) (lf 15638257865)) (lf 3490139)) (node (node (lf 88253503491431971867082756) (lf 1144013269855010868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698537163) (lf 124809066037336) (lf 14698537163) (lf 14698537163)) (lf 1007735) (lf 112155286536197))) (node (node (node (lf 122887) (lf 123154228576340) (lf 122887) (lf 122887)) (node (lf 8707709976289488486540) (lf 9372081008709192351820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544308436063486509076) (lf 103365904564246) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 17249050849)) (node (node (lf 13892706443) (lf 918833285130780700) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 1144039658134372452) (lf 1515577) (lf 1515577)) (node (lf 141302345375905) (lf 103365904941104) (lf 141302345375905) (lf 141302345375905)) (lf 3309881)) (node (node (lf 14564139161) (lf 8412553061706957799468) (lf 14564139161) (lf 14564139161)) (node (lf 1026930679425286276) (lf 1044959919126413348) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 614443) (lf 3359079)) (node (node (lf 10847144904496058220550) (lf 8043699252721969889338) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713566560397) (lf 666609716973174796) (lf 112713566560397) (lf 112713566560397)) (lf 2007157) (lf 139646432673797))) (node (node (node (lf 1187973) (lf 119855693889626) (lf 1187973) (lf 1187973)) (node (lf 1450157) (lf 1135020364117508174) (lf 1450157) (lf 1450157)) (node (lf 15101272217) (lf 140752253567002) (lf 15101272217) (lf 15101272217)) (lf 3195149)) (node (node (lf 14026940559) (lf 1035930175722176540) (lf 14026940559) (lf 14026940559)) (node (lf 103916399648923) (lf 1022425976460066828) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731139018789) (lf 108864268189758) (lf 57731139018789) (lf 57731139018789)) (lf 3178821)) (node (node (lf 18143888236557) (lf 8412697176895033917484) (lf 18143888236557) (lf 18143888236557)) (node (lf 4899528773) (lf 140752723574840) (lf 4899528773) (lf 4899528773)) (lf 8389501005) (lf 3506547)) (node (node (lf 7046766629) (lf 102262635135034) (lf 7046766629) (lf 7046766629)) (node (lf 44535523106831) (lf 7674728317161321299980) (lf 44535523106831) (lf 44535523106831)) (lf 8523800679) (lf 918833288956182580)))) (node (node (node (node (lf 286731) (lf 102263642062906) (lf 286731) (lf 286731)) (node (lf 11611234467) (lf 9371981919621785370682) (lf 11611234467) (lf 11611234467)) (node (lf 12396644407632502292496) (lf 846761402273316884) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1711436586065756268)) (node (node (lf 13624270987) (lf 1144039658604183652) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 139646433427540) (lf 31339638464533) (lf 31339638464533)) (node (lf 123160135155916) (lf 990910676015448096) (lf 123160135155916) (lf 123160135155916)) (lf 3522845)) (node (node (lf 46731190542357) (lf 8053751836) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825606689) (lf 124806381305878) (lf 3825606689) (lf 3825606689)) (node (lf 127558852821190) (lf 17180639294) (lf 127558852821190) (lf 127558852821190)) (lf 3424597)) (node (node (lf 15100813457) (lf 8486340042399976734772) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 124809335308356) (lf 1663051) (lf 1663051)) (lf 17248886993) (lf 3408255))) (node (node (node (lf 1597587) (lf 1008919575154917454) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 8412724216084984234060) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586579) (lf 140750106034196) (lf 6107586579) (lf 6107586579)) (lf 9335178535360133824700)) (node (node (lf 7527046280383705464964) (lf 1144052852743716988) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702859460757) (lf 8486529217773582450784) (lf 134702859460757) (lf 134702859460757)) (node (lf 1585320401457315872) (lf 1153040262869221412) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162411)) (node (node (lf 2214797335) (lf 1144039658134208540) (lf 2214797335) (lf 2214797335)) (node (lf 55531042021443) (lf 1022435873407041568) (lf 55531042021443) (lf 55531042021443)) (lf 1049465172316979368) (lf 3318163)) (node (node (lf 95119098552483) (lf 8412724202890844700724) (lf 95119098552483) (lf 95119098552483)) (node (lf 8043708269824413548682) (lf 127558584336488) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 811059) (lf 5637373957))) (node (node (node (lf 1171591) (lf 126452763508820) (lf 1171591) (lf 1171591)) (node (lf 11879669903) (lf 1144027563506171982) (lf 11879669903) (lf 11879669903)) (node (lf 14497235142) (lf 17181671446) (lf 14497235142) (lf 14497235142)) (lf 3260675)) (node (node (lf 2214731791) (lf 1008905279020367900) (lf 2214731791) (lf 2214731791)) (node (lf 8120639513) (lf 9372081023002843512934) (lf 8120639513) (lf 8120639513)) (node (lf 1153045214430625952) (lf 990906279042613296) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3473723)) (node (node (lf 50031738724379) (lf 8265060173910305767468) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027628456416746422278) (lf 140752723427366) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1941707) (lf 3309929)) (node (node (lf 15503532199) (lf 918836586618650682) (lf 15503532199) (lf 15503532199)) (node (lf 121510062301325) (lf 990876589812301836) (lf 121510062301325) (lf 121510062301325)) (lf 8121131061) (lf 837764097616855084))) (node (node (node (lf 1253521) (lf 1144034161180262490) (lf 1253521) (lf 1253521)) (node (lf 11879686289) (lf 1026940568519524436) (lf 11879686289) (lf 11879686289)) (node (lf 12765696389844703002650) (lf 990888685782564896) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3244303)) (node (node (lf 11879587985) (lf 981896874993221660) (lf 11879587985) (lf 11879587985)) (node (lf 9224218816401005428890) (lf 140752723214348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 134705812644037) (lf 972885284268736580) (lf 134705812644037) (lf 134705812644037)) (lf 3162439)) (node (node (lf 1279039888305635340) (lf 8412724198492798189612) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5436416069) (lf 124808529936464) (lf 5436416069) (lf 5436416069)) (lf 2072813) (lf 3408249)) (node (node (lf 11342766245) (lf 8412697184591615311930) (lf 11342766245) (lf 11342766245)) (node (lf 100949364581849158054887438) (lf 7674737324360576057356) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 66527500640313) (lf 1035926879268028468)))) (node (node (node (node (lf 548899) (lf 1144016568994218042) (lf 548899) (lf 548899)) (node (lf 1532075) (lf 8486430127586663841868) (lf 1532075) (lf 1532075)) (node (lf 14027448525) (lf 990879888884105236) (lf 14027448525) (lf 14027448525)) (lf 208915598835820)) (node (node (lf 42333143932939) (lf 126452897874022) (lf 42333143932939) (lf 42333143932939)) (node (lf 11363716797751741415444) (lf 1008926171352268890) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 53332690034767) (lf 140752253616160) (lf 53332690034767) (lf 53332690034767)) (lf 3277089)) (node (node (lf 83418980732527781374738436) (lf 1035947767908483100) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 175925618933792) (lf 16846127126) (lf 175925618933792) (lf 175925618933792)) (node (lf 66527500755045) (lf 120959433162820) (lf 66527500755045) (lf 66527500755045)) (lf 3178841)) (node (node (lf 87650737709102135901454371) (lf 8412634130898297126964) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5167996939) (lf 124809335324742) (lf 5167996939) (lf 5167996939)) (lf 140753327947984) (lf 3539327))) (node (node (node (lf 106501) (lf 113258624122958) (lf 106501) (lf 106501)) (node (lf 97318390243469) (lf 1026932873280389196) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 882786897133862932) (lf 14698569923) (lf 14698569923)) (lf 14093884496544902529086)) (node (node (lf 1215980696489771014) (lf 94563637493788) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 9002839869819446395028) (lf 9371981940512506298464) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 141302345474265) (lf 140750106181670) (lf 141302345474265) (lf 141302345474265)) (lf 3522861)) (node (node (lf 5972893717) (lf 138546787581980) (lf 5972893717) (lf 5972893717)) (node (lf 97926090784102505085681668) (lf 1044959918857977888) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 893003) (lf 3490145)) (node (node (lf 125906229469349) (lf 9371954894725486215220) (lf 125906229469349) (lf 125906229469349)) (node (lf 12248998395249496195084) (lf 17181728862) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2007267) (lf 123154228576284))) (node (node (node (lf 335889) (lf 139646903238740) (lf 335889) (lf 335889)) (node (lf 96768433111182) (lf 1008919574282502222) (lf 96768433111182) (lf 96768433111182)) (node (lf 53332287332425) (lf 846773497304055834) (lf 53332287332425) (lf 53332287332425)) (lf 3547567)) (node (node (lf 3288473613) (lf 1135006070465789980) (lf 3288473613) (lf 3288473613)) (node (lf 101716906541208) (lf 124803965173772) (lf 101716906541208) (lf 101716906541208)) (node (lf 811075) (lf 103366441812024) (lf 811075) (lf 811075)) (lf 3350935)) (node (node (lf 10404368996933625331722) (lf 8412643133699505373228) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 13893181639) (lf 1022424879364341808) (lf 13893181639) (lf 13893181639)) (lf 2056395) (lf 3457387)) (node (node (lf 1892519) (lf 8265069188806141919290) (lf 1892519) (lf 1892519)) (node (lf 8707854109071898132676) (lf 1153009474932572172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852564565) (lf 981879285692973100))) (node (node (node (lf 1646745) (lf 123154228772960) (lf 1646745) (lf 1646745)) (node (lf 3959840787) (lf 1144034160575987796) (lf 3959840787) (lf 3959840787)) (node (lf 121510733439179) (lf 120958896832544) (lf 121510733439179) (lf 121510733439179)) (lf 3277077)) (node (node (lf 1543675923) (lf 1144026463994478620) (lf 1543675923) (lf 1543675923)) (node (lf 139100906021037) (lf 1022424877082640398) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229092) (lf 140751448539216) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375437)) (node (node (lf 1310874) (lf 9371954890327439704108) (lf 1310874) (lf 1310874)) (node (lf 7047094345) (lf 15235252318) (lf 7047094345) (lf 7047094345)) (lf 15906676941) (lf 3506553)) (node (node (lf 11879653541) (lf 9371927876426256826426) (lf 11879653541) (lf 11879653541)) (node (lf 114912858267791) (lf 990910674673270796) (lf 114912858267791) (lf 114912858267791)) (lf 13872496543862660726840) (lf 918836587491065914)))) (node (node (node (node (lf 1597573) (lf 1008918475777507404) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 981896874993287244) (lf 1417261) (lf 1417261)) (node (lf 15101206733) (lf 990882087907393556) (lf 15101206733) (lf 15101206733)) (lf 139104664527069)) (node (node (lf 42334217805837) (lf 1144040757645852679) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 9298185953719744233562) (lf 103916265447589) (lf 103916265447589)) (node (lf 1576329145255452762) (lf 846777896021721124) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 3227941)) (node (node (lf 98966046916740) (lf 1026943867054456860) (lf 98966046916740) (lf 98966046916740)) (node (lf 13356277955) (lf 124809334964250) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738601) (lf 1153040265822011472) (lf 66527500738601) (lf 66527500738601)) (lf 3359067)) (node (node (lf 1351717) (lf 981883680853753908) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 124808529166416) (lf 13758980291) (lf 13758980291)) (lf 140753059315888) (lf 98964972404764))) (node (node (node (lf 1155205) (lf 1144027563976278094) (lf 1155205) (lf 1155205)) (node (lf 130303739076749) (lf 9298194953222417596492) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 120956211937300) (lf 48933972254741) (lf 48933972254741)) (lf 17181958394)) (node (node (lf 9731956875) (lf 94566053412892) (lf 9731956875) (lf 9731956875)) (node (lf 1507506) (lf 1035953266674679908) (lf 1507506) (lf 1507506)) (node (lf 141302345474209) (lf 891816092124102704) (lf 141302345474209) (lf 141302345474209)) (lf 3473717)) (node (node (lf 12416393365) (lf 8412526040109193527340) (lf 12416393365) (lf 12416393365)) (node (lf 125907840311491) (lf 124807187562532) (lf 125907840311491) (lf 125907840311491)) (lf 909355) (lf 3424613)) (node (node (lf 8412526037914533249156) (lf 1144013269855305780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724082885) (lf 846758103201513484) (lf 114912724082885) (lf 114912724082885)) (lf 1859795) (lf 8926461980))) (node (node (node (lf 79791760605869320014184452) (lf 1008926172358901850) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 9371972923417646891086) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 120958896783386) (lf 66526963769417) (lf 66526963769417)) (lf 3227913)) (node (node (lf 5436219409) (lf 102260219002908) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957909034) (lf 1022408384273760268) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859779) (lf 1153035866164822072) (lf 1859779) (lf 1859779)) (lf 3522881)) (node (node (lf 14698111115) (lf 1026915279752036396) (lf 14698111115) (lf 14698111115)) (node (lf 15503777987) (lf 1044959919931719728) (lf 15503777987) (lf 15503777987)) (lf 1941613) (lf 3482023)) (node (node (lf 3825541159) (lf 9371873833230728282170) (lf 3825541159) (lf 3825541159)) (node (lf 8707854107422429315212) (lf 990893082486964236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16980549813) (lf 94566926450732))) (node (node (node (lf 1812045835) (lf 1144037459580928096) (lf 1812045835) (lf 1812045835)) (node (lf 12148170899) (lf 1144037459110920276) (lf 12148170899) (lf 12148170899)) (node (lf 1126020867820175514) (lf 7305793446681575456800) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3277079)) (node (node (lf 10403094675) (lf 1026933971449659420) (lf 10403094675) (lf 10403094675)) (node (lf 138551150198964) (lf 140752723230734) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892455) (lf 127558114312296) (lf 1892455) (lf 1892455)) (lf 3457359)) (node (node (lf 1318945) (lf 9371972904725949218860) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 124807723647038) (lf 14564270279) (lf 14564270279)) (lf 15906480301) (lf 3391869)) (node (node (lf 15637815465) (lf 9298167921729048674362) (lf 15637815465) (lf 15637815465)) (node (lf 114363102445710) (lf 140752253452300) (lf 114363102445710) (lf 114363102445710)) (lf 1007707) (lf 1008908580038639674))))) (node (node (node (node (node (lf 548869) (lf 1035930175722176519) (lf 548869) (lf 548869)) (node (lf 3020251147) (lf 9371972912422530613306) (lf 3020251147) (lf 3020251147)) (node (lf 12396644407632502292552) (lf 120955809021966) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 2056379)) (node (node (lf 11476770955) (lf 125353252028516) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 1135033558256894036) (lf 12550824083) (lf 12550824083)) (node (lf 139103053766861) (lf 8560181050895361425440) (lf 139103053766861) (lf 139103053766861)) (lf 3277083)) (node (node (lf 1220629) (lf 119852807913500) (lf 1220629) (lf 1220629)) (node (lf 4228325425) (lf 140752723279892) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798886) (lf 107758448312382) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342673)) (node (node (lf 6509830161) (lf 1144008871808794668) (lf 6509830161) (lf 6509830161)) (node (lf 14564335817) (lf 1022425980218163268) (lf 14564335817) (lf 14564335817)) (lf 15906709681) (lf 3539325))) (node (node (node (lf 1335435) (lf 1144026464464650316) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292748) (lf 8486484170782192386124) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728595) (lf 1153022669609173012) (lf 1728595) (lf 1728595)) (lf 9445872513900345131196)) (node (node (lf 112711552868493) (lf 139646903238776) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702591025301) (lf 1135026961187274842) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332689952801) (lf 140750106165284) (lf 53332689952801) (lf 53332689952801)) (lf 3227943)) (node (node (lf 152833659912198) (lf 1035953265466703900) (lf 152833659912198) (lf 152833659912198)) (node (lf 8338874188302428700867) (lf 124807187529760) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257833) (lf 17181671518) (lf 15638257833) (lf 15638257833)) (lf 3539291)) (node (node (lf 88255274378863047984037892) (lf 8265123228703135580212) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893197963) (lf 140752723837016) (lf 13893197963) (lf 13893197963)) (lf 974947) (lf 112159112134684))) (node (node (node (lf 188423) (lf 123151745449991) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 981897974504915022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564352199) (lf 120958090608662) (lf 14564352199) (lf 14564352199)) (lf 141304291885280)) (node (node (lf 1695887) (lf 927840484519739420) (lf 1695887) (lf 1695887)) (node (lf 3825639449) (lf 9372081021903331885156) (lf 3825639449) (lf 3825639449)) (node (lf 1153045214430691536) (lf 1044938479454978096) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3359035)) (node (node (lf 972878685320454292) (lf 8486340038001930223660) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1026932878448541828) (lf 140752723410980) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 109412288176133264657432618) (lf 3408231)) (node (node (lf 1324114368224616454) (lf 8265060181606887161914) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 121509793849485) (lf 1153002877862707212) (lf 121509793849485) (lf 121509793849485)) (lf 8389599349) (lf 139646903238684))) (node (node (node (lf 1253509) (lf 119855828107354) (lf 1253509) (lf 1253509)) (node (lf 1450153) (lf 1144027563506466894) (lf 1450153) (lf 1450153)) (node (lf 123159866572952) (lf 846766900636844064) (lf 123159866572952) (lf 123159866572952)) (lf 3244301)) (node (node (lf 10805715085) (lf 102262634922012) (lf 10805715085) (lf 10805715085)) (node (lf 102816351084699) (lf 1022431474018287628) (lf 102816351084699) (lf 102816351084699)) (node (lf 107598678076773038304280644) (lf 14765490238) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195205)) (node (node (lf 15944730714125) (lf 8486484153190006341676) (lf 15944730714125) (lf 15944730714125)) (node (lf 5436416071) (lf 140754334187576) (lf 5436416071) (lf 5436416071)) (lf 8389500973) (lf 3539315)) (node (node (lf 3825606697) (lf 1135009369000935482) (lf 3825606697) (lf 3825606697)) (node (lf 61029271347279) (lf 990899679556829196) (lf 61029271347279) (lf 61029271347279)) (lf 66528440295513) (lf 98964972666932)))) (node (node (node (node (lf 548875) (lf 1135009369605242938) (lf 548875) (lf 548875)) (node (lf 12550774955) (lf 1135009369001230394) (lf 12550774955) (lf 12550774955)) (node (lf 12396644407632502259728) (lf 990876590349172756) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 208915598884980)) (node (node (lf 11476885643) (lf 1144039658134208519) (lf 11476885643) (lf 11476885643)) (node (lf 11363716797751741530148) (lf 1144052852273938516) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 138553499295962) (lf 1153040262600785952) (lf 138553499295962) (lf 138553499295962)) (lf 3178785)) (node (node (lf 46732801155093) (lf 138546787287068) (lf 46732801155093) (lf 46732801155093)) (node (lf 175926021652528) (lf 15235252246) (lf 175926021652528) (lf 175926021652528)) (node (lf 127558852821158) (lf 1153035866970128452) (lf 127558852821158) (lf 127558852821158)) (lf 3473749)) (node (node (lf 123156108083344) (lf 9371783757939645825076) (lf 123156108083344) (lf 123156108083344)) (node (lf 5302231115) (lf 124807723860036) (lf 5302231115) (lf 5302231115)) (lf 17248886961) (lf 3441023))) (node (node (node (lf 1597603) (lf 1008919575289135182) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 8486511192379956658252) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794259) (lf 120956211675156) (lf 1794259) (lf 1794259)) (lf 2089087)) (node (node (lf 918828891447050372) (lf 1144052852273938439) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936804533563976614036) (lf 1026943868396666976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1585320401457250336) (lf 140752253648932) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375405)) (node (node (lf 3825410071) (lf 126451891093532) (lf 3825410071) (lf 3825410071)) (node (lf 46734412161093) (lf 124809335013408) (lf 46734412161093) (lf 46734412161093)) (lf 909421) (lf 3342687)) (node (node (lf 99517413499043) (lf 8486511179185817124916) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679437) (lf 17181671523) (lf 1679437) (lf 1679437)) (lf 679987) (lf 8926167068))) (node (node (node (lf 1368199) (lf 8926462036) (lf 1368199) (lf 1368199)) (node (lf 11879637135) (lf 8265123242996786741326) (lf 11879637135) (lf 11879637135)) (node (lf 1769670) (lf 846764701210902554) (lf 1769670) (lf 1769670)) (lf 3416479)) (node (node (lf 3288473615) (lf 1026919677798285340) (lf 3288473615) (lf 3288473615)) (node (lf 11511308765289616048152) (lf 1144052852273938552) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1153045214162190496) (lf 990910677089189936) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3506491)) (node (node (lf 50031738707987) (lf 8412634126500250615852) (lf 50031738707987) (lf 50031738707987)) (node (lf 98531217785703672605851654) (lf 1022418282294476848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941675) (lf 3359083)) (node (node (lf 1368227) (lf 9298077849736501100602) (lf 1368227) (lf 1368227)) (node (lf 130306155323533) (lf 1153006176397639692) (lf 130306155323533) (lf 130306155323533)) (lf 8389566565) (lf 918828890909671468))) (node (node (node (lf 1384593) (lf 1035951066443415557) (lf 1384593) (lf 1384593)) (node (lf 1466419) (lf 1035947767908483156) (lf 1466419) (lf 1466419)) (node (lf 12765696389844702937114) (lf 882808891795603488) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260687)) (node (node (lf 14027071633) (lf 1008918473160097820) (lf 14027071633) (lf 14027071633)) (node (lf 1126002723126591642) (lf 140754333827084) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 128108474179749) (lf 120959433932868) (lf 128108474179749) (lf 128108474179749)) (lf 3227975)) (node (node (lf 1279038238836817932) (lf 8486511174787770613804) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5973286981) (lf 124809066807384) (lf 5973286981) (lf 5973286981)) (lf 1941709) (lf 3424633)) (node (node (lf 11879653543) (lf 8486484160886587736122) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644900102929465358) (lf 7969885229540465754124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13872496543863466164312) (lf 98964972961844)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927853682350473292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400971) (lf 927853681478058060) (lf 1400971) (lf 1400971)) (node (lf 15101206735) (lf 1153009475469443092) (lf 15101206735) (lf 15101206735)) (lf 141304224719069)) (node (node (lf 24740957921293) (lf 1135033558861054054) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973740197) (lf 9371954915616207143002) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825498701915) (lf 140748226543648) (lf 69825498701915) (lf 69825498701915)) (lf 3359011)) (node (node (lf 83418980840614172431630340) (lf 119854821228572) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1597507) (lf 17181728790) (lf 1597507) (lf 1597507)) (node (lf 66527500755017) (lf 140752253911108) (lf 66527500755017) (lf 66527500755017)) (lf 3211609)) (node (node (lf 11208532131) (lf 9371864822732938641460) (lf 11208532131) (lf 11208532131)) (node (lf 6107553867) (lf 140752723689542) (lf 6107553867) (lf 6107553867)) (lf 140753327947952) (lf 94560953008133))) (node (node (node (lf 172037) (lf 1135020364721520718) (lf 172037) (lf 172037)) (node (lf 130304007577765) (lf 9298185946023162839116) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 1153029266679037972) (lf 14698569875) (lf 14698569875)) (lf 14093884496544902398014)) (node (node (lf 9961593089371192508422) (lf 981879282806915100) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9002857884217955877012) (lf 1135030259722158176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709890961569) (lf 140752253665318) (lf 123709890961569) (lf 123709890961569)) (lf 3309873)) (node (node (lf 3825475609) (lf 139646433427484) (lf 3825475609) (lf 3825475609)) (node (lf 97926681079912863791333380) (lf 140752723378208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 892971) (lf 3514795)) (node (node (lf 125906229502117) (lf 1026919679140855860) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249124497688531386380) (lf 17181925470) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2007251) (lf 125353251864604))) (node (node (node (lf 598033) (lf 1008926169741606917) (lf 598033) (lf 598033)) (node (lf 11812552846) (lf 9371954909019137376334) (lf 11812552846) (lf 11812552846)) (node (lf 66526963769429) (lf 990888685379911706) (lf 66526963769429) (lf 66526963769429)) (lf 3383707)) (node (node (lf 5435957261) (lf 1144013269854748700) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 1022401787203895308) (lf 1531963) (lf 1531963)) (node (lf 811043) (lf 140750106329144) (lf 811043) (lf 811043)) (lf 3375425)) (node (node (lf 12550627475) (lf 9371873825534146887724) (lf 12550627475) (lf 12550627475)) (node (lf 15503794375) (lf 1022431476434206768) (lf 15503794375) (lf 15503794375)) (lf 2056363) (lf 3506539)) (node (node (lf 1384489) (lf 8486430117691059191866) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 846773496364531724) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7852564533) (lf 1026915281966759980))) (node (node (node (lf 1646761) (lf 123154362990688) (lf 1646761) (lf 1646761)) (node (lf 1482931) (lf 1026943867054456916) (lf 1482931) (lf 1482931)) (node (lf 121510733373595) (lf 1044938478381236256) (lf 121510733373595) (lf 121510733373595)) (lf 3162391)) (node (node (lf 1812111379) (lf 113255335444508) (lf 1812111379) (lf 1812111379)) (node (lf 139100905971885) (lf 1022431474152505358) (lf 139100905971885) (lf 139100905971885)) (node (lf 8707908163813707907236) (lf 120960776110168) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440973)) (node (node (lf 10738679950) (lf 8486529189186280128556) (lf 10738679950) (lf 10738679950)) (node (lf 7047159881) (lf 127558584074344) (lf 7047159881) (lf 7047159881)) (lf 15906676909) (lf 3187075)) (node (node (lf 12416524453) (lf 8412724206189379584058) (lf 12416524453) (lf 12416524453)) (node (lf 114363102478534) (lf 972854491634925580) (lf 114363102478534) (lf 114363102478534)) (lf 13872496542763149099064) (lf 927843786745823290)))) (node (node (node (node (lf 1138823) (lf 1026932874152804428) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 1008918473160163404) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432081) (lf 1153011674492731412) (lf 14027432081) (lf 14027432081)) (lf 139104664527037)) (node (node (lf 80999653353768227677749252) (lf 138546787581957) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103916265447573) (lf 9371972930014716657754) (lf 103916265447573) (lf 103916265447573)) (node (lf 1576329145255452750) (lf 990893084097576996) (lf 1576329145255452750) (lf 1576329145255452750)) (lf 3260709)) (node (node (lf 98966248267908) (lf 1035951066443415580) (lf 98966248267908) (lf 98966248267908)) (node (lf 13624713411) (lf 138003474497562) (lf 13624713411) (lf 13624713411)) (node (lf 13282128667113555558440) (lf 140751447769168) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391835)) (node (node (lf 55528357437477) (lf 1008905279020630068) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698520779) (lf 1044959922079203408) (lf 14698520779) (lf 14698520779)) (lf 974965) (lf 98965106622492))) (node (node (node (lf 1220741) (lf 1144027564110495822) (lf 1220741) (lf 1220741)) (node (lf 6936768500368374268044) (lf 9371981929517390020684) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308436063486623812) (lf 140752253517844) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2089210)) (node (node (lf 1187983) (lf 1135001672419213340) (lf 1187983) (lf 1187983)) (node (lf 12349489318) (lf 9298194966416557129828) (lf 12349489318) (lf 12349489318)) (node (lf 141302345441489) (lf 936852088397889584) (lf 141302345441489) (lf 141302345441489)) (lf 3506485)) (node (node (lf 14563877013) (lf 9371756731943835041836) (lf 14563877013) (lf 14563877013)) (node (lf 125907840344261) (lf 1022424878559035428) (lf 125907840344261) (lf 125907840344261)) (lf 811083) (lf 3457381)) (node (node (lf 8412526040113556504708) (lf 9372080995515052818484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510062301387) (lf 7231790286609372577804) (lf 121510062301387) (lf 121510062301387)) (lf 1859763) (lf 138546786828293))) (node (node (node (lf 1187975) (lf 1026940570734198874) (lf 1187975) (lf 1187975)) (node (lf 3288703017) (lf 1035941172046774350) (lf 3288703017) (lf 3288703017)) (node (lf 12691792317210304249880) (lf 140750106083354) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3260681)) (node (node (lf 9731956877) (lf 981886979388424220) (lf 9731956877) (lf 9731956877)) (node (lf 11585104751532957909018) (lf 1022413881831981068) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859747) (lf 140752253812792) (lf 1859747) (lf 1859747)) (lf 3547567)) (node (node (lf 14698373275) (lf 1135001672419541036) (lf 14698373275) (lf 14698373275)) (node (lf 15503843527) (lf 140752723509296) (lf 15503843527) (lf 15503843527)) (lf 8389501029) (lf 3359091)) (node (node (lf 7046766631) (lf 981886979388637242) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898083468) (lf 120958896668684) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443547829) (lf 1135001673023848492))) (node (node (node (lf 2885787659) (lf 1144037459110920199) (lf 2885787659) (lf 2885787659)) (node (lf 1532083) (lf 125352379449428) (lf 1532083) (lf 1532083)) (node (lf 9224362949183415074970) (lf 990899680899006496) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293463)) (node (node (lf 12013707411) (lf 1035941170838618140) (lf 12013707411) (lf 12013707411)) (node (lf 138551150198956) (lf 124807187431444) (lf 138551150198956) (lf 138551150198956)) (node (lf 65428391796839) (lf 17181671612) (lf 65428391796839) (lf 65428391796839)) (lf 3490127)) (node (node (lf 2214830105) (lf 1035922480349102124) (lf 2214830105) (lf 2214830105)) (node (lf 15638012103) (lf 15235514430) (lf 15638012103) (lf 15638012103)) (lf 8523735143) (lf 3416479)) (node (node (lf 15637881001) (lf 9371954898024021098554) (lf 15637881001) (lf 15637881001)) (node (lf 113813011087502) (lf 140746884366348) (lf 113813011087502) (lf 113813011087502)) (lf 1007675) (lf 1008908580172857402))))) (node (node (node (node (node (lf 90119) (lf 1035930177937129530) (lf 90119) (lf 90119)) (node (lf 10994520700901422022666) (lf 1035930176930496570) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 101553310987325458780586000) (lf 140752253468686) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2072701)) (node (node (lf 13624254603) (lf 125353386246244) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 1144040757645852756) (lf 1482805) (lf 1482805)) (node (lf 139103322218701) (lf 990906277968871456) (lf 139103322218701) (lf 139103322218701)) (lf 3375389)) (node (node (lf 46731190509587) (lf 123151745450012) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228325409) (lf 140754333892628) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563297027211302) (lf 140750642249790) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375445)) (node (node (lf 10625756950164750401552) (lf 9372080991117006307372) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15638077641) (lf 1022431477776384068) (lf 15638077641) (lf 15638077641)) (lf 17248919729) (lf 3359103))) (node (node (node (lf 1597579) (lf 1144026463994478599) (lf 1597579) (lf 1597579)) (node (lf 11068532857727317475340) (lf 981896877006602316) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107603027) (lf 936852086518841364) (lf 6107603027) (lf 6107603027)) (lf 9445872513900345000124)) (node (node (lf 774698310208405636) (lf 139647037456504) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915996881045) (lf 1144034160576233562) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287299617) (lf 990899681167441956) (lf 53332287299617) (lf 53332287299617)) (lf 3260711)) (node (node (lf 1253401) (lf 125352379449372) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 1022424878290599968) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 140753058463838) (lf 15638241481) (lf 15638241481)) (lf 3162463)) (node (node (lf 88255274414891845003001860) (lf 981883682867068980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698504387) (lf 140754334449752) (lf 14698504387) (lf 14698504387)) (lf 974931) (lf 112155286536199))) (node (node (node (lf 319495) (lf 123154362794068) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 1008919572671791182) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14497235142) (lf 14765490198) (lf 14497235142) (lf 14497235142)) (lf 3162371)) (node (node (lf 1187857) (lf 98961684070428) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 1135033558257041510) (lf 8120639541) (lf 8120639541)) (node (lf 1013430876934635680) (lf 140750106263600) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3391803)) (node (node (lf 1269787) (lf 9371783753541599313964) (lf 1269787) (lf 1269787)) (node (lf 1026932878649892996) (lf 124809335062566) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1941731) (lf 3424615)) (node (node (lf 11342766243) (lf 8412634134196832010298) (lf 11342766243) (lf 11342766243)) (node (lf 121510062301381) (lf 882782497342144524) (lf 121510062301381) (lf 121510062301381)) (lf 8121131109) (lf 139646432673799))) (node (node (node (lf 1384581) (lf 1135026961791287386) (lf 1384581) (lf 1384581)) (node (lf 1450129) (lf 9372081009808703979598) (lf 1450129) (lf 1450129)) (node (lf 1794139) (lf 846768000148488224) (lf 1794139) (lf 1794139)) (lf 3260685)) (node (node (lf 11879456909) (lf 1135009369000722460) (lf 11879456909) (lf 11879456909)) (node (lf 1126003273486450858) (lf 124809334849548) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 107598678076773038304280612) (lf 127555966140478) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260741)) (node (node (lf 18143888187405) (lf 981879284820557868) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973286983) (lf 15235252286) (lf 5973286983) (lf 5973286983)) (lf 7315497005) (lf 3252619)) (node (node (lf 7046832169) (lf 1144016568389894202) (lf 7046832169) (lf 7046832169)) (node (lf 52232238784527) (lf 882782499087351820) (lf 52232238784527) (lf 52232238784527)) (lf 66528440295481) (lf 981883683739484212)))) (node (node (node (node (lf 286739) (lf 1135009369739460666) (lf 286739) (lf 286739)) (node (lf 11611234443) (lf 1144016568390189114) (lf 11611234443) (lf 11611234443)) (node (lf 12396644407632368042000) (lf 1153006176934510612) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 208915598884972)) (node (node (lf 13624369291) (lf 1144039658738401380) (lf 13624369291) (lf 13624369291)) (node (lf 11363716797751741530132) (lf 8412724223781565628506) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 138553297944780) (lf 120957017243680) (lf 138553297944780) (lf 138553297944780)) (lf 3211553)) (node (node (lf 46732801187861) (lf 139646433132572) (lf 46732801187861) (lf 46732801187861)) (node (lf 175926021652512) (lf 124807723646998) (lf 175926021652512) (lf 175926021652512)) (node (lf 127008761233574) (lf 990910678431367236) (lf 127008761233574) (lf 127008761233574)) (lf 3490133)) (node (node (lf 2617548835) (lf 8043699249423435006004) (lf 2617548835) (lf 2617548835)) (node (lf 5167996995) (lf 1044959921273897028) (lf 5167996995) (lf 5167996995)) (lf 15638077617) (lf 3473791))) (node (node (node (lf 7158066364012550996100) (lf 1026933973664432206) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1008918474770874444) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 7969876226739257507860) (lf 1728707) (lf 1728707)) (lf 69826438225983)) (node (node (lf 918828891648401540) (lf 1144052852877934716) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857885867424759972) (lf 9371972933313251541088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1585320401054597152) (lf 846773498109362214) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440941)) (node (node (lf 5972893719) (lf 1135033558256893980) (lf 5972893719) (lf 5972893719)) (node (lf 55531042054213) (lf 138003474546720) (lf 55531042054213) (lf 55531042054213)) (lf 893027) (lf 3375457)) (node (node (lf 125906229436579) (lf 1008905280631341108) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388872717) (lf 17181728988) (lf 44535388872717) (lf 44535388872717)) (lf 111830139851395718072385586) (lf 5637373959))) (node (node (node (lf 1630343) (lf 138547391594580) (lf 1630343) (lf 1630343)) (node (lf 11476983951) (lf 8412724217184495861838) (lf 11476983951) (lf 11476983951)) (node (lf 1720518) (lf 990879889286758426) (lf 1720518) (lf 1720518)) (lf 3449251)) (node (node (lf 5435957263) (lf 1035926877187244060) (lf 5435957263) (lf 5435957263)) (node (lf 12416622761) (lf 1022395190134030348) (lf 12416622761) (lf 12416622761)) (node (lf 827491) (lf 936852088934760504) (lf 827491) (lf 827491)) (lf 3522875)) (node (node (lf 50031738707979) (lf 918828890037256236) (lf 50031738707979) (lf 50031738707979)) (node (lf 12027736542807803314182) (lf 124807187660848) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1859787) (lf 3391851)) (node (node (lf 15503515811) (lf 9371864826031473524794) (lf 15503515811) (lf 15503515811)) (node (lf 121509793800333) (lf 846764700271378444) (lf 121509793800333) (lf 121509793800333)) (lf 8389566549) (lf 927836090164428844))) (node (node (node (lf 1646737) (lf 1035951068523839584) (lf 1646737) (lf 1646737)) (node (lf 3959857203) (lf 119854821228628) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388194831515674) (lf 936852087324147744) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178773)) (node (node (lf 14027202705) (lf 112158239719452) (lf 14027202705) (lf 14027202705)) (node (lf 103916399665325) (lf 1022413881966198798) (lf 103916399665325) (lf 103916399665325)) (node (lf 134705543946405) (lf 140750643232836) (lf 134705543946405) (lf 134705543946405)) (lf 3260743)) (node (node (lf 10805797007) (lf 1008900882584829996) (lf 10805797007) (lf 10805797007)) (node (lf 7047028805) (lf 15235514556) (lf 7047028805) (lf 7047028805)) (lf 1941677) (lf 3449251)) (node (node (lf 12416524455) (lf 981886981401952314) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300615) (lf 7969930265536739541004) (lf 114912858300615) (lf 114912858300615)) (lf 13872496543863466164280) (lf 1135006071070359604)))) (node (node (node (node (lf 1138821) (lf 981896877879017548) (lf 1138821) (lf 1138821)) (node (lf 12550758563) (lf 9298086866831360507980) (lf 12550758563) (lf 12550758563)) (node (lf 14027448465) (lf 6789140490831622602772) (lf 14027448465) (lf 14027448465)) (lf 141304224719037)) (node (node (lf 42333143965709) (lf 1144040757645852677) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915996995749) (lf 8486529214475047567450) (lf 103915996995749) (lf 103915996995749)) (node (lf 69825498701903) (lf 1153049058693939232) (lf 69825498701903) (lf 69825498701903)) (lf 3424547)) (node (node (lf 810731505810817156) (lf 1135026961187029020) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4765294659) (lf 124807187480602) (lf 4765294659) (lf 4765294659)) (node (lf 66527500754985) (lf 140750642462788) (lf 66527500754985) (lf 66527500754985)) (lf 3277145)) (node (node (lf 12013838499) (lf 8265069185507607035956) (lf 12013838499) (lf 12013838499)) (node (lf 6107521035) (lf 1022435876628267088) (lf 6107521035) (lf 6107521035)) (lf 129757943038128) (lf 94566925828124))) (node (node (node (lf 303109) (lf 1135020364117164039) (lf 303109) (lf 303109)) (node (lf 103915728511117) (lf 9371972922318135263308) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972369477) (lf 990910675210141716) (lf 48933972369477) (lf 48933972369477)) (lf 14093884496544365527102)) (node (node (lf 1216014781417381894) (lf 1008900880973791260) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 9002857885867424645268) (lf 1144037459111116896) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 141302345474257) (lf 846777896827027504) (lf 141302345474257) (lf 141302345474257)) (lf 3375413)) (node (node (lf 5972959257) (lf 1144052852273938460) (lf 5972959257) (lf 5972959257)) (node (lf 97926681115941660810297348) (lf 140754333990944) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 909411) (lf 3375461)) (node (node (lf 6641602578041397330052) (lf 9371972909123995729972) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124496039062568972) (lf 140753059471464) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2007219) (lf 126452763508764))) (node (node (node (lf 335897) (lf 1008926172224684122) (lf 335897) (lf 335897)) (node (lf 11812520078) (lf 8486529207877977800782) (lf 11812520078) (lf 11812520078)) (node (lf 66526426865737) (lf 846777895350632474) (lf 66526426865737) (lf 66526426865737)) (lf 3178761)) (node (node (lf 3288604689) (lf 918836583665713180) (lf 3288604689) (lf 3288604689)) (node (lf 34638576115739) (lf 1022405085738827788) (lf 34638576115739) (lf 34638576115739)) (node (lf 1876195) (lf 1153029269094957112) (lf 1876195) (lf 1876195)) (lf 3408193)) (node (node (lf 14698111123) (lf 981879282807242796) (lf 14698111123) (lf 14698111123)) (node (lf 13893165251) (lf 124809335144496) (lf 13893165251) (lf 13893165251)) (lf 1663147) (lf 3539307)) (node (node (lf 2751782949) (lf 927843785873408058) (lf 2751782949) (lf 2751782949)) (node (lf 8707800064226900869260) (lf 990888684440387596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7852433461) (lf 1026915282100977708))) (node (node (node (lf 7379454317793767374980) (lf 1135030260326170720) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550840499) (lf 1035951066443415636) (lf 12550840499) (lf 12550840499)) (node (lf 1126020867820241098) (lf 140750106132512) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3211543)) (node (node (lf 1812127763) (lf 981897974504865820) (lf 1812127763) (lf 1812127763)) (node (lf 103916332548268) (lf 124809334865934) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003056068993060733092) (lf 140751985410136) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457357)) (node (node (lf 1310862) (lf 1026915281094344748) (lf 1310862) (lf 1310862)) (node (lf 13490512069) (lf 17181728956) (lf 13490512069) (lf 13490512069)) (lf 16980484301) (lf 3219847)) (node (node (lf 15637749925) (lf 8486511182484352008250) (lf 15637749925) (lf 15637749925)) (node (lf 936862535504150670) (lf 120955675066380) (lf 936862535504150670) (lf 936862535504150670)) (lf 1024123) (lf 102263507550266)))) (node (node (node (node (lf 1204359) (lf 1035940073407561804) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 1135019264605585484) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 6789194534027151147028) (lf 15101206729) (lf 15101206729)) (lf 139104664395965)) (node (node (lf 81000833945388945089052676) (lf 138547391594616) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702859493557) (lf 1035947769116541018) (lf 134702859493557) (lf 134702859493557)) (node (lf 1843297) (lf 1153022670682914852) (lf 1843297) (lf 1843297)) (lf 3309861)) (node (node (lf 1252013892092182534) (lf 123153356161052) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 14161584323) (lf 140752723329050) (lf 14161584323) (lf 14161584323)) (node (lf 13282196222757367775272) (lf 140752254074968) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3440987)) (node (node (lf 55528894308389) (lf 1026919677798547508) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758980235) (lf 140752723771472) (lf 13758980235) (lf 13758980235)) (lf 958547) (lf 102263507337244))) (node (node (node (lf 1351813) (lf 119855693643860) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486564) (lf 1135019264605880396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544308436063486623764) (lf 140747421237268) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17249067261)) (node (node (lf 13892722831) (lf 1144008871808172060) (lf 13892722831) (lf 13892722831)) (node (lf 1507494) (lf 9371981942711529554020) (lf 1507494) (lf 1507494)) (node (lf 123709622460577) (lf 972880885416919088) (lf 123709622460577) (lf 123709622460577)) (lf 3522869)) (node (node (lf 12416458905) (lf 8043618180232095678508) (lf 12416458905) (lf 12416458905)) (node (lf 918844288368394372) (lf 1022431475628900388) (lf 918844288368394372) (lf 918844288368394372)) (lf 811051) (lf 3506533)) (node (node (lf 1368103) (lf 7600977394952135344186) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 7969660049559096819724) (lf 114912724082829) (lf 114912724082829)) (lf 1728691) (lf 138547391594524))) (node (node (node (lf 1253511) (lf 1026940570868416602) (lf 1253511) (lf 1253511)) (node (lf 3288702993) (lf 9298194954321929224270) (lf 3288702993) (lf 3288702993)) (node (lf 12691900407449987383320) (lf 990899680496353306) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3293449)) (node (node (lf 10805715087) (lf 1008908577555300380) (lf 10805715087) (lf 10805715087)) (node (lf 11585104751532957843482) (lf 124807187365900) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876069) (lf 140749837156408) (lf 1876069) (lf 1876069)) (lf 3424579)) (node (node (lf 981886983751221386) (lf 1144008871808499756) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8486430125394151096454) (lf 124807187726392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315693645) (lf 3391859)) (node (node (lf 3288670245) (lf 1008908577555513402) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 140750105968652) (lf 1695823) (lf 1695823)) (lf 8523817079) (lf 1144008872278605868))) (node (node (node (lf 1812062219) (lf 1144037459715145824) (lf 1812062219) (lf 1812062219)) (node (lf 1466531) (lf 1135032458745249876) (lf 1466531) (lf 1466531)) (node (lf 1126020317460381850) (lf 8560172043696106668064) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326231)) (node (node (lf 14161191059) (lf 113257751363612) (lf 14161191059) (lf 14161191059)) (node (lf 138551150149804) (lf 1022424877485293588) (lf 138551150149804) (lf 138551150149804)) (node (lf 65427989127207) (lf 17181409374) (lf 65427989127207) (lf 65427989127207)) (lf 3178833)) (node (node (lf 2214830097) (lf 9298194935630231552044) (lf 2214830097) (lf 2214830097)) (node (lf 14027399365) (lf 127558583386174) (lf 14027399365) (lf 14027399365)) (lf 7449927759) (lf 3441021)) (node (node (lf 1400875) (lf 8486529196882861523002) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 846773496498749454) (lf 1712209) (lf 1712209)) (lf 2072827) (lf 1026922978548154426))))))
set_option maxRecDepth 524288 in
private def p25650 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1e020834685cf181417342eb8c0a0baa6a4c5f71a9113d626b84f489f3135c27c462b8bfe18aa314c5ff0c5118962ff86248c4717fc3114e558bee395271fc56f1c7d37f63018dfc8c8f191c00a408b81161562734c05b022219c432c4e678aa2086410b85c11ccb10bc218802e9cc731dc66a830b198d39862be85049cbf0fbc190c32106bd397612482b89cb7012c02682529cb315840d082229caf09f41604e558bf617e45544e53809e113263cc4dd0aa206ec1204c2d97c230b40b38c789ca305040c6432586f60e041924bcb82c2059c5e54e4f87320fe2722cc3b02ce2fda62fc3311862317c0b28be48d9f1b3c36e8e448d8b17dc3624e019a5a1cda3bdce010ef51e1e2fb87868c2317342ae85f70c2139362e6855d0c1717dc3054e4b8d761ac63ad86b09c933294615828b19a9368601d804108360f726bdc3951a5d18362fb860c97a705945e94c51982a2f4c0b28c50989b10542cc47878c1636843c346fb8eb61bea5e4cbc9179e05946264bc982c2059c5e446c59af61b12222c4450b81391e137828c9c8b1e4c6ec4e43851a1cf639e875b0d75390617e82b49c7f00ec01f82631c7b08241204e3b8e761dbc3574e3985f609126a6cd4d0b5d38de20a85928e371c6c3c4872f095138d63ad873c9c6715f4281465b8ece196c02d4e31881a385670a805a9c5f1cec3b7877e9c4f1c4c33ac7750ce9387e09f8e1e8ebf1df43af85ae9b2f061c71386788ce31ddc338412181e60482331cd970cc538b621080769c5701341604e298baa1d863b787610b5d19a63ba86689c4f1d9c3484e2581c235f2711c7770cc538860a08e1f81d601da70ec6630eee19da70dc3270879217e42f885d00ed386625c818c8cbb016c32e87169c2f016c2078e158cb61d9c380469b8ece1a6a709c14300ed384611b82fc9c1f080c16f4e0d84c609526bbcd2f0b9e35da705c2df1c0e11c2704c18118e518ee300863a9c0f1b3c36e87249ad335a438d46378bf6125431b46fd8e6a1bf2702c6dd0d9d1d263ad87488c6f0c0431b47878f0e1b14319c5f90c6616a416d4e039ad61de2700c77d0e6137fe2f1857d0c6137f62a785bb08f937ee0fc82d29bf30cc41db4df7870601da340c7750d0137d632e805a8d871cac3614df38a1214aa6f8c56d0b251d4e3a985448c4f120c31385b508ed37be30285bf05060a146e4847e8c9b19343bd4ded84fa0aea6f5c2131ba537a60a382e89bcf084c2ac4de59b8a15626f1c0c507f137863c4871a9af317e431b473386ba34a238ec5810c6d19562fb87870f16195432687790e3a35e2328c6510e6534e63028d389bbf060425642e98c0a09f41744ddd8c0a18f26edc60502ba34d21d0c3a5074200ba304c5f90c1236bc6ecc5f90bc615f4319450789a2141a6c3c3991b0d375e2b186138b9e184a6eac63f0c751d3632a874d0a891c8e32887229ba709f40a382ed8c0a0bb26e8c5631b9f12642fc8dcd0c121de432a871b0f0e354a6e6c499072a16042fc859d0b3e18c46b384689b971df438e4dc9874e00ba6e3c20d1a8d37161cf839b005d370e3188d679ace1c726e0c091048136fe3a3878c9b7b136c26e802e9b77181413e82ec8def1d6c37b4db9890e15dc3144d878af6361a6dbc5f90c6536d626b85d90ae213ca6d9c0c51b63084c12a4daf9b421e1a6d6c5bf089d1d1e3b787469b571514390875b0ea536a6216844e8c6317e43184da78e361e243794da582860b4a6d1c71b1b431e243bc465d8eb219726cfc2810575367618d835e856f00fc0f5819503750ab615685b7056d366e075818c814f00ec11b80a69b3319c46cbc7770d1d365621684789b2703fc07e85c09b2309dc1734d8f815e029c2b68d8d810e362e10a85589b1309d415d4c85807a04ec03b4c7f832a06e263dcc7b190a0d8c63f4c7b86d20dbc63d4d878c0a08342ac423b82860e246c240ab807608ec1e680aa9b0b01340f78076822f03ec08b4d838c06001c0548d81841215ec6bfc39d0ab135f6027837d00ed1bae00380a90af608fa003c03b014d000600680070002016c1a586570eea1baa6bdc6550c231de43084d7988d611b42cf8d778a661842327c1a10c9d35d62ff85710bb218926b9c7790caa1b143ae82db0a7e16ba6b8c52f0a6a16bc16d8d4d8ec21dbc36446f58c063532327c3310ba6026c26784e90e76193c35786f51a8635be2a183b68eab1be42a286510ea935b60ab815b005d34de21686031a6e11fc1d3835e9ad71e243624d698f121cba6b3c64d0f15359606281789a5734ac23f4d6385fa33a26afc60302ba357a6aec6051ab9350e2b38d429a83133c2ea85611a8135863028d5f84fa357610982ec9ab709dc15a44f189ae13c26acc6790ece19aa6abc19b04b6088a6aac603073a11f26a9c5f90b020e5431885a708d11b6e2ff8577073a18ac2da847c8ca7194c36d4d519a5a1cba307c60f0a6a0b6a6a7c603085a35361d184769a97180c69b4d498ba215943054d478c0a09f41734d458f161b1e3be86c69a87026c1134d3984fa34e26a0c1a109d134fe20084a89a7b17e438d871d0caa19343bc878b0c1214b43184d3b8c0a34e610982e69a6f0e8c69ac42d08fd1d3e2a2878b0efa1d3a699c5c50ac6182a698c5cb058e17c2697c5fb084e11a2696c7890f0d34ae2198435005d34a626c81d30a1d) (q (ReplayFast.packedGroup 6 0x3cb60428f2b81d202a2794c3a308fd3c9e0fa81b89e4b04ac78c80f71e47102c3354df7808237da008cdf500b619ec378811f00220d2a4d0c5d30baa171c4d04f218a5a36da78fc5a905b53c7607b811e9e3704ec14e82d29e3301fc05a440b8cf2047a202c40500aa102a78bc69f0cb13c5655b8513155d3c4e036806b05a51b4e369867e9e2339942244e858ba23a12787c5bf08913c36395878c9e17063c0d14f09846606e2783c5cd0c113c16020803b07ad3c0e6bc8d5109593c06302827d0b813bfe09e811c9dfb36bc3064efb81ca02ba77cc1d10a1d3bde33886769deb043c1474ef385860c3a778c5c50c193bbe2e78e609ddb157c75f4eeb84de0b72774c391076d3b9e08784408d0f37843434ee58bbe18d2771ce6705cd3b860e982c09dbf169c29c84689dbb0d742854edb834217542734ed9884e177c7464ed78b5218e276ac5cf0c193b4e2ed86249da30b0c15d4ecf8bc21d82766c1cd1b893b2e10482429d93082412a4ec78bba1702762c2090ab13b0e0d0828c86770cec1eb4ec1884e11aa75fc33109d13af60da82b49d7709dc7338d909d730e842ac4e6f8bba39ba75bc60b1b5e18d275ac41107323a52759c5dd09e13ac629e84689d5f06d42794ead8e5617c2755c0751d5301c42324ea781ca0f5a1acc359005d3a960da857509f13a8e13782e09d431cac3644e9f88a20b0c2f84e9d84ee170270ac37303d2102670a84089a7b177c2e28d3c9d3717343054e99841a364274bc4271d1934ae1ce8d2a9d2b0d741fa47318e6212aa749c31f067d34f669e84690a6614e43058daf0c613a362e7875d1a7a11a43c58e8c849f093c2ac4e918dba1c02398c7310e5e1934696860b0a5a18c2747cd2d08d23a3629c86309d1738d42724e898e4611aa28ec6590dca1472743cdaf0c153a1608784410c161c3c3c14e038c16380c16e4e83866210f41d886f70e19383e2438e0e8177085405d8254987f10ec61f4e818ae217643114e7f8bda39f63818768867b15cc19e84f09cf70b0c1574e1f8ae2387a3bec3310ef939e6326876a9cef050c2324e758b8e144c2f74e738e561c7a738c5130edf157c3b7477d8efa1d9a737c1b5055d39b63c58dcb0ecd39862b2860a8ebb372c326875c9c67047c33a864a9c3f17642784e0f8aee188a705c54b0c4535a66b484aa9bab13946c7c43d1b071c3c39f4d778916188a6b8c5630c15354e1d1848308ed31e61ca8c791a5d34de1c884689a57120423b4c798e421bec1f64789872a11a23bec43d0e161c7a3bbc5c908aa17b23bac42d08ed1dbe19884e48edb191c3254767872234ba3b2c5fd1c15183e2fb860e8ec7135c63c475d8bee35da3adc03b1b1d1d663018d2a8eaf00ec6c146eb80761baa298c5311ae1189e30186268ea7013c69b47518932354a3a5c4d11cc1048602281208e871344719473b83f2387a39cc5fd1c1d18063008dd485bf17f416f44e5899e1392088c0350221140e2688502834b00dc0d241a7806e069a0d1c03703450cd601c8334866700e4199433780720cda050c03301410276019809c813f00cc04f4125808a0492091c0450245047e022811e822b00d408a40b3808602ca05ac043016902e602180b8816f010c05b41c3808e070a0e0c04703810ce601c8338835300dc0d441c5808e0712089c03502250d36024834c869f01241a7434b80920d2a1a8c04906a118d62fc86348a0b134428247098efa1c2239ac77d0e711a5e3c486968cbf1e2432f47038f121d0a00ac75900291b9e3ac86e68d4f1d64353469d8eb21a72333c7590ccd19b63ac866c8ddf1d6438146ed8eb21bba324c7670c911a963b386a48cf31d9c33c46dd8ece1bb235fc6dd0d7d1ace36e86b28d171b7434546618e6a1982387c7350e1d1be639a86f88d131cd4344472d8eb61d4a18cc76f0631064e3b781928e571dbc3b646b98ede1ae2385c76f0e151c9e3b7873a8da71b4c39646e98da61ba238cc6d30e311c1636987048de31b4c37846e58e561d2a368c72b0da11ad639586b48d531cac354469f8e561a7a370c7770dc9081e3ba82068c8f1dd432346df8eea1c9a351c7750d4516be3b285ae8d571d8c2d746978eba16ba2a2c7570a891a563a8854486331b7c18c46618dc20c62103c6ab040d064e34b81928cbf1a540c9405b8cc2016a32cc65f00b5195e32c805a8c97195c02d40158c960052324c649002939ae198855f0ba60edc0488245033613a238ec5f90e390b6e2fe82da85bb17f416e42e18bfa0b82699c5f71a6518e62fc863888db17ec23644718bf611c2234c5fb08d111ae2fd846a88df17ec23744e7899e139a274c4cf09d1193e2b3864e8643013c1904e5f809e397a192c4db0649393e2098e4e9b4315b46d04e0d84123832053c0e7014d36760278d9c9b7317fc6dc4d358c0634d26cac6031b2936463028d9098ff07ac63f4117807a045a055c0e901550d7e027835e8c7b180431e41b9807e06e223dc60308f511e6301847888ff180c23f44778c0611da23ec60308f91b6e24286da815b00ec05640a9807602a20ccc4dd0331046e01e811a823300f408c450f89b2143a057c03b015d047601e811c89e7135c27944f789ae13da286c4d90a19142e26c850a836f00fc0db41bb807e06ea0dec03f03790d060208340867f010419f434580820d121a1c0410685) (ReplayFast.packedGroup 6 0xb4a5bec2f50aa215e45be8fdf1fca402613182409fcb135c26e8fe49fe316cc2bc90090c453f7e7e887631fbe402c5be817b05ea3fc430c826316b9402e26b84d9123a144c48d4ff182f63fc48104fdf9fbe409a5becfdf0ec63f4417982f50af208dc8138b7d0c3216525bec4d70b66188c5be851313ea3fbe31f8f1506023fba5bec4d913ee18fc5be8ab29feb35ac35b4ff38c323fd27efc7631fa20bd42a784d709b215e47ef852b00e60e1c1c182d31fe618642cc823707ae402c80d8990a0172e7c5c883af15d53fce2d986230b1a3fca7efcfdf0c32402a7efc1fb03fa3fca754c02301511d8e26b84d91fbe40641c287631d5214aa814c8cf0a262332812c12b023d3fe6373867a8ec73f7c80c8385204a0bd426b84dd0af2119477f8071028606ec3b18619166a135c2ca823716c62c145a2900915d60a2c0b388cc8ec70bd426b84dd1fbe40641c2846500e206ec0a190250b6615e431184db09ae0d0c2a787631ff20f6a3b1c7630aa2108c2c883df048202a40418081165a2d5c58d8b1115ee035c7925027975618645db50258af20bd47ef87632047394480cc5bb08913f7e7e882f509ae13642bc90191fc6400c7ef8e51031a01cc038852b2046186480f5023975640865d085eb16c1407e5db8ba50bd62d8a80dc2c716c540662bc90192036135c26c85930b3209a41c4852aa03740642bc8619203640761318596924b060449240bf817e0fe280dc4d709b216341c4852b03fa3fd280cd00d0c32405e59690159732129c5d0501385c2150c237501189ae13740fb81ba9bab157c1988dd4a01f2e4421d8ba4a00f09ac2cc500189ae136c1a1476380c601b407480ef0ec51b961c4900c8cb31b9432c479d83022cd23cdc79b0f3a01da7e8d0010c323f4426b8579200e249c26b84d92012402c295806f00e60e241c3818d201b2e945cf84a71669402e036807104d207f40c68b5ca013135c26d85930b2a2edc1188b4509c62e441e3837f0681401e2bc82f51fa2400430c8181200e2cd2800cfd105e60bd42d985790c4618fc800893511ca2df61808b7ca003401c8004fe1807a3f82803cfe3200b16f415d500380c601940c6500183022cb27ffc13b02393ff63c586c705b93fee573816716013fe611b8ff49fef135c26d838106853fd65968ff396c20c2c5ab4ff1965a2b9c0b381631602045c58d4fe39fc604fc031818c9fdf153c2dd84d709b227d44d5891b155637643c586c71dd6051c0a5847d151d3fb607484229fd7056c0ab8dbc9fd316ec7f3c04f089d3f960fa81ba96bb2cd45b1830b16b93f8e7ef8f629fc303ec0418dbc9fbf01b407580e50ec53f76036818c9fb71c9470282dc9fa30bcc4fc891f05ea26bc26c8ab10a9e16ec7eb8601156e3f4430c8dd908ee1e2c54986c702963baa7e8c4d90aa2135c26d85791fb23f6c7e8837d0a560d7c134859907e6094a7edc5bb089d3f6613185949faf0c0431e8ab69fab17643154eaf8bba3aba6f9c37d1be5197632e845c9fa307c47e84fd38aea13c27e8c37d0a5537ce0f88df29f9f0c6c1a14fcd89de0d0a7e5c3a307f11a3e347867102213f260ca81b69f8f039c0034fc58506085c1734fc389f207dc2784fc18af6091208bc13d022d3efe07380ef07ad3a9e0768ea69efb11542ef8f7d09553eee02581789bdf05746f78fba9f7b05741ce848108f53eee0ae8fbb05d937be2df8dee9f77155c10b82190eb13ee60758e509d5b3ab43c64fb786623e2a7dac1fd1f6704fc1694e8d884e12647464e958732104c74a4e7b8a2639ea7d8c56b05e23b4a7d7c7690be13eb618385f09f57190431d4fa98ada106c2c94fa78c16368c3c44fa58c32322a6f7c47f075237ba743ce871b6d3e8e1ae84469a43376c0ae855705d930fe68b8c3f1a413e866968dfe9f3f38143c98db69f3b0e7469a4f7f8ac20b1c0d08f7e9f3709ec6c982b49f3336dc29d82da88731ae43958761051e10e42f84f97858e391a16cc53f05b21d7a7cac18908c613327c9c5eb08793e467868db69d273a4c19f831b088d3e3e71a87209f1b3e241db4f8b89ca0ec47c4c6f90e7d3e1e1c183469f0b190c7074f8384060b6a73dc78f0f1a38d439584e70bde066c73d4f8184ee356c157813b02313dfe27385ef0e6b1cd43b54e8b9d161dc27becd510c613abe2ba8eae9d77181475d4f7b8052008c7884f7987323d7a1eec43b07ab03cc08a43d187ba152c1ea43c587a20f142ac4f77827204627bac03301aa192a7b9c13f01be37da7b8c16702253db61c4852b1eda13e27b7c19f066d3db62b4852a9ed712cc25885989ed3177427c4f678de219fa35ac43b062e0cca130c6590d6a09827b2c4a71a41003e08f800f03813d8e09f818c9ec301bc0c64f5f8af63b127aec6d5061d36b66d682c09eb7074c2864f598a96155c11f4f578af2176c31543cd877e0f342ac4f5582660482028c05100a617ac16648299052126441f4f53820217027a8c2750b81065e0cb81ba9e9f03ec08c4f4d89da0d0a7a5c3c7067d3d26290835e9e8f020c0544f4582263d0e3378f418cea048279fc1a703861a8c34c4f3d8cea047a79dc1111def3bdc08f4683850200ba0a9c0f702a6047c33c86829e7313ac1a146339a5a35ac3194f378b7a0af279ac5fd1e661cb4365878f0c653cce2d285ab1e6336dc797cd4505b5))) (q (q (ReplayFast.packedGroup 6 0x1b843388e2309de32640f18cc505023e6c0298cb9062e424402c805707ba10ec7b7405380a600ac5a78b5107060d0c19f84eb075a364c2e08c210206314c66083cf17aa425e0b290829f3713bc64c81e3198a310c02b802b169e2d441438f9b0bba0a9461083dd197242561c18342a1273d3465c50919ffe3082817d091197d13be5a88b4f050210c42e081d5052a310c02b80f11b4a32fc08f802903aa06ec2778cb909be40bc848ccc10cfe1c6433b86e100b2015c8188c2108760ce41d68491093e11727e9c1b71fa606ea847c1870946330a846c3cf0151422e77b83dca11310ec19f8cb8a10f09d4763508586360ddc19f508380f6027a6cbc12b1b2d42060fe80769e8b04a47a24f4381e63d0c08a82871e26398a83fc08101ba02a283ec4c1198d41ee0fe82d2a0f3020c375507781f6410a83ac019003e01da839c017003a01da151cd9302310a5615182950b8141c6035806f08c941be7898e50a0db0c741a0506b8ebe1d142835069879e0cfa833c1fd0a55102e079840aa0cb13b41a0506387ce02d27a6c3831e993f260f58fc8a0c30f8c05a4663806a198a82fc03502660dc433150078ade401a82ec0dd000d416e01d80e500ed0fc61f88558a0b3171430550578602080c3194f5785ea3d5a18fc31f068941562b48e36a0a3092c2ac422986c201bc37186b5075a02a2110c2210a6a08a2826c12b01ee365e6cb811ea08f12ec30c8644a08704f408c503d83ae063c0d340058dda37d4002834a9b33061c6cc8112a06b00e41b68df49e970dfc7a55031854a3ffa817c5db0bb206ea80ec23f048a039c054462b891618aa5afd04316bd2bd60658af4973b04a40904b0d8b7a0b02360d03d171e0dac5ce46639bea19cc08941a98cc6407481a904f206216f42a886630d820bac26d84d70b6606a41a1902f206a40742a78233055e415481c8b5f1dfe2dd458b8b3b16d22db427185eb1402052c69a8a988d83198c2a885790d822c3412281f304852c362bc86630d8201b42d9862b205e3d1c1e58b0d03e6165a586c55104d208fa360cfe909ae15e42d98663203a15442de84dd208e1b0403580e720a11b062bc8663203a411c26d84d70b6618ac0d48343205e40d42a88f1700ee049c3608f47079608cc81f8fe116be2dd457e8b69161a2dac0f4836f008a036481346c1824e15e4331901d09b6135c2d981a9068640bc81a85511e2e16f426e824503760a1c15880fb027a36f40448b5f16ea2da456f8b6d15e20dd40f4803901a217ac02186c09e2f00fc01d8244835340bc81a901d0af216cc331862b0aa216f426b84dd00c201bc039807506c2413482381a91e2e414612281bb1e9e0ac278bc2331fc216f42d982af17472dd45af90431e2d06a6823821b16ea2d7c0f4813520a208cc7a38fe116760f3c1e58ba320862da45b58b0d09c6036402281a8a0a33d3c5cd50478aa216f426b84dd0b66090c11f8fe1208d413681a901d0cc62d7c8268663206a414481c8073203a16cc2de8b1702c62b7c11982af0239414682890558cc640bc81a85790b6618945ba86430b22402c5b584a516e5414e03d809ca0a3198c81a901d209d40be8179034a09f2d7c826c30b169d412e09e8464a09304641584f6180e63d82823c2b1037541160758139031940d61319034a0872bf41458b3a8d8337d436082cca06b15e42d986630c4a18ac2a88243206a2c94820c4bb027203940c6503780e206c408e50358af21544331823f203a16cc2de84d709ba0ac40dd806d00e216cc3128643031a2c92817c5b30af2198c312858d205d407680e84d909ae07f4295838906fa2e5a817cb4f06122d9a814c3cb015140762bc85510cc616cc3158625205e2c9481885790b66198c312862b0c8640d481b901c9e2f135c26c902911a106a678b81a8a07f00e401b8b3ca07b0dcc1b78b86a077144c4d650378aa216441e580e9047e3d1c7f282a1050e40dc81ccafd02c22c5a81bc0e9015202047a3900b0306061457e8b4f162e2bc401a81e701ea010c088866f0ce619a46fa8f1906c20f7c7f650358cc62dd2819c13b1e9d40c62bc86630aa2098c1214ae581a20364572500ba016247a817c13f0976063407580e5048540b60118118974700d401c8afe97372b7c0b38afc972f16ec2234b3185423f92595cb6b094e2db2594cb9716562cc42508b28972f2e8c5cb84a317352e8e25384a5174540ae0a1837b08c9409e6fa80f31fc719ec08f466385ea198c7ef85791fc63f623b1c07300ea0b4a331c7630b6615e43319019098212d43114ff1898612e43114fe38c861d8a5bec13902392aae097811f1c4e1172331c66315562d8a331c7630af23f8c33185b30c86164c31184b1203d198e5be86631fc61d8c26b85790c8616547f88b05046e249c0b38aea8cc72df43b181350c86198a810c0fb0235198e17a8763093e16cc10d8e0f023a046c035802301f602a458f8aeb02c6034403d809d0cc6061a79bc2b71e6d3f8e3b186431fc6135c26c852b03f62d727f1c3870ec63f462bc864304c616623b1c76320092df67f78b34955718645b0476396fa1d8c17a84d709b215e47f18fe516423f7c5998fd11556138c5938fef0b26406e1bf90009fdf18645964fd196fa15e417a8fe31fa23f7c599876305e6135c2898b3513ea18647f74fdf89ae13640fe852b00e6) (ReplayFast.packedGroup 6 0xcc022805301e20ccc65f812f1c650cce66084b52095091e037800102720634123907d197d091e1b0822f197a0004621812f008a014c078811f0cea3dd45ea8cc12082331a117c001027203b470c8cc083870eb42034115a11a3302021c45d1e821c4a000cf9b038604546628c21006a014c078800118d2010c65e80d906e602ac621412180a603c4055c0451c65010e0558cbb06f60454015804307e63d6c1af40439842000463480ab19760dec0e18115198a007c00c8bff024201dc6348bff0196010c6108171028632dc6218101020600ac011822906f600d402980f1169e2d4481285c10cee19ec3388df502220dbc1458cb91f9a3262090cc4300d6032c011822906f603c419990248157310c0118c21000231a40908cbd04520e140e1811501e2007c00c8029169e2d4412380c701a2032c03b8bd5023e2ffc0a18677196e19c408882870516326405581b7045e0fc41c283cd084612f42ca42479842045466283690092070c354422982ce2f5466081bb81d240a2090cc43022a33141b48c21000231a406c8ec68003330c1148cbb1886045466281bb197a0dcc0a081c318420f84000838119720c5c1a586f10cfe0482000c3e1008a014c00f801920b601dc5ea80c701be3dd40008bff0cd24182114cc43008a045466281bb197a0dcc0a081c300a6007c00c837b20b601dc5ea80c701be3dd45ff866900f2418c66141c386c630820ddc3850dc50456610801f04520454098813318d20cdc65f4115845204540dd8c991842007c00c81c3197e0e2419b8c69048e01dc06383330242310a199c6750d1a061c24f8464848f050c6218cb7051603c479d41c384520454610805301e200ac27581130cde19cc35186e7048e0eb41f78cb906da1ad419c83331976137c009837d1be614ac65784fb0385091e6108115048e08a401584eb1d52014c07880c701d2417c65e44eb887632e4660838320d108a6610822906c704a46214229984204545ea8229188603c41b181128453091c08a81bb1932308401a805301e2007c0158229197e04cc21d8cb919820e0c19f83ad078e32f406a83711bea195c32d86731c461c04088809f051601e465b8bff1ee631a4253840e848f01146214229822a06ec64c8c21188604a4078836302220a1c14584eb196d04560dd8c21022a042c12386eb17aa330462182291dee32fc795c4b51e3305042324ef78452011401a8053005610ec8448cb9078e32f406a83711bea19ec7aa46eb8046007c07280a9066e32fc21d8cb907df0f3c660433787123dba123c10b006a014c0788023005631a40b0816718a62f5466083371886011411490691972091c65e836b1bea19ec812424781d20f2c79686ea822b06ec64c8c2100460fbc621824718d205840b38c5317aa330408a8cbf066e3b1c1b8836d197a32e41e38f2a9d8f04a402286a9806a014c77b4337818e03647a383cb1979045609480f1066e3fe40a18677196e19c41458114866f04a483a846509663d0a123cc2107de310c0dd8c991982091c83a86a9066e32fa354c0ed197a031c0948045006a014c07883711bea19cc08a828705163ecc65b4247984206ec6218129193203c409f8cb705160d8c08a423d847a153412343ef988608a61c48cbf02660df465d836101e23cf411441bb8376310a19bc4b508c90cb621d8cbf198212c423241bb9842014c0158129066e32ec1be8d9f197206ec1b58cbd1ff219f4354832d17fe0fcc1af84fb0a120714657432d82520db465f80f106d632f41be86e318d23dc47fc867b0cda19dc02a802300522d3c5a8832d17aa02ac7a483df07de3c642ac8c53045e040c08081b71d8e06e27a4c0191afa0df4014802b08c63d2421181b9045e0f32196c07906593dc61b58cbd0252038c0748bff17aa01e4196867720490cb60b380551c4619c404f832d1ee11b8e0a080ed20e906ee19b8cbb184204a4022803500a61b8c81781ba9def192c33a8ff8837704a4022803500a603c400c8029005635f40a08c691ff219dc33d86711bea3bdc0dd828702fe04427fcc0f1023d3bde0a08c6906fa03640658cbd17fe0fcc7a446e39b3e32e46108cbf1dee422c26f843b025203c47fc86e306713fe601183ad01522f541d78ff8a11704a4022803500a640be07880c71c653bde6cf8cb9184204a4078802903760a1c84546e39e7a1b8a1b1c0f11ded0cde19b83631b3e32e219bcc21025200d419b902f197d42461e58cc0a05f0e24022805301e2007c00c811f0cf637d40638077028231a406c8ff9997a162c6634f4d9ece0d3a6cfc02b1e990cde014802b21263d5433b867102520cdc1ee84df050e06ea114c129008a014c0118387070632f465c8f7504522f52029c0531b3d3e6e0148023003e0064788433788760c5c7aa8ff9066d3dbe0a0905a8d1f08bc1e280a889df13b429540578d1e061a029c023003e00640148b4f16a213bc64c81d703c632bc66280531cca37cc843805709d7050c83d405796a22d3c2778c9903ae32bc14080230052006400f81e3198a014c73285c11be613ac65c85d909be03c46218057205e047a029ccbb09de32640f18cc50502310c02c805703aa03c4011801f003200a40158b4f16a2014c0a183891cca047c2e0867b1e721bb465c8317069e13ec295908720f5014e65d8cbf01e2310c02b811f0cee)) (q (ReplayFast.packedGroup 6 0x3e7e027835b005d3e6e6d5846e9f2f07347324f8183a609427bfc30718d53c9679284769ef7023c04183d89ee7109c2374f71848641fc7644f6f809605da7b6c5fb084e1d7a739c46f1ce617ba7a9c07103de04641594175818a05d20dbc4f91f8606da7a5c56d0732393c1fa8d9d198a0f5a19bc2771aba05640aa8dbd1cae0aec0e6829f1cca0cda7a4c3990ada393c6ce83d89e4f020c0564d5b84ee3d2407d8d5b1e4e0ac27a4c2771f0206e403881f520913d162b785989e8709d40d68f3c9e83074c7ad82b90a220b0c2f74d918426364279ec211039a0662701ce4d0ef235ac69685cd0aba380c16f85a90a7636da79cc25b0b353cce2ae85cd09cd3c863268d2d1e42182a21ac47908f610d4798c3a9005d3cb60e88198886710cc1d384769e4b16ec2ac4f2383423b4c7fa8cae9e170824131856f04a20adc11f4bff8ef214ec5ff4f09885a112277bc2090ade1562771c42d1a55189e314854b0c4d38b620f8e2c9da709bc7c14ecb89a241aa205c1290815000e02280029d8f1814771427b8bf209ea6ccc1311b313aa62ea8f7e9ccf181473343e786e20f9a2a0c0651ef50b662a082d89d4b07f47b645378a6e3cca3bec5d30ef93a7626b90869ceb04bc08f4661898241ba1eec12f07b913562f08e74832713540c9465f89aa197a269c4d30cc10c662698318802307dc008450986fa142272fc38320c938ce1c090689c33075c7854e1383e63c223a5c5e30e951d0e2f187429b3b020482e4d9782723d3a662c3771f9d330e2ee8ea4997f0de472f4cbd86ee367263fc03f18fd1d3e062825884f713443a78dd884f309ec13c4cbb85e6351a65cc6cd196f1c8c2374caf8b963e5a1e1cf5f0786090264cc1bf0571310e1318eca97ff35ac16d4b518a4e0cf2378c63d14f51bae0a5846c8dcf0bd476946e3a10a142a370c2f31b8d1ad6180814b1f3e0b7a354c0c51c9d1a7670382e08d1f1d2428246738a5a14d479845a587121192277c1f91c25001609d8004869703a40574011870613ba002d0310545000e008800500063f8a0eec1b71d6606e20d2c1dd09c6063c0d240b58696003405a408b842a022a284c50906bd101e2cb854b07f10f9e25083e7080d168e2b785968ae7039c0d345458aae0ff227dc0ed031913ae07483cb1e8d0fc618e833e87df03b472843cd811e02342ac4369875a421213cc279005d0d8e1cc856d0ab10d0e2b1839107610cde3028e9c86670e341d8432d89b613642dd8447054b0de41af42478b4a168c2a2422f8ae23f52114ce3509d1069e0418006824315b40fd858f1bee0f4a08ac0f31e89040e1b5831707c20d2a07ecdf50e2e117a03fc33f210a0c741fa40538ad213ca000c0011885007e0818f52802701e400f4001802601fc63480010986331a000c00100a301c47ee401f8192027a009ccbd002604a4610812d196e01fc634801f01e2049200fc00103fa33140fa8c9903de32bc03a802b0cfa1a7c00f8cb909c640f41438b7c803f2df419f8343054a15cc2794013808a0004036805301e2008c015801f184203f407f82470026047c33d86751bea3dd401b8bd5000e40dc64c40138056007c61080fd01fe091c000806d00a603c401180d5019e2f545ff800720fe086c1d6811f0cfa19dc34f86e100a232bc0f581f119323314660908d1972138c19a8013034901460788b5101aa2f545a7801f1842047c33e869f000201b40118007043601c40298cc10d1e326478582870239007e01a80450002014c01581210d3a014400f8df519720dcc66281f103ee07f46578c99196e063c14581a709be4252028c0d517aa048434e807f18d2000403680f10046047c33e86c31982423465c811500a232ba08ac00100da008c003821b169e2d4408a868f19310456000806d00a6008c0c78229034a32dc271811484530a2c785821b000d0146000807503de07ac0f88cb7193233141458051197e3cac66041218cf63fe208ac1fd198901fe022805301e200ac095807f18a6040c08080fb184200d408a8cbd01b2091c719411580fe314c07d8c21025603c40118229204a19dc3388113022a00040388075065901fe0a3807e822b048465c407f82f605ca00fc03906d637d2000c22f18d2000407d8c53022a32f41998cbf003e03a45ea8163066e2ffc62180f1198601fc065812b1e4a054c2498d96866708bc634833717fe032c621812b008a014c078811f0cf640d41998cb8866f045465e80e3066e2f54848907e866f000408a8cbd003e32fc621822f18d204ac07d8c5301a2058c19b908e803f007c00c813d070a01da19bc333197200e40008c43045e31a4095804500a61a44349865b206a0d8465f813d20e90cce08a8cbd024300ac7a58cc0822b08bc6348001188603fc07e805301e2008c015824706662f54090803919720cdc06e8114866f00041178c6901b2310c09580fb18a603c45ff836319763c8c19b4363824200e465c802b06ee0cfc0908039197203c40298001188608bc634802b01fa03fc123833307de2f52090c02b000203f407f8247045e31a406c8c430256048219cc37b00ed0cde03f9060848f0d841b9824719890cce01980d9025602aa123cb4f16a20dac19b422f800203fc07e801f00562d3c5a88139045e32f4123907520b62f54199837306d6331419bccb91e721702199c0c71886) (ReplayFast.packedGroup 6 0x364c08d431d84fe3cf2164c3a308f5088610a8211005d05f61d18de281e3360c27440018c860c740be863d142217f42e480f1215a0b1c13782c90786120449b80011552043c2c68427051e08847ad905a878718f40be80f1216d0b2631e80f1215a0c7420d817d1422127c85a84b3097612041648aa881e30c7431e841b115e22ac0be8a110bfa127c07884b30976120449b8aa9084e052c16483c30b1a098c7ad89871596080c2688503158a3d2c2b08a67072a15fc7cd450384ce09945a88077080b0b440bb824d057d0f0e49b82751552052c213856d0b92165c28882bb05860b441e182fd21390b2649b814b084e15b445488ad075a172412d85970a220b2418483050786261c17e825f04ba31c4637845708b2385a1e1c2091c1a3e040628acb14ce17841ca8e72859315b412d85970a220b24101850281e30c7431e856d083605f450880f10b1a098c17e82670786180c1ce83d90ae637f43ad43c384ce09d449b856d115e22ac554814b19f62dbc5b88c5b040a1d6c7bd815f158a00a407d8b5120c21cec832410b8a7211ba078c63d0d1e0c740be8a1101e20bf466040f1926e15b420d83ad093e3b8c554842702962d646658c551ef6057c07880fb18463114085811f0cf61bbc202839508de1c7c3958209078609547c08ac5199205bc5658f7f09a92d462ee8b508d1f0c7431e856d083622bc0be8a1104b61a3c2cb82fd21820c241828c7319a204fc0c582cf1bee424a860c9370a22261c101841b0a063b8c55445038296140a3a2c43b1915140e21382df21461b343a28502a17f1584272468f84b615b420d85c9043624dc7718aa90412165c28882c9060a3e047068251159606fc06285e114ce17bc2bf868f0ee10b262b6825b0b2e14440a58427115222b4851874505921b34281c72308de0e2c29c839514ce3a541fa8acb0692178428142c9884e052c851876b0b920b7416f85a90a8617bc2f6846f05920b2c18584570e4a098434580d302d50c76321831c9deb0b1c77a50bd840641a404d8739061205aa000c2fb126e0004087811b18410c7618e848f1f1312cc7844b1d9f123ba218ec64302fa18f485b863d163a05f4508831d04c624dc521898705fa40a404d8bdc863b330418e82fca1771c2c2204b1d8c862c7285cc5670b9206841988caf0e7a13a258ec17d0c7a2c7485bd0ad216b0b1c17d89371e4b043c8434dc188a2112258ec64304b605f431e8a11148624dc18e898705fa026c5b88b6f17ba1d6c05d80ac863b24dc2b78dc11d7a0c74013802b0866057c554814b163937061048275148624dc2e48ac50662157c10284e50e6e1cfc6f086f9211e2aa43018433085a0d147928ced17160e2c2e083b705523702859c14b211e381c16f50b1885a1702857c57f0e9908162888513040942b632189bc9423190c50850ab9256052c54e50a98406088c7258caea14f114478450a59eb62a8a851cdcb0d8e4286237854305bd3db62e48f6ca027404c35b509f8746156277ac26f1de942760008c6902323084000816102ce314c5ea909b8106057a84cc1d30571404e6f08d6b2025424e1e983d10aae367412a4d199a320ebc5f950919ed20acc19381050881423e0a59040a11716a41475089803e057a343d0410d0e05b2368c4f914090c0e18186d10cf9421e6688fff18511a7634e904097af059c5eb507d82ca1102831c1bf05860ae27b6c4d10bc23db2824c5111d5d3fe60ff872c8873172421c4fcf884e0e542374ecd8722418a18ec209063a0f0e2bd820909ae330c0da83c2863b135c2ba8cc3063a3af26fccf691bf213ca75eccc31d5e37e61c1833e97f30e641ec476d8e72381c820417f8bba3af20bec6430c8222ac4578def02fa05fc13183c185fe34e20bfcacd137a2aa41098db304aa094453383951ac2030421385c9115e22ac0a38937021e11bc38f870b087e11440e68f1082fb190432188af115637bc554842704262b3430282771d320bb44c3814702b205546de8df904b6161c2c685910ae615641c5846f0e3e1c94395865302fa37140bf82c3039a0afa0bfc2210b920c4c2f8817b02fd08862f082059eb62b2a0bfc451098e0f040bf8acb09aa3acc562417f839e14320becaa9126e051c213846f0e4a1a2c39086b10dee22a44568a43091e3fe404d8567040a08040b5816d076a0edc1108bf902fe05f408383730652078c3b64df9915e084c13b82ed02b222ac0aa8dbd1bde2aa40a38e99084e18146d9825504a2299c6ce839508de1c943458df90ab23b3449b89871486123c7e7809b02d60c245f04df99552109c23787210dee261c2ad856d0ad241245218fcf158a087c6fc4d7f8ada35fa837c68702d541262b685692092290a835c36309ae3d2a834c09b0ace08927fcc1470136159c11286ad1bc241047fc4fcf930e3f3c49b5065855a0ac40f985dd0371418e6d59040a0c330a45ee816718e53f3e521848f1f9d417e2b3872ca0bb07bc16942eb841a09dc17782ea9d330bbc74c505b8d6e2b2c2688696a0932b1481ac5d3066240d4820c427206d40f671a86f71cd540de1c8846ea03b36340544245a03a020c12250359f1e13a2818c3991bc540be13b8d5c863b0c742ac502981ce02ba7fcc15d15513f7618e83449fab31a45ea816318a53f3e056809b17ad3f3652082c713293ece4d482c7154d)))) (q (q (ReplayFast.packedGroup 6 0x1ac435c872b1dea26a413a80bd12d2080c2b282d705760b04161868f199102f62e789190c1a1dfc35c8ef5135209d4434886b04c63d0c2d18e0d05760b0406080bd04763c4216bc51110262a742ee833a81470c0c20d8001029219042e784270c1a1de46f080a30a06052c49a40a38002173c0a4860d0ef235ac6f0877f0e561ae43858427060615b432085f701460b5c77a826f0782332c4988f731eb6074c0a382bf1f6a05ca16bc8d508222dbc74240a38002173c0a4860d0efe1e1432987791bc21cac181841b05aa19042fb860704ea028c17e841105ae0aec77082c30d1e22ba16bc2750e16109c2b685111eb6165c12d826504ce22bc28983c10b062d442ee84f100820c9c220843d020a17ac158830d05a20b5c03b8fcf107922be5308b6f1261028e2e7860d0ef2109c13a8de10efe1c2c3c08e350ada106c71f820904c63d0c72d8597014610447068251017a07242c18b510bba06d403b82d12121160e4958b6f14b5028e28882091cb6137c799819b0482028c1288f81039214ac1c48f10860700040a486410b9e18343bf86b906062a9c2c189a91dea24622c1c641060628a455380010b9e052430687811c6a0b54303848f123222bc54e84d7132a160c4b482fd1f3526562b7820904c606d4120907f1c19251e3b783311f2522be3b788138a22144c85245838b0615a47ad8a9d1ce22a8a181c0010b9e0524320860d0ef2378445783030002173c0a486410c1a1de46f0877f0d721e0471a82d50c0e123c17d881311e63bd44ca43038002173c0a486410c1a1de46f08303115f29048478934860700042e781490c8218343bc84271bc21e0471a877f05aa181c181848f05fa204c479814b16de3dec2374813884e173c2fb908f2082339416b8219078242ac49886d18a423d6a1e0c4d11d9d0cee2b485971aae13ca181c0010b9e0524320860d0ef237847a1830311e62dbc70680c514310c0e10482631cb638fc82081471c1a030479e42938a2628f210cc70b0b9e17dc267876f06621d842f2843c829319040008607128e05244f98219078219040a48e7284332a9c2b685cf1d323ecc4d489190c1a043c3bf870b0d721cac149828f033616b42d484410bde0c9c28884e31e4905264a3856d0c8200042e784270432283c474860d0efe1c2c35c872b0292263408782c7088210fc149828f064e11440cd85a9089217bc2da84e30da105263208219128e23a400085cf0c1a1dfc38588131022109c2b6841b0c0e0cec17e82750292276c1cc8f491c9e3d2c25984bb1b3a17741eb8327088204145e482b5011206bc78841498002173c30687791bc23f3c0a3814919323394623830302490cee3208219128e00042e7860d0ef237843bf870b10262044213856d08360cec4ed8fcf028e22bc64cc4bb02e522be457839f1e863cf2457c27507a60f6419380a3087a1144788844d035a082c7968cbc867710444a342198002173c30388af0c1a1de46f08dd305fe08646f48fce8433374c4a388af0002173c320860d0efe1cac35c870b0c0a15b420d8e85073232647828217043235841fa8e4f1e9605540278d9d067600ba62bc30b18ad374e4a388af0002173c320860d0efe1c2c3bc8de10e561ae42b6820d20623a146e98fcea0630834302856d08360e641b18f051f9b09f46dd81591c5605546de4e85884e240c4cc8a65021e0b1c220843f05260a3c1938451033616a422485ef0b6a138c27c8a5a915f251c4578d609933106c83543f79b3a0fda457c0010b9e18343bc8de10efe1cac3c0874904ee1814213856d083619040a3846f1f9e0e2c29c8d3904261564177906b09b2135c5328a6114b6178445749478c8200042e78607128e32645208a29132a3f34213860d0efe1c2c35c872b091e23cc0878293051e421c220819b0b520bfc19385ef0ade144427184f5146d32664a380010c82173c30385630c161dfc35c872b19322a9c7d989a9091e24640878293051e421c0cd85ad0b520bfc74285ef0ade0c9c19885111e4b13d454e4c99800219044a386071932283c4c682c7091e23a417d8f24993300042e785630c161de46f09041028e251c3038c990ef237847bfcdd32081251e0008641128e273c5148deb084e173c30687791bc211bc7e78f7b8716286420a8de2928f19044a38e7390d621a44f98337866e34e24a3c0010ac6173c320860d0c0e123c7bd88e91d660cc47398f7f140a160c4a382fd09ae3e6e04d8b7117ba36340564eb38ef2378482084270efe1c2c3c086f71d653dfe1938331198628127bdc0010b9e18343bc8de11bd6410279ec1731cca13042244eb3a0fa3ba2739c327066228142b48eb29c2f368c7264d938a9e170264cc2e9041a0bfa010ccc31d7a01040108c989997150c1c883951996052c47984111205360e213814b08dd332e170826f132a10444cc4cc983a62a8a64cc027005a0e9c3ac45ab8a7e16ac16d433589c60cd25e8c16517a131c6198833298ab05746dd4411882240c2622c38d0e592dbe0a58fce942335ac6f08427029642824c3c161087d1a9e2888f5a8a1f0134027850e83830704353867a915f135428982c319321412456c391076922a619884408dbf12cc224405781ea04c402b468f8bc217ba24ec49d0dbe1bfa000c63d0002190c56643eb81620faa281c46f07160e546f18a648787) (q (ReplayFast.packedGroup 6 0x15ac2ff82630c823b2404580c507560c8c2e04b518bb635da547cf87068e0dfc2c94a558e461d9a508c0bb0b9218f45188a9513fa2ae430687791bc2423c49149a986623aca4cbc0bb091218f43228cfc932b30f468f843b1a2921be24c8d7a8b5f17e42d745ab8bfa1b1c2d548578e563d023fec78b1b6d1fee78a8ab287ef104c1fb89ba817718f405d839d085a376c6d4877508920dec81584851e5619140bb8d89057e093417d8e628daf237c29b88ca8217180c6c040bb817609f40858e57057607bc16980650d3d0ba64ca8c128243307430c8c1a821702ec09085770bb60bc413e8e571a8e0ba40268e991f8a399c1818d5a817702ec09085c902161b5c4f487fd0ff6109c42b89f710de3c4c3b180211e1e0b046c2813f10f305dc062842e90df15f42ef85f905760afc13685bf037e3b2c1a4844e90af15dc2ff84d91a523b8413f82811f3e37146c5482d9f9213ca36bc5df0b920c0429b89a5084e1b5c16188cb0296284485187690f1617bc6ec85111eb626b236bc2bb057e09b40e986d7135914de18085df0bf20b1c137853708721b26364882c8b5f14dc2d787611c0a20b63c68f988daf37647b6878a8a6f14fc29b410b905a02ee13a81210bfe18f47708d8905820b0c0df86d7021627f43fd89f7017627d41e0c51309aa39f43a5410b84ea0b040df8d89058604842ff863d06020f0443d8a9512461784213814b01762abc78a84d50ee21dac3a48dcb0216141205dc1cd05a209d47158b5101763a7236bc27502420b040e681bf1b120b3c16882c31c563b842ed85770bfe18f42e486d713fa27dc2ef8dd90afa1e3c3c687490e56141c2f8834908a2113236bc2c30b921b5c2ef8857084e21e40a58a1121461b543b4878b061a17bc6ec825b0a2221bc623859690f306fc16187b3123a37643c7878d0e921cac3a584d50a22402c48d833d0b8202ee6c28e6504ce02ea42bc1bf0586215c5488dd90f1e1e343c987490e56194c3a584d5061a1444547825b10f11b5e161863d0b9221ec54a89231566109c0a585e121461b5c3b5830d0bde096c2888f1510f30cf42cb841d1b0920b631e89fd152a20ae4d989a912450f061808ee115650486090863d10560f0472b869f809a18142b68d61042607340aa8fcd1bc90f0634f8557073218f4124882d1056191472a85c910f20c0455c8a9514aa26cc213826f0c1a1e0c3bf872307823f3c55981471eb6148c0e98f8102e61cec15f487985f633a234fcc230c7a0924415856d0c8a172434f887904420b1c0108b6316ca33547af82f88d3f1a7c1318e0d041216647c080b117020ffc1808a9514aa2acc2bf8c788d3f1a7c1808ab9152a25cc52a8d7b1b46398243cc9a5136612644cb469f970233a410482f8824318f434f882b02420e6441683370491048631e864510560482124c9e913fa092424c89d290b733dc677843b1855048613a82c1057638ac0e482d1188e0482124c9e913f63b644fe41218ada164c2cc85a504ce09245c181208d3f09d4143863d0c8a20ac67a85530a9e0e641cf882d091a312c665821b0576001461e8b9d0cfa1a7c67e829b053e32b42e08e191cca073465a482d90fe21e442d8bf9105933d631e8645091a2ebc5d88ef719970b5417e8cfc99930e04232442f88921134217835e988f106420e84651ca601da611c4131bc521de2688395215d20ae2b6804100761c444154221889211342dc85bb086210bc0278220905721ec43b885710562fe62ef8e8c970715b478285931afa37dc22383d70b7216ec1e24b8197022e0c2ac49b1936212344908a19858e27ce08789db99ba3ffc61e475f992630f40b38bfa8b5716ac3af4221844215624ddc56d08262fe2394c5c9128e1352388c41307320f5a35fc5c9058e043c21f87110e1e1afc3b987289353052c21385c904de404c77a49958612308a457c5ad087d229e2498d69052d21ae07981291e7520f615780050569204e1e690888efb0f14121475585863622394d08b0be11c6e0a5908f0e421c94358868b1c0a42f2347d0711ca119062bc81a91d89160e1c083468a071d54199433b8802124c38d87668607010401f84f8852f124c6bd423b8b921c2c39585f50be214442d38e1b09e102f6213877c81470aec010c7631ced00060518ee3017a028c32080010b9e181c52085630c161e043bc87830d6235ac344823b141e24d4010898505fa42f404d814719322f7423d83a90159008605e86410002028c520823b141e24d42e785630c161dfc35c87811c6a181c2b7820904c60a5c6ca84b70b2e14443b78ac3004226ec17d826f021e08fc16bc19b05210a5e1318209114a229c301815b1fd6055c12881cd1b923bda05ec0a31dc6028c7c482d7017a0b540008607052e0bf46728305060e3304639858d098233ec2f58cf485af02f414b80a305ae3e246ca42d78002028c21686df05aa181c17e8cd1206630a4233849f19f2126c3948679173a311a14bc001017a098c104856f05aa181c7068f7120fe0bec120814985360a5c15d405782c2015a05ec0a31dc600042e78641047618343bf872b0f0238d405189cf017a10b46e08148817b180c2e782c7131a10b474e8a050ede144428980bc8477084c62a80a2829317c42fa85e10a2202f67ad8a0a8147190400085cf02920c0c20d80a3154e246430687810efe) (ReplayFast.packedGroup 6 0x28c01084650b7a0afc0a081d302ee03141908ef68d0709fc341462f8c32333a11eceaf1d7a06d42c68027015208f2279c2d10231122614f82ba836f176427940bb836e02ec17b827d1a42000a191c34b2052166205dc1b7000602ec19182f109220e4e0ae8d94864706dc00182fd085a0e4c6d4848909b613747f4844906f6055c0ad8323005d18ae1c9854f0ee912261c9854f1a6910e62b3830104060eaa191c06508c906de69c81b6862b34b435642498922353a0dbc1b712820c8c12485df000602ec2e4842d062a262416384391b520d242248451004217c466982bf0ee218bc0df81d30e92141c4fb44398176000c18a89890bbe0b1c21689c50bf2180c46f864f13ea135c2ec86d10b8227dc13684d11bb210e43c64315885a271430183931d3a136c18a89f4836f092429b8323000602ec0db89391296180c21683931d3a136c18a896a8727180c2168392871f00fc01e82b4836f0c8c2b585c90176000c3018249060214dc21681b7071d0eae2c0838d1e6906de001842d049214dc18083230c0602ec5b38393075617642e08da904fe42140db43ab93560cc467090851f0e34a481d8ce68727176c7a8438f8bbe26442ed82751d3a170451584d90ac228b473d8dd88647092431686450176025a124c2490c7a27f42b58973017628c4001842d064636a44d98449210a42e40518aaf0b6e09fc0db43238c0610b451885db04ea3a742e08aaf09b60c56198834516d109ce6b58ed28493000c0b4863d0c8a26cc21682c70892008466a4169800609d421682bb1b5240ac2244097892233f2045c63d0c89000e0458003041a32ec1244003864605a42ef808b0b9209f41c78393028e410438f872b1e8209cc045839304fa02ec0b485df071e0c8c051814720821c8c3c8871f0e561c843a490210916109c2e483ab091224e44b682c7021e1afc72b857d1bfe17bc18a8c0908b2115c0df84990a2e025c00185068913051c82087210dee3c9c2b3809b062a2fcc21d8ee8875705a42ef8273011609241c783230726051c820871f0e561c2c3908e35084e1724465891d058e1ca42f7891b0a2215ac2ec882d1cad0e4e6b0808a871f02ec0458249071e122c13988191036264447682c7021e35844ed90210c2e2c040ac8e571f2e3c021c7cd3901150d4673686348647022c05d8273091626944b08a231222026c0878d61062b40847938bc084e7092404580bb04e30bc45b2424982d218b404580bb0b921224322824904e6109c1c8899704e20bbc18a89b084e309240b4862d0c8a02ec244808b064625c413889208647022c12482730722109c0b4862d0c8a02ec24485c9062b158c69e8d710f021de46f09041028e2eb42fc8dbb1a1207fc317872c84e7092405d848902d218b4322808b04e6269416389f3122109ce67e82ef12222584138c09b17f63c9c6b0424982d218b432280bb0912022c1248cfd05de264450c88ec8493206c40c862d0c8a33f419b82fe82d305a404582490c7a21fc43d8a9504e20bc41798923136625cc04d810f0c9e1a1c557814704fa17647338dba84e305a431e8a95011602ec2e484890c8a2ae46b887791bc2410413889b3058e33743b180211a3e3a4c68a843b13b509c60a3902e8493092431e89970176122c4d982c701760eaa124c323132d05a605d863d1461022e05d871b0bbe022c4f489c5049209c413982d90932274c6b280c5028e05dc820817b0e4a237c345831502d2026c087894105ea262218ac2d90932274c6b280c5028e05dc820817b20dd09ce2be858104e509c6124808b062a250413885db0bb23c2a19fc6f71c6a133c2af8ff91cd50c56124808b0e36177c13885db0bb226244fa8ea90a22144c7ad89f684e309c412442d99b861d9a139c9f70e66274a138c0bb0c55092604589e90176271438d862d0b9227ec12485630c161de46f090410173051c6b2408b8e36177c180853710562e0404589a5084e09c436b408b81161c6c4158b810bfe0c042ef80bb0bb60bd413980b90ad62d42139c961116e109c138c14b2166428c29d87fc81730c04101856701720e448598f350afa160448e8a1111f102e610180bb09160c042ef85c904ea2e0c2d7827304e202e42be85811522284452640b990b221542b3820306023cd41c9838f071a1924526866b018a02e4602408b8e360c544158537064624e4045857d135a1b44785408b8b921c6c2ef882b183a109c18085af04da14dc18a893917020e4405d8db70f16428c16c8f350abe26ac2ec808a862b1c6c1808ce90e3620ac5c08c1d07220c042b382031e6a16042be85c90bbe109c2d782710eda05340a783148653148437184f0862b02ec18a81d31eb61b442c68f8706520cc46704329949e031412b431590da21c452880c5180202e433586dd0c920c541948ce1210a0cfc671836106a1307605d853716ca26925fcc27304e2191c34c81a2970710942d682db1c0a1e4c2e08dd909b22a425c0c5370602177c05d89911446109c5c082f511da252c0a582030e721ad43668539196d2e0605d853713222d962ed862b8ad618aa508c1d31eb603142c6825690571c6c05d8489060218b43228d088e3702ec508863d14622a544fe8b6510560bd4491871b12e52d9654a832310550eae518822f19a22abc3b18331068e33b2191c56b0176176c315408b8352))) (q (q (ReplayFast.packedGroup 6 0xb6414384cf0c7a282c2fc873b0442373c72689ed0f023b8c71a86f711c627243b78a95071a26ac19881e3032306441db809b0126068c103869885b3278416c840313ee28242ae898b0c7a282c2fc873b0442373c72689ed0f023b8c47189c90c9e0e344a2856f05f60cfa16cc98b13c20b6428e840313ee18f4505873b0ad6101a28ec4030c8627da16cc40313ee190c110873b080627dc31e8a0b13c2281c2ef82d90b6a147216cc4870906272416c89ec8a3b262c4f088e3021e18f4505873b07be14744e4885913da1264692451d8662345461e8cbd1dfe111a203c5d31c1e188c4e484830662238c4f6810f09321d9c21390bb0e3d100e31e8a0b0e76125c1108a070bbe18c43c58dcb0806101c4f644038e76125c1108a070bbe18c43c886510806282442c89c911c610046ef4403940e18f4505873b092e088440288010bbe1714318878d0f161e44395864d0ca2278422a8f7d0eee17c42548e4d01b207a409a84030a3925c61088b508ee7125474b473b8e7627523aecd790eba1e2a39dc807100610fa384c15f02e51b762328f08887f03140bc8177087e1b740e681c90e123c442268449011a0d4c2df82550e760aea384c14100ee0dec1c283fa8dbb36b4160874f06ae0854341443f818a03b407586dc80ff27845038463100612c42598fab1416177c03f89c90ada3b8c24389ed14123a344ea83991c6e313472783f503f6389203fcfab141612cc25884b5140e2784230846308a20eb4110877313da10fc4f08427075a3eac50585df0b9228242b18dcf0c1627543bf807f0e561c242f683310a2241544ff47738bbe17242418a090ac6182c3bf872b0be20b0c1638d8913150b6624c82d8887f278421388e3140e177c4e48803100e0b6424c89d500fe1c2419889ff0ae2176470f8fc30a2201dc4b6843f200e40a2384c5df0b92320421e87070e1e34b43b98fad1b6d1626784848e85af043c16b4407852e2782110c63d141616044ea840713da08840be440797a6119c2038545804a00a40af4407880e18f4505858113aa0314401880702ee1c241a9822107f2155c1d282551c423c42110c63d141616044ea88071006031420381770e120d4c5e98e4f13920ffc20a8417197e27dc03b8545028209542c48220880f2f4c31e8a0b0b0227540628e4f1392099420383ff082a27dc2a281c912e122b606283a31ada0d5c1fe4545828e18f4505858113aa031429c852d1006201c10482110a8a25141ab8d6d13da238c24a809b08da369c4564bd38c7a282c2c08d6513a9101e13280c507f2101c2ab81f112e11c2622683fb070a050420b8076887f172421385ed0ed6372c3849041087e05845e94c79885a354a007c6790d4a003a03cc0790165311e11b8572988b331468240e18702010402580e109dd308e26a85131d1530762b685970b2a106c3224c098ede0cc458e4c058002191245bcd49034222dc3bf4c01882637c25d6c08701592e0e8168fc697033ccc7178e4c9447066c2888db490db0824131886c846b08241318235048521b6436825283af15b4511418f83ae063a43bc5fb10ed2d9e3028de696cb174c75f433586de0cd25a8c603213d2ae63018d7e87cf033c1f3454180be150254ac5d31dd9141e2f185068e2315b43884a918aa23f323b7c5d30edd29462b08eda949f13047dc4a4d8ac23b6c0d08e42946315b42ca47358e6a1352516c1310cc528ae2af8332931f391464749498bba10cc23c8df9035e35b2438c9490dce263a297c38508450f6621388710c1614bc29987610e3e34ba1cdc41b07b20f441cd90951f5123b61ce857711d9288e20d85989433104c1fa4a118bb6383a4f4c9e91c990c0e2b8830293eb080c38d433386620cca4f9c513105a1cd43bb49e98a2627a2281c38d0a050cce20083328efb15ac2ff81a91eae098c10482f50ef927a673c877693b738bc30546298ad6190c314423d836a08f475e82ad00d600ac08c49d386360d024e2c56f1fb126ce1ff859693631dac7908768935b052c16e49ab8ac631124d2c72b0d9119062ff8640932f160424b8f7c8dcf15e437346278906189a128c20904c609424c8c3490e85262624a8d36831f063c79f4971818a094a4b6c56b0c8631324a5c14b206d1d5e6c687569283125c69f493985aa0bda490c35d089d11ee23c847b0b6a382a11ad07f04a508ae11582350ab124761aa850a923719cc74343f787320fda476c48510ff21fc31148cb9b5e3932362c6c505b522de35c828c90ff16d423b43298ad6176419448718efe1de43b08de11d6121b683f82408a7b15a429e48558bfa080c42a4859873a12143ba4855871a417a416c5c91ce11b8e2da85b70dc520ae2ed82f11d75206e2098f4a903338ec72c47fd83423b6c39e82908edb399422543f788260fdc66283d28e5309bc10181a105c23fd4148471b81360cc42b08e350dee1ac43b783b920d214441ff8f388dc70c8415d46dd9bc6155c12a46d79ad61cda29ec5210b2905a6213810f0b9209bc0a5816908de150c29e8d4d05c113c62b484f08d7f15bc12046ab88663cc423b46879a5a35ac7cc45e9837e14fe289874a8a0f15f42834321889240ac227416984de172438f87250e461c2c35c8e05087e0a3c17085e90a7e1aaa05dc39d0ee9028e3bf8e4c8007000c21681690176180c6d4844906f6) (ReplayFast.packedGroup 6 0x24c1228175031e15744a28dcf13ae202c404843e88d321cc19b4191832205d44f7886510c60cda18cc09b17c90646049824502ea063c2ae84cf050e170c2da82e713c627e4472860d0f0238d418c8331152a1dbc0c8880313ad06460f186f70bee16041c6819113550c6669589ca85cf16d40ae847f0aae3152122c1750c7a2a2c55b8001141e0b9c5538935048a3ef45204245831e024c2ae863d1516170c30587810dee38d41d68331152a066c12289850e36026c6b74245841a0912173c63d02ea283c049863d1516063c2ae85dd0b8616dc2d989350c161de46f089a914820b9c5328d8710350b9e4e48fce82eb18f40c780930aba170c17386e302ea2a2c553860b0ef2378449a8b6f211e29942088a4084ab35e431a853b1e3d05d6049818f1c9a1de46968de10aba0c042e1860902ea012454f875114b905d6049818f1c9a1e1432983011c06051c20a8175018a378c0bd85570622096c12a42e7812618f40c7855d0b8616d41738ab714f20c043048e031562051c7ad85110806280c51742e78126063c2ae85c30b6e16d418c83010c12380c72681470f021de43c286f70ca611a423f82e704b63b4418642e78aae0b9c7c08a8288d316d447183010b86182451c8f5b08d23e042da855708fd11a618085b70b66096c1318585061a253c16190571cba16045a88a14863318f454580010126063c2ae85dd0b8616d469589351482100c30585110f023d6c4a489f513090b9e1c5854b0aba0cc420183b10a2226ca122c56f05d60bbc12240938bb6024c31e8acc8553109c45440bd8b6a113a049c0930b66176c54482e7141a02f41548aa5021616d46958a0d0c5a0c043228d628553298c1808886817b1aa4049c5db147e11a40c7855f15120cc41738a0d055217e4450889d099e0a1c2e180bd09ce298c2c0838d0e9a1a5439687370de61b2c274876f1266078c28183b705b60f8404d80930b5a0c645fc44e78bb6227c451843e817b176c51f8469031e157c544833105ce283415488a1113a133c2e185b5017a2a94273851d1006298a28ec5f90b020e3439686cb0f1e3b5c16d44e7947e17e455a89db14c61604200850288d3176c4fb82e7855217e42ed8a89113e063c26785b704263a6417382ed13060a7c0a38d21140e0ae42b08aa5158e1a7c2be8ecd147d02f61c884270abe0cc42fc84cf080e1d9c05e87210e3e38d437b872d0e161dbc1db83b10afa11040f1837301aa04cc28e42a98bb60aa44c18203141a227c4518336855316dc24485db04c616c42d98ef70ade2a241548aa5084e150c29a81ff031e170c11f8243033602445008a3f06c60efc53185a3093214442348f8f09cd28061988b1d15290aa60ff85db0552315450642a98b6216cc2ed820313063bdc1d48263021615bc0ff85dd14020aa44368241015207240e9806f01d214ac2d14a018bb607fc10189830b6615bc2d88ef71512063c0858a3f0662098c2a185351eb2090c0cd80911f1a2d924fbc3011419276e24886f49393051c6ae488789321c743c58dcb16de24ca441c78b1b9621ba34cc4271f4d100e4ed876e86b3109c2498fa6852b07441fc83f501860d620c7c4030bba063c31e8ac2831f100c2ee818f140222144438336831f0c0434c85c31392100c2ee82870b6a16cc2d88abb13ee074c14f82951962063c650440388061774441863d150114163bf872b0f021d242f085c30b6e141483185ee940f34e414f89f690af215c3bf4a0587ae1242501c39d08fd27fe8208da31bad27de2db90988807100c024c5b71dc1011e02480470a0d27b601a8039088527861ab844e93933bf46ec44039106100c00186591391275614f82b8939317744418403000600044a486990bb6170c2da860d0f021de43c186b11ad61a244a28a0505fa27247d4841b0ada262c1328598939333f4495897b146e123c85e809b028e2f7c5d6847e931714ac1c48448929309442b78263039216542cc83870a5525162db84891a7524962b68b6691c712046aa48838d32177c2e185b70b6a1834403c77f0e56201615d8e9f0891200e20a817c880718f420185e108aa1a642e185b71daa1dfc3958ed10be120066db87319b5e3b52201c5dd157e1a64398892508051cc64408883092e10fc52b46998dc617742ed8ac10d321cc450185b50892114456283010bbe170c2db8ee105762af41618ead1bb11cc62ee85db15821a6456285df125229fc2db8d5d1b22348474c814702b20a7c54d89790e621c94391868b0f221cec52c8db308223f1c2478a3501362f6c0b5830717c11cee2c084990c611cc67e7904114b2104451a46998bb6177453f862d0cb3000431d451f93e2279450180bd1399147632c851e880f1d9c7c78a948807173c22a85df0e610cfe1c3908085b30b1c2e585ee84430604646407f80fe27b44f0873b0c7a282c24c822110de1c8c3c88a070347177c318407f880627dc0d1807f1e11068e20189f7085a36540ab84770a963b8c47181a313fe200c40389e11292046c4c5810f187a100c4fb842d11c627840d189ff08ee152c4018ee3100e25244c5810f1b2a055c08d82d90c86282216cc60705f630a20d1c40313ee18f4505873b13c20b640d185db0a3a383c37389c911c625141c6855f0662026c1db86f31bc221bc4f68483040f15ac31141a3880627dc4f08a090aba)) (q (ReplayFast.packedGroup 6 0x13343bf893108a21c2c4c342cb831e024c28980a3150e14440008c0082d716d4695816b031e024c28980a30d4e2acc0c0893082d70e742da847f0126063c05185130d4e15b4543839d040a15742ee81471dc62acc2d186130f06194434484af07fe24c40b5809107ae33146d44205831e028c2ed820501250aae1c6818f06620eb42ae80a3012617742ed85b5180a39343c0877f1c6a1bdc38583b718e20ccc06a800305ce0a7c6628fdd068a0d1c1928502853f063c54a803701261dbc28d85190146176c6028331050e170c677829f0556335c61a8947059617ac2148d11096a32040b387c71cd10b9e1ff8d151fba0d141a3832509890a560c088a684471dec72640a384460a542db8ee101460b567848da906f61d4a14ac0a30b6a024c0c785c30b6e057414a8dc11b523b841a4869f00fd0a5604985df0b020c046db84430f19088e05185db0b6a0a5411182d502ba0b9c50b89cd12420c0428e8a3a85cf028c2da8d2b0dc50b56794847f073a285a111c0a30bb616d411182d502ba11fc23c839d09ce1242111c18f1c9a1dfc395818f0126088c05185df05ce11f400189e90e9d11f62da8d2b09cd0b9e0c7855d0126028c2ef85c30b6a0c043048e03028e3ca423f839d08f90a5604982230bbe063c14385c30abe0cc414a8dd70f021dfc3bc87851c6a1bdc385872b1a5a35ac329882d0e0636dc29d853907620edc06a82e70e9e0b7c36285ad087a251c220845500ae0c3a173c2e701451c0e111818f01260a546eb87811c6a177c416877f0e56028c2db83011a421d3a14ac0a30bb616d414a87031e520574406880f087d1c0e41a88391bde276214ac223031e0cc41d680a30bba176c2da8301052a37043814295831e024c1118301052a176c2db87f88e070e8c37a89db082a0fd46628d070966340a273c5b7100634844df447d88fa284a14ac2951bb1028e04984e701451a561808e868147024c05187030932063c2ed85c30b6e16d46e080bd06921a5434f87f99dc2297a34fc5df0d3d1a5605e804f0d2a0b54062843f02f2005c00c815e8e07176c34a85b7060214747708aa08d2b176c34a8703128a27c2381c695128a1c0a1fdc0c51b663b741ae858f07f51c0e0498223014612540018499084e063c2ed85c30b6a276420889cd0ff201fc289882d1baa1cdc22887031322111a3fcc5c30b6a3b747d1851108a237523a7c47d00fd1cb67178dd68d3f144c73f87428a3b14746ec422384461a5604984e78bbe063c2e185b70b6a201c72642238126028c2ef85db0b6e088c5248581093229c469089e5060236dc770878d09ce2a12111c5db10a2213c21f4111844e034c11140a38126177c088818f0146024c221c72b08850446049811106023b943c6872b0bd3177c22141118126177c0c785c30b6a0124088807f0a2637fc3c6853f8e56147e6e085ec822304442ed85b70a7e225434f89d51b21110e2e185b70b6a2012204cde11d1d0d4614b8d670e750a56700882c822316dc0888d21022217a42ed82950a7e281c5424295822217a42ed853f052a281c51d42958bb6123c0c783310bba02f46628d12822317a42ee85db0b6a044414a8dc10a3d0a5614a81110602024c2ef86350f1a1cac2f485db0b8616dc29f8f4114760d445504295812617a42ef85db0b8616dc4f283010c6a1e3439584088223024c2f485df031e176c2da8295060218d43c7878b0e921b1c08886951e52051c39682df03fe110c3a7472d8602044434a83a3031e17743968331082a31141fa472d81260c042ef86350bd2176c396853f14751a5604985df0c6a1e3c3a485e9031e176c34a872d1476144c3a183491b511cb63c6872b0126177c2e18f0908a21a9c2f646958126177c31a878f0f1a1cac34a8e350bd2063c2ee85db06621dbc41685110e5a297c2858cc51e12345c2598d128e5b024c0c785df0c6a1e3c71a876f105a0cc42f484cf0b02215428885dd0bb616cc2d88f5b1a0a25fc7ee8ef68d2b17a404985df0bb6170c2db84098a7e3d0454241118126177c18086350f1a1cac3c787490bd2063c26785db0b6a276c0888a1f1492160442a840912b904462da85db13b6024c2ef83010c6a1e4432880030b4612ac0c080930b86177c18086350f1a1cac2f882cb031e1ddc28d85130a3214443c886510bd2176c14384a9095606140888f5b147504463c6870b0f1e1bdc71a855f0666044452f42958bd2176c47385db0bd227944e680930b6a0a544fd89db0302265c4ec42958bb627940c780930bbe0a544ec85810c621e3c71a876f105a14447ad8a08852b176c407880d0b6e16d479483a3082a055c29f82c1052a28222f4c18f1c9a17a4173818f01260ab43bf87790e5634b46ff807f0bbe11f22f4c945031e024c156855d0bbe170c2db85e90b0a3a5c03f89c310ae375a2f4c9dd0bd22702156c5df055917a62ef8dd11d6e0c043fb87f9087e27422d1c455000516164658dfe8a7f37fc28ec4e70f19140e2da844689cf1cac3a38093031e16dc29f906309a911f62e185b71e810ab672687791a5a0ab2221c1bf03a614fc54244098126177c0c785db0b8616dc7a082510bd22a12088c9ed08fa195c20486710662251c2218429022111f676e8836855b0c0431a4245860209520c8c5b518ee0ab46cb847e8127024c24f86e282eb051c23e40938322) (ReplayFast.packedGroup 6 0x7244fc908f15260eb40b6822f02322ad4661856300d60ed4074838d1e8e0b24529416d81461be4048891f07660cc455683270e4607244fc908f15261a241d683b9076a0e2c1c68a5308d215d46618239135e13e408785b502ea05b2234cf2705910ee62ad85630ace2ad44b785d9047213e2054c4910bb215c470f861909f2162c08c81b500d7247c4d7810f023211a4054806b023a309a1d9c3b90a660eca234c91f004e008c75e811b135e043c6134119923e02bc77d834b015a3c9c0358c6f0046316408c8161184d0fae26c84d70a550d1e301875684a70c9c1988cc31559042e55b81c913f2042c29a852d060218cc3bc846882172adc0e489f906022adc085858114a615f41a3410b956e181c0e489f9021607fc2a1820312de15bc13184690ef22adc6968dd91562028c37e86450b320ffc69481d30e660d2412983eb14a50b5e101830102171e1c08585a11e5d042e6db859d0f0d028e08589af009211c455a85ff014606a413a85c11eae19043be84730915042e0e489f908e22ad405187910412098c085863f156e0c046ec8f811561042e36681c913f211c455a80a30c82098c104826f123e06a42b786bd138a16641c3847915260e8c0858fed14f209042eb82d688f307244fc826f135a0c0431d8ab688e31e0c234ced514f1110e2af8e9a814725bc051896f0d9a07244fc87910c762adc1808dd91f062ac41368ee081471e443c180a3156e18fc55a8eef14f1028e0e489f90602028c6ec8db715621604694835d14a510a639187910e4a3814122428383ee06e210bc283042e0bb21fbcd8d014d0d1e3998ab083930fdc13e863d156e34845498d6102b221d44398e57057610fc77081bf039207345298ab105a639942c084990bc6050c318844b0f1e0d241a343f790ea11a2175c5d7021e0a4213bc5e306522ac20bfc2ef05d609dc0bf90331cdd0fd62ae8f0687333b0453c42478c0642c2051c0a30bc62ac43998a530b023d6c26c862d040616a43228521060217fc2b58f83155a156470285610716091a051c5e3156213642d4859d10ea21cc2aa8f5b1a52084410a851106b6399434185c101460aec4d782c30a422934556435983362a521a3c7490a0d0d0e2d685a70b3e0c04199c67312362ffc305432582e602240bb42cb809200fc01e82b28557012441e41eb83d63d4a14ac1811915064630c8cea831f051c81b40f987322862049c5ad08e1012631e85db0556251417e80a300920a54510809314e60e7407c85c3151a063c4878e4d0aba1e0471a84e5064e3ccc0cd856d0321024e4a280a30bb60124546890f0556257c07c85c30126063c726877f0e561de46b58de10b6e279c101814b05c216b42d48f4108de2a1c29c8504855716dc24482aa832305ac53d8645030231dc0c88ea71ec50aae02480a301f2176c546818f1c9a1e0471a8f3303360a5451085b30b623d7c1318f58852b028c2ed8049151a170c15582950ed50aae0518049012616dc15585e11dc22a1a155c0f90126170c2da851e853f15bc71e42958c9a35c2124c37d06bd08b62b78c4284471dbc71a877108aa1ddc2d38dd482d715b420d839d09020f4a024c0f9012601240c7855d02d6184a024c0a30bb6024c024800304462aa407c818f0b86168c2138dd5148624dc246822d052a299a116c56d0bba176c2d985b108260d8c4dd83f7045a0922111c0490126088c00142498c8a1662111c0f9014617742ed85b70b6a3c246d489370c8a0c8415e90711ca206046f98c96809303e40518093031e176c2e185b50092088c5548d2b14861dbc71a87711b8237542d385ec8447176c051804901f2063c2e185b5084e088c5218dc11ba9088e05180010bba16dc2da844908c23b847d490670575012605185db180a16d404980f9009217742e185b70c1a1dfc3958dc10bea02f416182bd1be63ea20b5ce7902d508662138dd4840b1cb43b74049831e157407c80a30126170c2da8403009228f482c85e10a7e1dfa0b5c5c30b6e16d46e08ed10be903e6111820502d6170c0c7809301461a9c28d85130a320a1c51e889b112e2a1c19884270aba375c4ff87810efe26a471a86f70e1608641a18ee9055210f407c80d5026639a2111c16b031e08142ae80930a26028c2ed86a7147a2a8c54382231566184c3c086f7066609245304223840a063c0498513014605ac3538a3d150e0cc455185dd0b8616d41118a610dea0e8c20a8fcb07ea41fc66280010c1a34345f487810efe035471a870b053d088e102818f0126144c051816b0d4e28f41558a8683db164c2ca80ef084505ae0c782050aba024c28880a30bb605ac16581ed14e60c9430987830ca219141ac41ed8ada14440c780930a26028c1a38a870446106c0f685968447063c0518511040a0b2c1a384290ada3ea4600859314f6292c1ff8493044612b21a3c0930a220b2c102818f1c9a1e0c328834706b110a62ed864486b315b47d485930006168c1ff84ae868f028c2ed8c04864b00047d442cb8a220b2c0b5818f040a157404980a30bb6170c3228c01068e000c192818112310d1e53d8181121d0c96001818106b2240a165c6a7059507b605188530a2214340f6850f0a160d54173826700ed0b9e2da846308910b2e0bd816b040a063c04985130146176c2e18aa3150e106c2138e17059629847e78c051c9a))))) (q (q (q (ReplayFast.packedGroup 6 0xde4277901888d3135c2348471980a2a02237c4d711162a42234c4d9086b30141e0ca870a262a2a1dcc4d709b22b14565851315990ede5958b24876715442a39008874b2d0c10f8ae887332d3c30c8b5685172d145b1828b16090e2e0008a8c8493136426d8248870f413c592434989ae137411881f383e606e219cc26f0baa080c0d08e591c960a3219bcb4109c62e2a04ac09500d50bbe291891c85d30e1c1f5427d926a24ac2898930818726f449b810f151902560018a7a80e7395c6f6827d1c5600c404a81431ac205640aa80c3027e01cc43c42d5800601aa061c1d11f3e1db204ac0311cae37b40f7827d1c560cdc169403184fa3b8431e8ded0586395c0df8d21067200c4433886110d2178c41f85cf0c1a1e043bf87490e56141c1a4844d08a217c44314031867209f4770863d1ac2051c01887b70f7e1f142f180950f66125432a8dfe812b18f43e287ad13fe3a343d284110f5100c66f6827d1a4201a4020803f00763b8419c80311cae0b5469c82e905fe012401e82ef049a312c61e8bfb180e030c5ce80951ab201e2177c48d091e3ea43888ea5085d0ba669c80651cae37b40f782ef05a50b56018827d1dc2006c0348db306be0ce46b08065007600fc0208d211bda36c40b78879089e16d47528a3105a900c619c827d1dc218f401e803b003600fc02080691bda395c1c58177018a09341af8879089e16d43228ea5093e12cc25e8c2d131e00f401d803105d20c245eb4031807a00c40208c131922310463d8c83190e31ac0f380450252036c1f08e30871737b413e8ee11ac2051c0318069058605ec7b184c1098610bc2248de31b6610941c5825b08de1c94329831285ab123c16a8bfa867334e40328e571bda07bc17882d2831f000c42140c38fb637b41618e57037e030c7808a910c7a0e943ef40c38186063c19c80c38c7a030a19cc27d1c560e64000863b0fbe399c19c8dba87333eac4af433982b2395c13e8e2b000218ec3ef8f96831f109472b8ded03de09f42ef8339073201943e883b305a6172424c838f05e21f3c3ee860d0ef237842088d61031e1f321ccce5704fa38ac1dc43399cae09f47158d210fa60ee2061cded0586395c0df827d1c5634841cc80c306720f044b387d3074a399c1db8f008783030c13e8e2b1cae12541e087db1522399c7808dbb084a051c0ac846b1cca1c8c0e887911bfe25f21e0c0c3092a395c6f681ef058606fc13e8e2b0bbe0e9478083b30773399c1dbcdbb02b23e5a1dac5df092a17242d184091f5d0ece03287d105a63a5c1c782f10fb90e9626c84d715221f541e087d8818709f469089610186000c4ac43998b6a37b472b81ef00920b4c0a18448868f168c2f843399cae37b40f7827d1c56127c3ef8985117e060419c864510563c4c1698f6302860d1c30a861718e50d1e3ef827d1c563b1c30c895f0b46322a19cc27d117e060472b8ded03de38ac24f83391f6224f43b18f13190a3d8c60a810f12bd0ce63ef827d1bda38ac45f8181093e0cdc78982ff1ec631da18cc6830b810b56649816702c630f47a78c628593220c39d427b9bfe01fa0d1c581034509de2198d6d086906460c88d1084a7057423d423d8bc227ca11ac331063108be13f85c0845b18bc66c41c9861233a20dbc04f067106d67898f6282fb0c04769416d8afa080c2b3827a8217026c0568bf6815314ec31c406b82da030c549810b156a21640be89af039227e4137806b05b638143c98a2f0c7a2adc0858ab501862a4c6ec8ab1085a24841948a53155a157c1d5406b80d629e2051cdd91b7e1d2a035c10b156a02a40e489f9036a030c54981ff0ad6098c2a18535123e05f44d7826f145e175c087806b0482066c14886bb0d6e38d46b58a951dd62ab40a38d950c3214f416a406b82162ad40d4856b01862a4c05186f9012208e40358347076e0ffc80383270662185c27c8aac836b02a4131810b156a190448f81c913f205f44d7826f0ad618f455b82351eb229e40cd82b70bae043c13b8291035f1ae4364417d815228bc0858ab501461be417a8a7904a605f429a8543076e0244116417d835e05f452941af839227e40858ab501521b9c17a8049145e18f455b83ab0abe2ab475e81b5047a09d401584f3056905f60858ab5015206a40618a930c060e8c77b40a982fa02a44d7417d923e07244fc896f0406042c55a856b145e18f455b8ed30d96381435887931a8637640cd81a115622ab429081b68153247c51780c31526042c55a856b14f225bc2b381c913f2080c31e8ab70bfa21d4439817d064e0cc45568f69035e387c0cd85110a42350c55886af0d5a13442be87471ad61d343a182df07160e341a4814714a602a43ac417d923e028c0618a9312de026c2b386f9076e0ecc1c683ff02fa294a085c63d021505d63018d9308fd05b60e48fd713f104662f18638818705b4061811882db07244fc891f0296028c3918398823307244fc891f029618f455b80a30e4629e4213846f0a8614e435a40c38c7a2adc24c8a5310ea21cc2f18ab106ba3be44908e6501530e9406183fc810b052c751406b81461be439181c913f221d4048803b075a247c84783b315260c9c1988603155a135c0358491015217642b88d7509f20ee411c83b5015a0e340128023010a3ae4529406b81461be4048891f07660cc455683270e46) (q (ReplayFast.packedGroup 6 0xd061af844e800f2e1c5c6807915fe16ec2de85b3094a12845938b8920ee05d42a785471eee1234245802303520f5c7538006862704ac58743099c46414a150cb8706e2077e22e85a308bd036e06d8b2680f340141508b5300f2077a149c55f1f1501e603c80ed05250a86150807885f304fc6fd42a18b222e42149cf6309722e2a0efcb2706122dea06dc4bb172101e658681df170e01e406d80cf16a6093457941df86c20be203cc079161e04a41498035204d01e626b84dd054219ec33681df16a609345798079016e2b841ef83e31c262e1459e824903c62e3a0efc4d703be2cf415b829b16d10be626b84d920ce1b02150cb9d161d0a4e0228b0e814f0204053427d8196035c5774089807a137426d808901f600ba10ec13f1b35060e14e8ffe82b32edc5c884e3168902560aa81591b7901d652886d71da50046008818300ea0be404a902307150256008807505f2025413e8183204608742c58b5b16660c245bf421d89ae00440d488bf05f2248c2a384dd0b2e0a0c057829305420c4c30c83b6815f16f426b84d90712419c1f581f1057901d613e8075002206a40f9809504fa060c057892320462edc2c786e5066d06761c48336815f151c00885b30c4606a426b84d909b6127c7c28483068a243c3e18935117e246449888f312561f1c2e98391084e159c198876f1baa302459e8f8b0e6e0dc422c8099043a067443b8e30812b00442a385b3012a190c31180af082a07ee258832c815f004404a82f90a8e16cc32184db09ae3e141a28183035202bc312859303f60cdc1c484ad1e36401217cc6430a8e16cc1c58ff10b310a4e1c582f9002102560c1902305260e2c008834101290e2e2a385950b322d740fe82e8852709f414985910b1e2eda149c27d0022151c149838b066f07ec1f54293830609f4811854700ea164c1c484f880eb00442c6807484fb151c00885b305260e642c8862309b216ec26d827d082a107c258846e84fb0a4c1cc859109b2135c13e818320461e7419b439989b2135c13e80110a22060c2a385930c86408c1a0833789ae13643fd41f389ae13740f9429389b2004428885470b2a190c14983370306135c13e9023068306041d9433780d6144c5594293802214442a38597030606a419b829306820f2c057434183060cdc14984d7002214442a385950c862abc2cb81a9015e069c2098dfd14b62a742498ba8866f135c00881a90b7a13740dc8c7f03ea0ae217ccff3070d0a4e2a38511002216541498b3b0c322d02149c1a909ae25ec1498adf0c322b9a149c21f0731060e00881a909ae151c26c84dd09b601bc03680c7037214ac17c83370b2e03a4210841d01da0d0481f8293111a2afc4bd8ac3155e122428a8517030637d433d812315a62c2c10f8b088527135c26d806f068213740d4806d03721364234829308e20e9456c809b04f90e9627183b8866f01bc26c84d700da14ac26e8011035206e42a7854701ce03bc2c983a520023efc14983370c320ebc2718b68875f2cfc56c83af16790e9603784d909ae01b4295854701de164c0758011074a0ece7f78b24874b135c008806f09b201b4295854701de164c3218aaf030209f217cc06f09b2135c036852b0022151c17c80ef071701d42c942f980de136426b806d0a5600440d485470b2e2d6c21080ed05f22ccc4b98181117d0c4e2a7854707a64054057848885f3135c26e806d01d206e41d24075975618645ba4011802201d417c8313176d0be6008900509ae13640fe852b05420e2417c858d071613cc546438b9e362dda17cc1fd05d2151c2cc807587161912008d00506260044161807503fa0ba478d84790a8e0be42cc40758b76151c26c84db076601d40fc85970b2a191425e841508df0d7c22343b39e362dd2150c4d709b207f428140118542141c008900505860ecc11b8c471ac20bf21d9c54705f21652150c01100762a4480281fd00220b0c2a382a105d20be4708859885f3135c26c8c05095d0a868028011062607f416185bd09ae151c26c84dd0b663f7c17482b50336384c2cc8c0515022a1c2738a8a802340142a884d70a8e136426e846f05f20b3c1d982a103720a6c121850f00221412287d00508de0be41d9829b0a0f0c4c5ba450589ae136429582e90b1a0e2425643b3a00a11bc17c82cf0626135c26c83b30a0a3c6c5ba852b05d20e0c2a7854707ae2cec56f8b6916d60ebc4a8821f08f22d3a282c3b308de0be42de85b31c81140e1c1852a895f2a045438a8b095e3932256c54f0a8e0f5c5cf8aeb172213cc25644f9a01a0252279d00f16090be680283130aa2151c7f28fdf1c720be45ba44e78e6a3cca237c46f1522130e71f87de88df4014161846f152213644558899114a173473084af9cf21352256c3af1441122656b8b23043e2c8223ec38907d511e62c68b7688e701bc03683ea88e32ce42718b5286270c4c80244359132144c4524293852629021dcc21f15c10c4e288854709b20c4c2ca8435077111a64c2851313010ee628885470626165426b8470862711a418985110a8e164c5bb8349168a138c80d8b90862714442a384690b2607e412d83b909ae1364444888d157e2b0c28a85170b8a11cc5ca85011696093458a89c515f625ec73087850ca60b0c5bb8f1b160a03cc094811f0cf637d4065831288e7135c447888b01de) (ReplayFast.packedGroup 6 0x64211ac06500d2120c232803d00820a1430c8c3e84430bbc01e803b0082088444287bb066230c45f2810f013633b43f682f50fb508860328063007a00ec01f8069046a01247ab8275059615ac31186431ec611942d1822119522fcc61b83e302ce087c3cb423585de38fc032806300760104033806909e61f243f482350f3513ce01e803f008213cc1988ca718620684087879689e700f401d87d50f6a026c0878bc089cf38fc3ee44c3807a010461d843b1a2512fe2618e3f097e1f721f1c03d00820f8c4ca85911999130e0328069113e213c1d6803b098611942d1849117e5130e033806500c601a400d884f007a00ec02084c3178610ec5f344c380ce019403180690036130c01d8bf6898700ec5fa803b09662ff225fc09b0f7d12be2378daf1a6512b644a87d90fd612260d08b8088ef25046a881a288e338fc3e7446f892e068a22ec4cf1c5110d67ed846a844300f40208220852b304c5e88c4e844331f43a28c128217052c39440b9807a00ec01f8bc1043e306a008c06500c6019c03480310c7a0044429801b052a10d408588ab1daa1de46f0833510d235ec76080b91075042e00b86e70f8a1f7c1108a1108ba042c41242218f8a2294429806500c601a443d84650b460634110445d8dce1f7c3e288110076006400b8a1109062094434815f0136052c5e64435852a019c032806300d218f400d88a50fe20b4c1638cde885f2eec608816318150a5631e8853000218f4452885300ca00fc03484650b46191426182ef11160a5430c8285194606843f84295914a168c43d806500c61f140c6829487c700ec0208d191a1d0ede17e828486833d6c425416b85860b1c3f28275059502f617981a480370edc05e80a100ee0f8c41480a100ee006c1a08da906be13640b58f5a87c702f405080770c7a214a0b5c33520f502f6050807720e641d40b583b7071e119400d8341017a0b0413a82d2817b0e3c00d834108a200fc020863d03a60d7c22780bd084a3a9427b83e3104a222c21a83f38ba637521f1c03f0082006c0e9835f017a0e3c1a08ea509ee36a401e803b07c605cc25a83f30932205c42e8c5f0f610fce01e803b008220543d48c5f105d0f8e00d81d306be36a4018815e86830aec15f85bf03a60d021dbc0a100ee00c48399075018a05e41db880302bd0ede0508077018a0eda0b5c0a100ee05ac0628411076f400c0bb416ba0ea41cc0508077071e00c4020816b08ca368425a8708871f112421785bf1dc105ae0b586dc86bb20645284335809209d4123430386623502177c5d906050a160248275071d069610485791e2d034e026804b0aae0962050c04f009a36b2006c0d3043e0694350869b0dd2199419a800d014109f61bb89d282ab05541428d5c84473bfc02482a2843317fc30282fa83db0b5448341cf8dc6073c47388db1daa1dfc39588e50bd208620e7c8e50432177c02488c1058e170c2da85d903da236c47081cf1b8217c20e7c5df0f421e7c3b88e3504462374771847711ae152c1988a95105a35040cd807f04ee22c40e7886c84471da469687a10f3e1cec21f88d88433236c32c88e883db07b410c88e511b6088c2d186150bb223840248d230a2601fc286850b056e331465584e31a21088e2ec84870906237430d86150432236c47088d7066218ec71b88e9151e236424c8d1683db086430d861503da12c42c941ed8432186c30a88e511b6176447085c311be18ec47485df0446144c03f8edd05de23640f68351090a2372111c27d092a349a10cc61511ca236c2ec88e10b8616d4288863b11d2177c1b084510712086446f85a500e217b4111852b089e1da446b835d1a5a121446c873b11b90d862da8448869f157c7db427d8446237424288d68433120c24388dd0432235a053c49114061232044c055000e0344065827d014e2b94567858f049a2ba456d83e315c60c5c2808ad301122b5407b834f1ece4092044c00707c62b8c18b808915a23d345ce40a784fa03641b083b7014e2daa1b0c27d01960d842c88afa87c70fcc152436186c209f2152c4d909b60a920e0c1c1023d09f606b80d904fa0f8c5aa808103762d5a07ac0f51b3111660b190828897058407a8662882707f46fb43e381ae034456e43b98b8e308a1dbc0d915e90ece53b851314e90ebe001899c874b03dc5554399860201fa1b0c24d16190c4e2a3859681b707f46424007800e036c7fb8b9681b7135c6624079897e0fba003cb8b000e036c1898b1900f22bfc044817b02ed0c4e1b08b89028e16f42d985bb02ea0c4c003849f161e3c7433d86ef172212dc5c3837101b22da430c848f075a103a1b0c00709662e421a2c5bb009e112a17fc24105fd0a861e5849082470f2c1a540079716001c03c8aff0246060e1c2904a8247048c0038b8d00f22bfc5c484a3164e04e609c84fa8113012c0444123a032001c03c8aff0b7616f42d9813d20ee05d409184fb164d048e03c8aff03062b8483b8b19024603448268b0e83070f2c245412382c6122c1e58ae0800f01e457f85bb0b7a16cc5c38007068a2c9c06c8123163205d4587812b1e3a413433f81630e322b845b482a11712410c2468183004606a430c8fc716b9048e1a28b27000e01e457f9077171204dc15087130cea2e2409b8123161d0d1603c8aff0a9e16ec26c84db0272063403780df07f2))) (q (q (ReplayFast.packedGroup 6 0xac62e888b6855f173c34c41eb809207aa05cc16101710ab62dc8066845f137411742a98ba60aa2144c55f18110a162af8a00846b157c81a422380920aba110c0490569084e02482b0834b174c38d41918ada0e6a0c7c5d50e5106361198572816b04a407980b51fc504d609b81350be105ae3b38f8f0edd05a602482b2824304845f7836717d504861b2837117d903d60088683058102f6008833e8173032c07a40b58cda1bb405a407581a203645f8406981a21162033c13d0445019654081a10baa1584137820300ca29443fe87370e8235ac35982e1044e05944874065950214447ad83c080c71754101835d149a0c1403a40419856059c5ef4027804e00ac0af403f8a46164a01ec6230af20bda01dc5d51d8500c65158da7052d006e1ca8dab052d006623a815e802f084c7c04011802200f400c803f0efe1cac0b58190802300f40188011002e00642ef806500c600ec020806700d2006c01f85851d2e1e043bc8e351a5a068c05c85111eb621844188711103e0cc40038d41066a1faa05cc011002e0064033806500c601a400d85df007e1dfc39587811c6a00f42e28585099e00c410d86070bf242fc2f785ed058610dc3b0826d1e820b2c256403f802e00c42b29059003100f60188011002e00642e285df00ca018c03380691cc21dfc3bc872b1a5a006c6ff8ee503460c0401e85110bde0b1c05c8569007d02e63ff888107f620ba01fc03f00821b447b487ea807b00fc0208f5b110215a427a40319c7e004400b80190b8a177c0328063007e01040338069006200f43ea84f51ed2144429087c90fb20b1c2f7876900363e8201ece3f007a004400b80190bbe0194031806700d2006c1568e970f96357c3e940319c7e00f400b80190ad215b401887cd040a14442898f5b0fb100f671f87d0806338fc3ea4019802e21342e7801100ca018c03380691c7e1f6c73087791a5a35ac00d80190426091440440198022005c42685cf1c7e1f6c73087791a5a37842b28dff1122136400c88210ece218c018883316a215a444286a7080500c62c0905718aa202200cc5cf007601043888ab910661a644314017802200ec01f8017003200c42ff803d109a20843ed818d04123f040d480bd10c60bd47bc87bb1012109c3f6883302960c041378499086900f600b8019006200f405c806700ca0b4c00885df058e048405e87cd00321f440188011007601040c687d30e2211c424c835119be190c16a412180620bbc00c803d0172048471f87ca8243004429b81a5109102e671f87c8807b00c41778019002e0a1417882f50f961f443e682890fa900c627380198022006444f884f043600c44068537076e1fba00cc01701720064033806502d20a1c16981a1007e00f41638c9a807b00fc1638c9f0c32327200cc169034200f401f884d00321eec087812082d30044032806300ce01a40b4884d10421fb414282f10f762024180818d10c6052c39c86cd0e46006c760418d8aee00ec020822082d305a414287e3031a34e43f0418d8022177c032806300ce01a4180801b0c6a1e2c3638739028e1b6c3f3814b0f3505a62e380110bbe0194031806700d206343f182f10fe60c0400d82750c6a0b2c3c682c30e5617bc26a8168831b0194031806700d20f441ed83410f3608d4232818f031a168c0c08fa519190d0617880490b8e00442ef806500c600ec020806700d2006c13a834105960b0c2f887111f0a1da43fa818f1a5a11ba1edc7e505e21fda1e8c21b12720694144c27505960b0c008830105110d062d1848709850a26033806500c601a400d85c70022177c31a878d0e5617c42d18235890e368205cc2ef002e0044032806300ce01a44248885103a17242ef82350fd20a1417887b50ffe006c13a8301059618d4161878d0f161e4c39586c70ca617c439c830f061a168c0b08487017108d61778885002221240328067050e14dc16382d30ffe34e4177803d007600fc02087b5021e2ee460b8c25043e186460f859107a108861ce848507b505a62888f5b103d0066426803d007e006460c4017897e005c42682ef109205a46af81a50fed06462e380110bbe06420d2c5c70022177c033806500c601a400d816b060218d43c6872b032317bc26a8511068105a6033806500c601a400d816900621fda0b4c83f0f5a0e440a5846d0e421c94358868b1c0a38fc85e87d0802f019c032806300d2006c17780110bf2064400b81a50bbe1724110806700ca018c034801b0322004400b81a505de05a43f3885d0c9e38fc3e941698022177c17785f9046a1fa40b480310ffd08d6033806500c601a400d87670e3e1c2c3908e350b920cc42af882d09ca0aa4288810f1eb61faa110c06500c6019c03487b50f621e6c2678331084e1d9c203871f0e161d841448440834b0bbc44287ed10c6174c19884270ece1c7c38584410033043c3dd4017850a0bd41788019002e057c177806500c6019c03481a50442217c3ea87ff084e0e440a5820306021d92110c03d007601041988c5f0c3200f401d8041186a2fa40b28c60834b1ec43cf84290ecd0646110806700ca018c034801b05de00f4020848308ca08d40c888850f761fb4198810f18650646177803d007601042d183e3032230e46178bbf0c320cc404d81a50fa906461778041021e06443f443e385de01043da81918662) (ReplayFast.packedGroup 6 0x13e226804f074105965ee816518b517be226804f0bd115060358003108221142a042e38c2e0b8c17b45dd9ede0c942ee45e9810601cc2eec5450741176e40985d797362c9229fc07305f50a9678782ba8357009c1af8379197a14fc15284f282bb05740d543af875e01aa2a0c3710cb913e608e811b1dfe150222fc37108bd0dde1bb83d482cb0594614416383421584113415d82c613e20aac56b02ba05522e6c5df058e09bc18086871eb912b620484ac818b031470643ff87fe25a2299c027098614ca28ad02120c1094e2418252810f3674727808687ff026c51443d984c6075a1cac2f71b71045e3af81170a29068e24c886f0e461e440d1414b8ad6190c31140938b02052c1ca849901250bc61f182f0812710a404985aa852715bc13189c50b3214441ff8292842f177c10b433f834636bc77842178b0211620aac3d902aa085c5b340d387b205544928fc501a60cfa10bc21707520e9c069802e8a4b2cb42928b1a8b8740e459245b184c63d12286cc2b0a1a31da217c2950c3210ba2d5c3011ffa35e22d4c5bb0769105e7b78416876b16f41da81748a97152c2c945a799820c1466844f3800e0c9c27945a18b7a07cc11040dd8b4e03742d045a781ba32321f8c37f07e116962a5859683e30e0c0f845a1992a128464441c98392331a27cc4f917a906ae62b8c52833306ac0cc43b9877201fa27bc545037103a60748f4688ab01247a8441989ee1a321fcc5c70bdd0d2e13785aa85bf17f416f413588aa04d216bc56505ad0aae20e841900ed06b60d682aa815b324c68f84a31a49021e6ce80ad0696021c1fc453f8a7e204a1a0c341017d167e2ef830104de2694698459d828637ea2c6c389070a166a2c2c54f076a34d20b6c39102d9160e132826700ed15de134826b00ed105e20b82ba895712ac2bac1811209156e0a382dc86af28941988a9681f30d5c07c45579b9a18343bc8de11a5a1d422a4c4090e5d14ee29d84908a7f15242a983d68a7b01ac0018a1c8a773e74246453981ee4092299c3fb057510de21b8d4a8033023c00c43d582520f52236c4d908d914b625d80508a4b058c573452380ee09e421a451fa0e23d1a171c5ff05e60b8a287c54f07f10b8e287815e8023181417180110b81147628e851f1206125447b451f8926125c48c451d924623e424c89108a3730a4639816118b514566498bfb02c6318a11cc2fd05f608e40b444fb9e8e05c2020c04118ed0fa662883e909f6303a01ec03d05f5143e0d4801e8a1b058462e42b38b9e0aca285c16517bd13ee0b38bcc80130334004429589f60a52283cc3d19260584631450598d230840b38bd48a07377417e43d38a8e153c1e944fb979630340b18bc089f30c2c5ec446b8be616742fa444b84ea05a21bbc4f70cdd043e098844a81bb043c235404b8096037403b426d809e0ddc03b421f843e09b227bc675173913d62dc8141089113ce2a3854f07ad0ad621382b4885f2f2421743e982c605845e240b587d202d2277c36507c202d2276c5d71dcd02f609f80ed0179036e027837d01b508ae1e78f46832b0654026838309da31fc115833f20d9139e0d08e591c762a52272c48308f51356192815e8987013415f44bf9f7605e40b980df00ed12b639784aa83e301340f8807688ef174c2eb89b688d73d9468e443f80761cf46a0426d89c6002a032c9a312be01944f3410f894a128c68d410b821e042a111c6c71b96052c375846b0a8610fa00bc2830445002e03989430c7a25ec4bb85df001625e42e28343060216bc4ad826d100226c42be8476801725dc005896b00e6250c45c863d12f6256c29b893b002e258c241862a801701cc4a188b90c7a25ec1808181095a1b54696800a895b01cc4a1863d12f60c0418782c3058e362449d44779e8225d2005c63d12f6002c6ec847712c625d424b811912a511de77289768017002c1808476802f012400b847780e6250a054c6431f61005e21383010296005c4b580a91f0a2532054c14b06021f5c820872301521264165895280c709bc03143478b920d1a238c42707220cc454a840708ba1cfc25086f9076111761988d8f152910d60fb81fd02d10b7e137845c85bb0c046db8d451dd507064d089b50bae29f2097c12f08be389c73a4135892e11da08cc42d124102ce06c85f10bda04d470a4017802e1254744400f802e125452a400b892a005c31a8d790e463b7a004c1d9001e19ac05980090016070200bc4950f221c747728119086a005c44982cb14b9005e3c884950d9a095438e8ee50db20604188825b002e0b7a054c7910d9a0b742d680a8886b24b439988fe85bf1ccc4eb41198afa0462054c43505be16a4054427d84fa0c7c2c1844688db17fc2b58558882f0c941fd40bf882e02fa0e5c1cb0a4a143222cc3011b6e1e2c363864d0c1a168430741898312062c03b443f8b5a0b8204ac2911c96089a008c011012906de00881b68633004418c4277802209da21bc0111159100e0088eb887f7004434143e3802235b21edc0110d550f660088a9087a300447cf43c1802238b213cc01104f10ede00884ee876b00447f543a180223c421cdc0111cc90d760088e66868300441d0433f80223712178c0110eb10bbe0088d8485a700446be402f802200ba03bc01100ed0b2e008843e856b127c1da42b38bee0f62085c5d50215)) (q (ReplayFast.packedGroup 6 0x151c0d341ed836a021c0fb859101de02340f681f997662cd42518ba483ef06a405c816082bf163c0a040b9810e135c26e8e1302be11e42de822109b207dc2b981231b3a170c05c8b5f119a233c468851316e902e60fc8da5017107de0da808702be11e42a381a901a6069e045859282bf021c0da8547046e048c6ce850f02be087c2c9415f8b7606741248446810f15442a380870456057c1218117822e04720afc0870a8e034c2cb408784560e2c2c5808709e6069c0af40878b76135c26c808703ee262a0bac37d088d021e1158473036a16ec2a885bd0a8e16cc11f9079010e05d42e1848d0c0214745b9422b871606d410fc619011507ee2a385b30b221892077c0ef03f5034e0da80d2843303ac81141fb870a0eda0eec389209501be26b84d91ec601bc83341d989ae13642968f610a5506f603c8596822f16f426b84dd022e06f20e8c5470b2902e65928b2b0171047608e8b4e836f3d8402883ea834f06a40d38386836b06dc0da84b70b1e151c71b81fa83973d3c23f41b7836a12dc25c838a836b40642598547036a06742c941b58a8e3daa0d3c5bd09ae137414182211fbd045e08b82128173001c5928b6d15fa2c5c578843b017105c6598838682c313cc0afc5b30b52123a0aec1f91e35046e14e811a8283001c193854f0a8e2812096c1db03b22d3208ec00709ae2b7c59d821f16e9046e2a885471fca0bfa08bc007064e151c26e81f503b903d65d48b99094a2cb200bc5bd09ae13740d48619002d034e15081a9024502ee1858b60800701ac00183b2811b2cd4582816102ce2c7c6238aea804f3fec596402186ca0d34748840c803b009400e8023041e100a00cc3cb1fd9003600c8021027e00343b18f1300e60bbc0468027001a33f4046c021003206d409f87631e260bbc25a84490b7e0b02013c0f500790086046800d004e045c00c8027001a02ec0108f1301a6050c23082ef1c1e03d62db82c081d3177c7c885f0811b02ec2ff80e9090601cc04686210c3e0bdc0d485a502e502360068019011a009a074c0190042009a069d07f09f502ee00c807305f6009c006808d9e263bfc04640278892009c784800d00e602ec2ee83e8817705cc041c08300e63c242a2804e809b160c7b54019803201340068073054a12d467e803d0b6e0aea026c01900e602ec069801909f20134006817101d203d200cc0190d1e0a9200cc17320420034039804d0bfe046c020875f05ee187c0d4801f00323bda08dc173010601cc026800d0a6623b428f8f0881eb003427c83e881d3141c243907e8177013400688ed090602ec265847b01d21d7a05dceff1e11013629f811b009a03d408e404d8176013408ec4f9017614fc006804101ce02360208cfd185631dc2868c49173a3d1c11584eb0cf60eb4677808d19e61bbc1b580d9081d046e0068cfc81eb12d415240bb8a7e003466a8cc7060a33a2047c4eb0081023667f84a519e501c609680aa804f16d42dc85bb07850036006802705f20034013859d0b0e05cc014c3611e1211242dc85bb0b49009e006808d00e200342c3802700e64014014851504320bec1e6861705c610b42198fe7063100a6039802700e2003407385731e8e020c11b82690176057c2a28431009e113c0db846319a238240144027804e12cc038800d0b0e0d8403990051e1211242dc8812804f01c400685870c7a19142ff8615200a009c23a8559049605da038c00d00e2023652782a480e3023408e8d9500e213e428d408d801a05cc25d804d9f720a92013d0050b4900360068027085a3c246d48d4f0eea10cc7f3837b06be0ea413b81cb07f607446d282b8804f03d40138661027e11242df905d0581009e00680f500e60a9426182bb098205042df827f050201447b08e51089e0d0425f80270a66023c046835f08da0bec02640f580e6046c7b78173064a009c2ee80f50286417208ec4f90529046e039817301a7009c20b407180e60bec0b9808305c501362d38ce4801b0034026806d0bfe15ac30a8643091610b423a8f091fce0ed4190868f02ee093c15f406d891e3c24259849080bb16144b88436809b0134301842d1a6a153c1d383a900ba3f9c30a831880bb10b436f853a809b0034247864309150036006858b00ba13cc026856d00da3b8c2598361089216e42d2406d801a162c02e84f3009a15b431e86450bfe216430a85a480bb013402e84b31dc617ba02ec04d001a18f42b680730c8a17fc42c8615102601740d481a680bb15b4037806d00ba0fac1e2811b1025013664c81731ec200347958fb50549003600684bb0be6107403c8f63054900a61d782c700d50036006807100523b8c20d84b3009a034c1d0404d809a17a2014c63d00e200a42b686450bfe216430c8615204201cc2ed411b85ca0d72038c63d00e2190c60e407180520034038853a81a715b41e3859680e301342ff8615085e3bfc08d802b004610c480c831880530f2c2f9400d8ada165c25b841d001a3d8c15f400d805215b42cb83bd078e0f2c25b83ad0c7a19142ff88590c32185470f864101a640842a28505037a00345cd8812805315b42cb84b70a7615b42cb83c707960eb430c8615085e046c08e8fff005201c47ea8fd302ba00322f9c56d0b2d0036636800d18e916960398812801b319c632800d179d0e862b685a507ad00be017839b13c1) (ReplayFast.packedGroup 6 0x29aa049ca6f0c7a24141228073048e0bdc0c0809300e62774539824512ae080c0ac8a1114360c042b383ab013629144b6825b044a0c5413c418194e6056403989dd0602090c685415994e605644cd8755048e1864482807313ba0c0430b82790f26194c18781810296024a0acc07313ba0c0412289570bbe0b1c79185cb02b206bc5118a6a848b091c17a8244848f29bc134807313ba0c0413c878b0f2219343288ef114e209dc0498247048612aa123c073048e024c4ee830103f2291424b82830aea3c0a141c07313ba0c0413c87930ca6129c2e6899b1de6362213cc5df048e36da13bc07313ba0c043218ce884d318f453941af84de0c040d78e4684ab29c42e285df13ba091c34a424f850e0912126ca71048e09d41608ee1037e0c0416b8a6d12ae4124051424b86020fd4536824984ea3b820bfca710aca15744ab817f14d5091e2be858114da1ccc522417f82fe0916006890482ff09243bc8d6b1a5a05fc4ee8247048909265388ef114dd091e0498243892e07e452242418c861b9a050c4b7097612cc09c4061814201820b8c0a102e10136050804c81df028407740bd814202f202ec0a100b900be050802e847f028417841898142062211bc0a1055508ae0508582844702842bb421f8142148a10cc0a1082502de05080b683f7028413b41f981420b2a0fbc0a107f507ce05083e283db02841ed41dd81420f020ecc0a104f1075e05083b683a302841cd4077814201da047c08f19f9072e2588cfc837b152425441ad8abe06b20ddc4930f1106de26a8172836b10ac5164061809209e403041ad884e0e4474141a98d961e3c12a41a7801a234202fc64300bd06761e3848a832b10640c3401f803e426a00cc1bb02460064001c56f000506460fe82d282eb23bc0c88175003a1e2c1118a2683231254513801d11dd05d61808dd90e3a28e43998a1482e30f042c1859882c31084803415f896a11320aec021099105662ef817d1d420b620a0c2d50127024c03989de81271bc40a0899d108e241c05d82cb14d2024c5234141850e0034483413b850e003209cc021098d04b62138495095902e62ef8ee51e1a1dda02fc56b0bfe3e146dc848703ae176405c819080430084241805e811f023c286412792ce1b9c4d340218042106c2c4401d81760032001c0030039047600184448237000c4b84117800606b207ac00308a90396001901c81b7000c0ca40d380060ab205dc0030669019e00180668173000c1fb40b780060c62059c003048d02be00183cc8157000c7bc408d80063bda002c0030009022e00183628113000c828401f8006007a043c003054501be001875a80db000c2ac406180061702010c0210902017e03985dd02e501463b480b28073127420640278a9a164a010c06d09990006000890e802f0eec1f840118ba611c2003c5d308b9000e00190190a8e001c00b8a4f0379001e05790188007000c02f8061004211941a2400380222cb40448027004241c4755800700ee0e1401084d909ae0044755847d175603d40014007800e004423e8bab06de00e4093813d02862c045b08b1101e607a405540278022008426c84d7004e000c5968ba109462ea2013c02700222eaa013c0270b16005a013c0210022405c26c84d7165a2e845cc8089026e2e5c1be8df3066e419c5a3812d0a8100860288021097a005a010c011000e0c9c1e98051093e136426d8b2d17320224037802106f60d7c58883df0a1e04ac043818720fe149483b8026810f001c1b580890d261bbc206402180222ea45d5800717320dac24f854717260c5c1f08597081a008437f85010cd22d1c12680b715ed01be00884d709b206741c48b5720ce02ea028c051082a0cb2028c011098d005e5d780119fd2014400b808703f6401400b8087035200440da813b00de2e0c279848a810f021c0da808a810f2ddc028c017002206d48228017002205740288087036a02342c8901f03f201aa046c017002205740288087036a2ca4035821f203d014604380170b76056200bc011036a005c09c85470b2e005c0da81b6802f01440698619035202e409180170119034e00b81d08173005c1894087802206d42dd904b06f6113a00bc011036a077400880510a8e16cc115862508e616ec043801701b6111a043cfdf070d01be008854f0b76072a028c011036a01bc09c805102c101be028808700de023600881710aa2151c121811c810f00440da806f03a2014426b811b0c8a021c1538f36810f01442a385510482140a037c051036a0e2c2c5814080a306d400885bb1fc2029a008c01100a206d410c4051802206d40438051035201bc08b81b5036e0042037c5470352048c0db859680a3021c2a8854700de090c08b806f00a2162c0b040518a8e00440da80510b3101be2a380d30b2e00440728087036a16ec2a885bd00de084c8089079014d021e008808703a218f48234087802206d4043805180a20ba2043c54703b21662008c1b5010e02e40af80110bae02340d481f30b422e8c0d485a109ae13640fd859d1652000c5ba408d836a021c05c801116ee16440a04011810e0d242de817502d202342dd85b305ee00442a885bd05d905d60da85bb0641057e2dd819d02b305d419b408d810e0d242de81ed02d206a405c81b5000e0c9c26b815f034e16440468159051623320d3c1a9036a)))) (q (q (ReplayFast.packedGroup 6 0x31746248b7919fa00640348bde812f31740338c2b16f2035c67e408980ce022403c808e81130fbc63b80970112036c5ef4089875a31240338c2b01e604a408f86771c462de40098c0319fa0ef41e480890391025e06c809681b713ac67e40d99aea0e140338c2b18921194755814310d6392414382b7032e0af2068c4a119fd019e0338b791eee03fc07a8b7c80d314e433b8e23025601ec0348153075a119c245406798ee33fc033849f094a128c679818319ed019e0688b7900cd03460ae8140813f034404f8bde81af0064285401790b6005c1bf83c7084642141fe40cb896a33f2061c0c319f9027666a81e1013a3292061c021028102ae0f08cd4813f2de406c80d7019633cc6638c0320fe36742bd83bf0111027666a8b7903b607940f48cb3198e34046cf80da813305bc601409586ce0db4678831b19dd024625c8cfc810b160424b83ec80fb177c2e582c704de173429b82dd021e0a3a035c1f90a390196035849711fd018e0e98d291dc209641ad80c103ed016e6ff8398807701cc472403981ee04ba01bc92b00222462019c4b9004100c6131829e802b098c10486bf056e0942008c00d006201cc47488d50486109c26f8477002224d400a88bf006617fc01b81410b4600e46f081bb0156240a01cc2c70d6e1c1c3b48caf087a138c235403788363f42019c8e911aa24dc49a826f0aba0acc15785e112063a544984015926a1f1c3e183ad0342158400a90a8806301cc47488d504de090c21384df08ee00442fd8467006222fc40d851d126a00cc49b8643072900ce267861109120ac42f386968063004435484670a3a00041ec401b8bf6006a00ac063040609bc21384cf0bf6097412f8015087e00ec197832b0d761adc04c86b11ad61a5c086816305c20254019814d0cca1a940a7401584be09740318561060a0b1476980990d960cbc11440118486001e0038011001a23a2008c0c306620e44018824b041a0054390871f0e461c2c3c180390886004449b4015806208347bf80c280230bcc2bc903c800f0054125800709c600443838037144223cc01cc42709d900de00887070de6005400384e30496067c270803704de00c410d85d50722090c2138ee909da04cc21e83b101aa0dd43e386571c46414c04e807d0d390046121824b002a09bc003803709c2067c27180391bc21d9c84785d5099e17ec21386970022109c1c885d50f8e24dc6eb87810efe1bdc38583b11dd204cc21e8373094203542f280fc8023092c13785d5099e17ec2138697002a001c01c8de1211e1d9c1c884e10a2200443a684fd12623b7448183e5126a17940d640118496001c01c81ff006215e46f09041028e109c00a84e3049613840cd85d5002210f438686f71dd20244804401188a2004201ccd6b1bc2288447980850a86360a008c31d02f203040274007800e150c01c8de1002228846c188f2802300e400385430a6a092c1378031043600542ea82431bc2133c2fd84270662004411a8a95050a423c34b80f10e7e179437c870f076204cc06a822508bd00e6125873700722a541214007800e109c1214007800e092c39b8039152a243c4a58e07010900e635b826f14420bac4794007849635ac04288f3049635ac0428015099e17ec1c8855f0e9a243c1988011152a0a1420380070e7e0dd437c83b101aa0f9401c4031802a092c2ea84df099e17ec0a88065084e00c4413882312a2273c2b081a104de080c085805b02123964088822703ce0264019809f021a1994148818f0d4a1aec35b814d1c6a1a5c274832b029f19240b5865e821309bc0d084270baa1abc35c82df051a179c52040998216080c13781a10ac2109c2ea865b0c96199435180950212026411386af0d5a1c9c16f8d6b05c2053c0b584e903260cac323416b89fe071204cc10b0066027a04ac20304de06842b085d5031e02540a7809e80b7109c1ba836f01e100ce03d8397048900c626f815100ca00541258031093e05ac327805b0f8e00ca02dc1e703d20ce4474403386061cfc38782a902121754099855f07220cc437c83b1084e06840038375050a026411a807b00661cdc203864f099e3dd402d86810e0a0804206416b801a22fa018c51102d625cc01889551dba11a20b5c55f0342004412389fc82a3092c006890f11e622fc0d08deb046900561218015018700344794015884e092c2ea84cf0bf60e44198855f051205ac3b783f3069e1cdc39f8371094237843879041055204cc276807b0212030c43e80150e2e077a061c24b0ede1cfc38782a902120a2439b8de1208201ec198842709da05ac1f983910baa0d3c25083710abe133c2fd87c7002a1a14061864302a2018c14988be8187081406142019bc241041c885fb0499005606a80330dde199c206809d07ca0f843a684d304020052126c3e502a2080c3a6424b801a2352099c42706620aa4099843c848f080c13783310606139c21f8737060a09ca122c427040609bc65c82e08487003448741c78b92172c2e3899e8333071c0cc40f18ba603c421e422586121c520c0c9c70a6e264a0bfc1d101e9056631e890e807f107c01f41378b8e177c180826f058e17342cf8f230d0e06bc09b86d50ed2067c18682d901ae1464130409380e6024c0ac863d14e605fc12a8a6e82b305647d58a7282b3024c538807313ba093c4cd824d0496) (q (ReplayFast.packedGroup 6 0x99c25a80170712013409e816909ee05ca010cf950b261664115837d089900560c5818903d60262005c0910c8617fc00588ed04a6120c313806705ee15e40b080e50029002e00580910c86127c2ff8a9d123200340248067048228440198a2907fe024c7ca83310ad60c8c043827d177a2f9c5e3810709361b4c092400b80e6190c303800b0b02008400680270906189c01780cf007a07ec30e811b11fe14dc47a40278042003406188c88043002c2be80910c86019c1208a11090600cc2b5859901922a3c180809300420d5c68340219f2a00fc115400b8c86033400580b50196080c0058643019a019c24180930066284412083010122127c2ff8a271532174c01383310d961c3439c82db0b5a10f422880211df6245404d80f5011e0c7c01c8bc6804f069448a400b8c8603340338483012600cc5088241050e032c18080910bbe17246db878f0f1a1e2c3c98e350e161cac36386530ad60c8c00585ed08a200840bd80c70621002e2e48643093e1444013854b0b3611b412d8311061a01d42f58057001621c4416896480af080c39c82db00ae22ba066c00d01960c0404880cd122a15ac00686430bfe23b431381a711de0bdc485892709ca051c77581610d96039471a83590061033600686430c0e177c066802f0ab61392066c0930a6e0202065c0cb019a033e00686430906189c0e7803c819b003446e40cb8122190c03382411422120c064c8dd127e270c04d809313d60cc4321856b06462a3c5f440c784b61662048c6431d0202442b880330b2614a42cc8527031210140b840c3922a024c29b88dc8123190c2ec80910c8635d417986431aea01cc17b40ab9b2a02ac05940bd86021b3c0be40b5850e019c2418126815716fc13f810103d9029e2e285fd0a6235cc82c409f81a6029a003c007158501462ef8495093e109c1a885a3056a1724204812d037a0c1c028409d891a02b40a04099857a025e16782d100ed025617e80128123052c2b580330c4a16c417b406380c63b846948211042a0a041e84051801e0142047c371024242145f140898ada0f5a040c00d00f101ee0c08a3280f301e446481f9118a18f446a81a70346231a03cc63d11aa016408c88cf0afa00bc0d385df0746376c22c88c0805f234c0178c7900b100be0d380590c06050403c8485118e230c2168d4b0232233c11e88cd0bb2056c0ab822f005d01e66a78059834e01ec46188c50c7a235402c8141026a231a02cc07911a6120c314814b0c8616d42db8081074e3654044844903e60b9c17b846100b2058403b408980f2234c2418392810301e446984830c8615ac43f407b80f221644694079918a01e477181410c7a23540d3846f0e62231a03cc1a71186158c31e88d5118a16042ef85c51abe1a54460407185f6004a034c1f104320af2033c049040d01860fc838e80b3082c0cc4055838e0702019c4b10065013e0e6804e808b3624006404383b2018408b81d0806b16e4224401985320a7415d40178712075a009c013002e027c63b4017802600d460180cd198e03245ef80cf19e6031c00c8c4900ce30ac67e8123097208cc10e80171c920dda01ac01300aa031c00c8cf71892019c01a816f010241fc62e8cff19fa0f2c8468cf310b612841d24035802600646248067185604a45ef80d519e602440b78c5d0a1601ec67e811502a6216c233819c8027004c00c8cf7006a03446794035806a004c24f801919ee31240338c2b19fe128c63b8cfd01da005c08a813b06ed00d600c8cf7002633fc2508cf301c6128c63b8c4900ce30ac0798129006a011473a86770cf619c402c8df5008633bc42d83dd0276044a021c37f0085016600c8cf71892019c61580f30252114c02c81128087075404e813f00ed004e009801919ee31240338c2b01e60164555806903aa010c009805901561c0400c8cf71892019c61580f310b633f409785a3004204fc25c8cff19e601c460180df04da057a038c01919ee019c6158c49016a0f9c1b48cf080d3004c02c80788087004c02c8c4900ce30ac079803519aa01c400c8cf71892019c6158129013a216c0214059803233dc6248067185603cc094805906e20db41ba809519e633bc680808f017a335408f867d0cee1b0c33880691c920f5422b82cc80d3397c1e38cfc8027006467b8c4900ce30ac00986791ea9004e0338c2b189204a434887010026061c63b401399fa004c67984b90281004e00c8cf7002633c41b38cff07c21032009c01919ee019c615806919fa216c6249085075a0f3c5ef8089012e3174055866500260262055cc4900ce102c615409781e6425c70e8e748113006406140699892019c08a8c2a803331240338c2b0252006424f806918ee027c0ca8089012e33c2044c01900d2019c67f808f19e60104044805918ee027c24f8c49185603cc09483e109de047c601867b20fe1bbc0e1409780ce01a4286804101120dec04b818d01ce075c0558ca4812f01a40e48c76811300640448097039633ca04bc01900d231dc04f849f1892019c615812906ca0dac6788cef063606540348067008238cc67e408980d231dc04f80799892019c6158129006a011481340698196006600c8c4900ce30ac034838106f633c45ce8cef19e619ec376810319fd01a678c8c77003233cc0a084a519fd006600c807918ed00661c28089012e) (ReplayFast.packedGroup 6 0x960178055008614dc03c80bb00a2009401b8513007e3b740d1803c806f00940a0802f008614dc03c80bb00a209d42ef8301008e3b441fc400f802605040008055005e177c0018301006e016c288800f004a04dc03c8275017601440218039008f1dc43b48e351a5a1dbc6ec873b007600fc75a803c8073171c28883f90bda0b0c22882bd1be61132007c5110002004c0a08055005e177c0018301001e162c29385210a5200fc2be8dd901461e340df872b05b201e413a802f03120af402181390586172403a400f8002015401785df001e002c05d8cc300a200e43b48d2d0e76031401e4039870600040098141001609d42888055005e177c02380f50862005401c404780260504005800104ea144402a802f0bbe00e427a818b00d100e60ae804308a217242f640138002127c02c800b000600bc180805500f6144405d806b0172010a000c003007200042ef83010686029c137807903f2004c023820904c609447c081bf11fa028c1fa85111d5e23ea023c0030072085c000c013000218ec000805d00c62522000c63d000100e600980c5000618f449a830111fe00e40238078807309bc2e880390665011e2c080bb122a12643ae890a802718f4007800300ae004c000830101423392009c0570025009e31e8012800707e431e88e9004e235c02388d91ba223740018603011a0e9c1d488e50bbe073c69987791a5a07dc03e400391b218f4474802711ae011c6e888dd000605040e7800f014202aa013c0030282009c20888d8804f011c4728003028218f477188e911ba177c03f4003800618f4474400391ca011c46d85cf00ee2364257846f004e1e2c001864d1cc222c203bc8db008e01dc3b988dd085a180c24f81cf1a96353c00d856d01f202bc05b40778bbe2392001c8e50bbe011c46d877311ba0e74301807711b2022c001820b01f208fa03fce8d11b501f639d80b311b90176039802f126a1714487805d0016330c05d82751d5e0c9c1c18919084e18343bf870b087a110422885a3020a057421a81888003000402c407b938a003a013c027017601ea013c9c3004e18f44e7855703f226fa03dc00d11ad01de24b833e80eb1144074407180e6003a009c0590025001e83b800680db0e240a18076800f001c04f4067800e0272032c0071c21017e003823880bb001c602405b800e1ef202cc0070c89015e00382fc80ab001c4994051800e245a026c0071179011e00388e68087001c486403f800e24ba01ec007120100ee00388f0806f001c3e04033800e1232017c007126d009e00389cc804b001c4944021800e0bea00dc0070921005e003848e802311841a9844c801f001c04a400b80e2001e039800b000e003401785ff01ea10c40db400b8016003a003c6010016050400b8011000e00943cc8795117601444594017800e009401788b48023001c01288be800f001c0ac8017000e00bc2ff809300e6125446d8429002203d4212878903f223d2008c00700e6236c4638021017a018c5414007800e008403c800b005e17fc03980f5086206dc007cf610d1e0182003c00f000e18040058141052e1c8c3c889350b0218dc01d4007800e1aa447f400f8c7a00bc48a89190bbe008403c802f001600dc3c6872b0eaa0d1a003c02f000e24544758021007a237431e8919087207e447b400780e600fc2138017000e003c4c487230f2212541808dff00c601fa003c027002e18f401f8567008e080c00d8329000e0084008401b806626e400d81f9133100ce0108ac9003607e45324027807e005c019863d001624d42d1833b004d00ce213800f092a26241808723049200ca01fc00b0a7a1e8c47787a70c7a0144479403d805e002c1388078802300444db4025805e002c012800d0102050401086e10c7a07e428e8935122a239447f8429052e242a012c5790bfe0094036802d841e082c0bf40259eae00bc005802d0bfe0bd4012817e805b0e7c2454025805a0094021402f81762164026803d0602005c316802f0016003402c802104de00fc03288ff03521604200838d0df616ac0428147016205e2026c155003a005c01e802f10b2236446b88e5026a236a023c98d0042283a01ec0bb003a18f4017803d00b100fe0ba8a40807b008449a40338f2209ea00dc4d10afe006a010c63d00c60a1c006800b028200cc2ef8021006e1e343958d3108b60b6416383470d721e3c3a4878b00e600f42be80470a2e236c2e6818500f900f616385df0b96244c3dc807f073209bc2e681af06960a3c0c281e3036900de039800b00d6018c02d8ee480670084143800d0016050448c82c7121e00dc2d185710bb208ec38f8297004f07e448140219abe008400b8287001a216401388db11ae04d446c802f8ad60172013d0a70b3d008600b82c7050e00340058da910b23c24815907103f223cc00589030a5e10041168cda802f0504005c6430c76017c0138017012201cc005800d00f2236c484890b0f561ebc09b400b802e01cc0488055004e002c213802f004201e401988e5060209bc47285af0073178c031892c8067005c03c800b004e02442ef82c70a6e0b2447088d90abe0cc439983b8805f01cc0138017012201ec006807911ae1e8c47787a7026d009e00b800b08ce024400680368043003400bc64300ce00cc120800b08ce02442b580a904ea164c2cc802104ca))) (q (q (ReplayFast.packedGroup 4 0x18f40068059001e001c0178024801f18f402c8005001a09d400e800f0036017c3af80bb0065006e02c858d1ced003e00e863d00b2001402b800d04ea08c4032826b02d21d7c00782d101de33242a580890035007600281410c7a016406e80ad00ae0034013844b0362051406e801d0159009e00682d1059e007611b801a800b009c0068275000a084c1688049002601cc00e84610006025c014851b20c22dc400f4029801a088410981f50026000c0ee84b3002e01042b680e70b3100860528016803b113401a80730026003413a80050442084c0fa82d10092077409c818b004209b4278801d0ade15b40dc806f002e15140b2401d8052002a002c00d04ea007401a80050575007683b800a800f01640a0801d000e2ec2017c0d301e9009605d8066800301cc0004021827e0642009cd5f002500765da8b3709462e9a009c01d0001003e0fe806c8017003413a8173008a05e416080030182013a001c68f00061184260818b012e002a001c00f1b8e000a007c68f001e03ac23081d6801f1a3c00784610311003e16781ef000600841068dbb02de095a001c68f098201c2000c63d001e004c0a08003000200bc1808055008614dc03c8049017601440128eaf009a15a4278805303661b4401f816d00760cf420d8d8900c206242cb80e102ed) (ReplayFast.packedGroup 3 0x1cc02b800f08c2000c2318223097a13042b780a10026003413a8049023a154c2cb80110056008c00580fb086a087c02580bf0a122cbc5ac8b0316262be45a481310011004684d8172801f00140398057001e006c018400f800a05240064003800e004c0068275000603d4218800f089a057400a801106f20d5426280170032006e041800a8033001403980570af6004c00680490356002a007c00700e6003400180f50862004c13a8461002a06da001c00d04ea0aec003803508c20034002807300ae00640098003012e2c1c59b8167176200845764007800a0034003807300ae18f402c85b101da3d8c6c4400780e6)) (q (ReplayFast.packedGroup 1 0x1c0398057001e11842318223001a002435f829b008900262aa802c8007001c0078003098201cc009800d0092002422785b9003e05ca004c005000e) (ReplayFast.packedGroup 0 0x8003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25650 : (runProg 6 (evenMask 217) (s25650,get4 s25650 0) p25650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h43 h46 h64 h78 h79 h87 h91 h96 h106 h107 h111 h120 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u75 := (R u107 (R u91 (R u79 Z538 79) 91) 107)
  have u15 := (R u79 Z705 79)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u91 (R u87 (R u79 Z1596 79) 87) 91)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u87 Z2836 87) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have good : Claims4 f s25650 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4401,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1030 53),(R Z5574 u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2032,(R (R Z6992 u30 30) u95 95),Z2032,Z2032⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z202 65),Z4674,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5778 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2376,(R Z7467 u64 64),Z2376,Z2376⟩,Z3441⟩,⟨⟨(R u65 Z430 65),(R Z4857 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1557 32),(R Z6154 u46 46),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2623,(R (R Z7768 u30 30) u64 64),Z2623,Z2623⟩,Z3691⟩,⟨⟨(R u32 Z774 32),Z5186,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u68 Z1859 68),(R (R Z6598 u64 64) u95 95),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2820 53),Z3877⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4502 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1097 u30 30),(R Z5671 u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u120 Z2076 120),(R Z7108 u30 30),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3204⟩,⟨⟨Z251,(R Z4723 u124 124),Z251,Z251⟩,⟨Z1328,Z5830,Z1328,Z1328⟩,⟨Z2459,(R (R Z7522 u30 30) u95 95),Z2459,Z2459⟩,Z3496⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R Z4887 u78 78),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R u65 Z1698 65),Z6294,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2693 120),(R (R Z7847 u64 64) u111 111),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3738⟩,⟨⟨Z882,(R (R Z5379 u106 106) u124 124),Z882,Z882⟩,⟨(R u117 Z1909 117),(R Z6674 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2918 57),(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4561 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1125,(R Z5706 u124 124),Z1125,Z1125⟩,⟨(R Z2161 u46 46),(R (R Z7198 u46 46) u75 75),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R Z4785 u78 78),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),(R Z5860 u124 124),(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123)⟩,⟨Z2499,(R (R Z7648 u30 30) u46 46),Z2499,Z2499⟩,Z3585⟩,⟨⟨(R u68 Z590 68),Z5108,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1761,(R Z6386 u46 46),Z1761,Z1761⟩,(R u53 Z2734 53),Z3783⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R Z5522 u106 106),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z1955,(R Z6744 u46 46),Z1955,Z1955⟩,(R (R u121 Z2945 121) u123 123),(R Z4043 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4630,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1205 u23 23) u56 56),Z5746,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u107 Z2273 107),(R Z7376 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3359⟩,⟨⟨(R u68 Z366 68),(R Z4820 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1472 u30 30),Z5998,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2573,(R (R Z7733 u30 30) u95 95),Z2573,Z2573⟩,Z3629⟩,⟨⟨Z653,Z5165,Z653,Z653⟩,⟨Z1818,(R Z6518 u46 46),Z1818,Z1818⟩,(R u53 Z2760 53),Z3837⟩,⟨⟨(R u4 Z984 4),(R Z5546 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1982,(R (R Z6852 u46 46) u95 95),Z1982,Z1982⟩,(R u57 Z3001 57),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4410 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5579,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R Z2053 u56 56),(R (R Z7049 u46 46) u75 75),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u65 Z212 65),Z4689,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1296,(R (R Z5786 u106 106) u124 124),Z1296,Z1296⟩,⟨(R Z2395 u106 106),(R Z7478 u64 64),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3456⟩,⟨⟨Z450,(R (R Z4862 u78 78) u106 106),Z450,Z450⟩,⟨(R u32 Z1614 32),(R Z6178 u75 75),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2649,(R (R (R Z7793 u46 46) u64 64) u95 95),Z2649,Z2649⟩,Z3708⟩,⟨⟨(R u79 Z791 79),Z5333,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u68 Z1864 68),Z6610,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u120 Z2901 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4514 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1102 u30 30),Z5686,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2093 57),(R (R Z7133 u30 30) u46 46),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3208⟩,⟨⟨(R Z276 u78 78),Z4729,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1332,Z5837,Z1332,Z1332⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7557 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3505⟩,⟨⟨(R u4 Z548 4),(R Z4892 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1717,Z6326,Z1717,Z1717⟩,(R u120 Z2705 120),Z3753⟩,⟨⟨Z890,Z5396,Z890,Z890⟩,⟨(R u117 Z1917 117),(R (R Z6690 u46 46) u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2922 57),(R Z4006 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4566 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1156 87),(R Z5715 u106 106),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u111 111) u123 123),(R (R (R Z7256 u30 30) u64 64) u75 75),(R (R (R u107 (R Z2238 u75 75) 107) u111 111) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u111 111) u123 123)⟩,Z3321⟩,⟨⟨(R u4 Z335 4),(R Z4791 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1412 32),(R Z5867 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2503 u111 111),(R (R Z7656 u46 46) u95 95),(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3593⟩,⟨⟨Z606,Z5130,Z606,Z606⟩,⟨Z1765,(R Z6436 u46 46),Z1765,Z1765⟩,(R u117 Z2739 117),Z3789⟩,⟨⟨(R u91 (R u87 Z948 87) 91),Z5527,(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨Z1964,(R Z6769 u30 30),Z1964,Z1964⟩,(R u57 Z2949 57),Z4126⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4646,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u120 Z1221 120),(R Z5761 u106 106),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2316 u46 46),(R Z7424 u30 30),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3382⟩,⟨⟨(R u68 Z373 68),(R Z4825 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1496 u95 95),Z6022,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2585,(R (R (R Z7740 u30 30) u64 64) u95 95),Z2585,Z2585⟩,Z3641⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5171,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u4 Z1828 4),(R Z6538 u30 30),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u120 (R u117 Z2780 117) 120),Z3858⟩,⟨⟨(R u4 Z990 4),Z5559,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1995,(R Z6862 u64 64),Z1995,Z1995⟩,Z3062,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4418,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5586,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2058,(R Z7072 u30 30),Z2058,Z2058⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨Z228,(R Z4698 u124 124),Z228,Z228⟩,⟨(R Z1313 u30 30),Z5818,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z7484 u46 46),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3471⟩,⟨⟨Z461,(R Z4876 u78 78),Z461,Z461⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z6218 u46 46) u75 75),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2666,(R Z7811 u64 64),Z2666,Z2666⟩,Z3715⟩,⟨⟨(R u1 Z817 1),Z5356,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 Z1879 53),(R Z6626 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u120 Z2905 120),Z3885⟩⟩,⟨⟨⟨Z35,Z4534,Z35,Z35⟩,⟨Z1113,Z5692,Z1113,Z1113⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7148 u46 46),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R Z3232 u64 64)⟩,⟨⟨Z281,(R Z4754 u78 78),Z281,Z281⟩,⟨Z1337,(R Z5844 u124 124),Z1337,Z1337⟩,⟨Z2491,(R (R Z7588 u30 30) u95 95),Z2491,Z2491⟩,Z3531⟩,⟨⟨(R u4 Z557 4),(R Z4897 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1729,(R Z6338 u111 111),Z1729,Z1729⟩,(R u53 Z2723 53),Z3759⟩,⟨⟨Z901,Z5401,Z901,Z901⟩,⟨(R Z1945 u46 46),(R (R Z6700 u46 46) u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2931 121),(R Z4018 u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4584 u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z5733,(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨Z2242,(R Z7306 u64 64),Z2242,Z2242⟩,Z3337⟩,⟨⟨(R u4 Z345 4),(R (R Z4796 u78 78) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1423 91),Z5958,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7693 u30 30) u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3611⟩,⟨⟨(R Z620 u15 15),Z5137,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1790 u43 43),(R Z6456 u30 30),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u117 Z2748 117),Z3805⟩,⟨⟨(R u91 Z958 91),(R Z5532 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1970,(R Z6789 u46 46),Z1970,Z1970⟩,(R u57 Z2953 57),(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4655,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1253 57),(R Z5766 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2321,(R Z7448 u30 30),Z2321,Z2321⟩,Z3413⟩,⟨⟨Z387,(R Z4847 u78 78),Z387,Z387⟩,⟨Z1533,(R Z6062 u30 30),Z1533,Z1533⟩,⟨Z2607,(R (R Z7753 u30 30) u64 64),Z2607,Z2607⟩,Z3651⟩,⟨⟨(R (R u79 (R Z753 u75 75) 79) u111 111),Z5176,(R (R u79 (R Z753 u75 75) 79) u111 111),(R (R u79 (R Z753 u75 75) 79) u111 111)⟩,⟨(R u4 Z1836 4),(R (R Z6556 u30 30) u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2784 117),Z3862⟩,⟨⟨(R u68 Z1006 68),Z5564,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2007,(R Z6873 u64 64),Z2007,Z2007⟩,(R Z3075 u64 64),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4486,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),Z5662,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u120 Z2068 120),(R Z7085 u30 30),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3200⟩,⟨⟨Z244,Z4706,Z244,Z244⟩,⟨Z1320,(R Z5825 u124 124),Z1320,Z1320⟩,⟨Z2415,(R Z7502 u30 30),Z2415,Z2415⟩,Z3488⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4882 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1680,Z6262,Z1680,Z1680⟩,⟨Z2680,(R Z7833 u46 46),Z2680,Z2680⟩,Z3732⟩,⟨⟨Z859,Z5372,Z859,Z859⟩,⟨(R u117 Z1900 117),(R Z6658 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 (R Z2909 u119 119) 120),(R Z3979 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4548,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1119,(R Z5699 u124 124),Z1119,Z1119⟩,⟨Z2140,(R Z7166 u64 64),Z2140,Z2140⟩,Z3237⟩,⟨⟨(R (R Z307 u15 15) u23 23),(R Z4762 u78 78),(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z5852,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,⟨Z2495,(R Z7644 u30 30),Z2495,Z2495⟩,Z3566⟩,⟨⟨(R u68 Z583 68),Z5081,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1738,Z6354,Z1738,Z1738⟩,(R u53 Z2728 53),Z3776⟩,⟨⟨Z913,Z5411,Z913,Z913⟩,⟨(R Z1950 u46 46),Z6737,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 Z2940 121),(R Z4031 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4623,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z5741,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z2258,(R Z7356 u30 30),Z2258,Z2258⟩,Z3352⟩,⟨⟨(R u4 Z352 4),(R Z4815 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1464,Z5974,Z1464,Z1464⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7719 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3618⟩,⟨⟨(R u79 Z639 79),(R Z5150 u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1803,(R Z6480 u46 46),Z1803,Z1803⟩,(R (R u117 Z2752 117) u119 119),Z3823⟩,⟨⟨(R u4 Z976 4),Z5540,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1974,(R Z6829 u30 30),Z1974,Z1974⟩,(R u121 Z2977 121),Z4170⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4668,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1270 121),(R (R Z5771 u106 106) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2344 u111 111),(R (R Z7457 u46 46) u95 95),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3425⟩,⟨⟨(R u1 Z404 1),(R Z4852 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1548 u96 96),(R Z6088 u46 46),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2611,(R (R (R Z7763 u30 30) u46 46) u111 111),Z2611,Z2611⟩,Z3677⟩,⟨⟨(R (R (R u79 (R Z757 u75 75) 79) u95 95) u111 111),Z5181,(R (R (R u79 (R Z757 u75 75) 79) u95 95) u111 111),(R (R (R u79 (R Z757 u75 75) 79) u95 95) u111 111)⟩,⟨(R u68 Z1851 68),(R (R Z6568 u30 30) u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2788 117),Z3873⟩,⟨⟨(R u68 Z1013 68),(R Z5569 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z6879 u46 46),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4384 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4402,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1032 53),Z5575,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2035,(R (R Z7000 u30 30) u64 64),Z2035,Z2035⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z206 65),Z4676,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),(R (R Z5780 u106 106) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2377,(R Z7470 u46 46),Z2377,Z2377⟩,Z3445⟩,⟨⟨(R u65 Z431 65),(R Z4858 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1579 u15 15) u23 23) u27 27),(R Z6156 u46 46),(R (R (R Z1579 u15 15) u23 23) u27 27),(R (R (R Z1579 u15 15) u23 23) u27 27)⟩,⟨Z2634,(R Z7771 u95 95),Z2634,Z2634⟩,Z3692⟩,⟨⟨(R u32 Z777 32),(R Z5190 u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u68 Z1860 68),(R (R Z6600 u64 64) u95 95),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u120 Z2896 120),Z3878⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4509,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1098 u30 30),Z5680,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2078,(R Z7114 u46 46),Z2078,Z2078⟩,Z3205⟩,⟨⟨Z264,(R Z4724 u124 124),Z264,Z264⟩,⟨Z1329,Z5831,Z1329,Z1329⟩,⟨Z2461,(R Z7526 u30 30),Z2461,Z2461⟩,Z3498⟩,⟨⟨(R (R (R Z518 u15 15) u27 27) u43 43),(R Z4888 u78 78),(R (R (R Z518 u15 15) u27 27) u43 43),(R (R (R Z518 u15 15) u27 27) u43 43)⟩,⟨(R u65 Z1703 65),Z6302,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2698 120),(R Z7848 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3739⟩,⟨⟨Z885,(R Z5381 u106 106),Z885,Z885⟩,⟨(R u117 Z1911 117),(R Z6678 u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2919 57),(R Z4001 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4562 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1126,Z5707,Z1126,Z1126⟩,⟨(R Z2162 u46 46),(R (R Z7228 u30 30) u75 75),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u79 Z322 79),(R Z4787 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1394,(R Z5861 u124 124),Z1394,Z1394⟩,⟨Z2500,(R (R Z7649 u30 30) u111 111),Z2500,Z2500⟩,Z3586⟩,⟨⟨(R u68 Z592 68),Z5109,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1762 u106 106),Z6394,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2735 53),Z3784⟩,⟨⟨(R Z941 u27 27),Z5524,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1957,(R Z6745 u111 111),Z1957,Z1957⟩,Z2946,(R Z4045 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4638 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u120 (R u87 Z1212 87) 120),(R Z5750 u124 124),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨(R u107 Z2275 107),(R (R Z7394 u46 46) u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3373⟩,⟨⟨(R u68 Z367 68),(R Z4821 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1479,Z6002,Z1479,Z1479⟩,⟨Z2576,(R (R Z7734 u30 30) u95 95),Z2576,Z2576⟩,Z3632⟩,⟨⟨Z654,Z5166,Z654,Z654⟩,⟨(R u4 Z1822 4),(R Z6530 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2761 53),Z3840⟩,⟨⟨(R u4 Z986 4),(R (R Z5548 u106 106) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1984,Z6857,Z1984,Z1984⟩,(R u57 Z3010 57),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4412 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1056 117),Z5580,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2054 u56 56),(R Z7058 u30 30),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u65 Z214 65),Z4690,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1302,(R (R Z5787 u106 106) u124 124),Z1302,Z1302⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z7479 u46 46),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3458⟩,⟨⟨Z453,(R (R (R Z4865 u78 78) u106 106) u124 124),Z453,Z453⟩,⟨(R u32 Z1623 32),(R Z6186 u75 75),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2660 u119 119) u123 123),(R (R (R Z7795 u64 64) u95 95) u111 111),(R (R Z2660 u119 119) u123 123),(R (R Z2660 u119 119) u123 123)⟩,Z3710⟩,⟨⟨(R u79 Z793 79),Z5335,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,(R Z6614 u46 46),Z1871,Z1871⟩,(R u120 Z2902 120),Z3882⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4526,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,Z5687,Z1103,Z1103⟩,⟨(R u57 Z2102 57),(R (R Z7136 u30 30) u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3209⟩,⟨⟨Z277,Z4730,Z277,Z277⟩,⟨Z1333,Z5838,Z1333,Z1333⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7560 u64 64),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3517⟩,⟨⟨(R u4 Z551 4),(R Z4893 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1720,Z6330,Z1720,Z1720⟩,(R Z2716 u124 124),Z3756⟩,⟨⟨Z891,Z5397,Z891,Z891⟩,⟨Z1919,(R Z6694 u46 46),Z1919,Z1919⟩,(R u57 Z2927 57),(R (R Z4009 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4570 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1158 87),(R Z5716 u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u123 123),(R (R (R Z7289 u46 46) u64 64) u75 75),(R (R u107 (R Z2239 u75 75) 107) u123 123),(R (R u107 (R Z2239 u75 75) 107) u123 123)⟩,Z3323⟩,⟨⟨(R u4 Z339 4),(R Z4792 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1413 32),Z5868,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2504 u111 111),(R Z7674 u46 46),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3594⟩,⟨⟨Z609,Z5131,Z609,Z609⟩,⟨(R Z1787 u43 43),(R Z6446 u64 64),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u117 Z2740 117),Z3799⟩,⟨⟨(R u91 Z952 91),(R Z5529 u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1965,(R Z6775 u46 46),Z1965,Z1965⟩,(R u57 Z2950 57),Z4134⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4648,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u120 Z1224 120),(R Z5762 u106 106),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2318 u46 46),(R Z7430 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3385⟩,⟨⟨(R u68 Z377 68),(R Z4841 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1498,(R Z6026 u64 64),Z1498,Z1498⟩,⟨Z2600,(R Z7743 u30 30),Z2600,Z2600⟩,Z3642⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5172,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u4 Z1831 4),(R Z6546 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u120 (R u117 Z2781 117) 120),Z3859⟩,⟨⟨(R u68 Z999 68),Z5560,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2000,Z6863,Z2000,Z2000⟩,Z3072,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4420,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5658,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u120 Z2059 120),(R Z7078 u46 46),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨Z237,(R Z4700 u124 124),Z237,Z237⟩,⟨(R Z1314 u30 30),(R Z5820 u124 124),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2403,(R (R Z7485 u46 46) u64 64),Z2403,Z2403⟩,Z3472⟩,⟨⟨Z462,(R Z4878 u78 78),Z462,Z462⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z6220 u46 46) u75 75),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2668,(R (R Z7812 u46 46) u111 111),Z2668,Z2668⟩,Z3725⟩,⟨⟨Z833,Z5357,Z833,Z833⟩,⟨(R u53 Z1881 53),(R Z6638 u46 46),(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u120 (R Z2906 u119 119) 120),Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4542 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1114,(R Z5695 u124 124),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z7149 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R Z4758 u78 78) u106 106),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1338,Z5846,Z1338,Z1338⟩,⟨Z2492,(R (R Z7596 u30 30) u64 64),Z2492,Z2492⟩,Z3534⟩,⟨⟨(R u4 Z561 4),(R (R Z4901 u78 78) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1734,Z6342,Z1734,Z1734⟩,(R u53 Z2724 53),Z3762⟩,⟨⟨Z905,Z5402,Z905,Z905⟩,⟨(R Z1946 u46 46),(R (R Z6706 u64 64) u111 111),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u121 Z2932 121),(R Z4022 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4586 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R u87 Z1178 87) u119 119),(R Z5735 u124 124),(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨Z2253,(R Z7333 u30 30),Z2253,Z2253⟩,Z3339⟩,⟨⟨(R u4 Z346 4),(R Z4797 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5962 u75 75),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7694 u30 30) u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3613⟩,⟨⟨(R Z621 u15 15),Z5142,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u107 Z1796 107),Z6462,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u117 Z2749 117),Z3806⟩,⟨⟨(R u91 (R u87 Z961 87) 91),Z5535,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨Z1971,(R Z6792 u64 64),Z1971,Z1971⟩,(R u57 Z2954 57),Z4158⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4662 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1254 57),(R Z5767 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2326,(R (R Z7449 u30 30) u46 46),Z2326,Z2326⟩,Z3417⟩,⟨⟨(R u1 Z389 1),(R Z4848 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1535,Z6070,Z1535,Z1535⟩,⟨Z2608,(R (R Z7758 u30 30) u64 64),Z2608,Z2608⟩,Z3671⟩,⟨⟨(R (R (R u79 (R Z754 u75 75) 79) u95 95) u111 111),Z5177,(R (R (R u79 (R Z754 u75 75) 79) u95 95) u111 111),(R (R (R u79 (R Z754 u75 75) 79) u95 95) u111 111)⟩,⟨(R u4 Z1837 4),(R (R Z6558 u30 30) u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2785 117),Z3863⟩,⟨⟨(R u68 Z1008 68),Z5565,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2010,(R Z6874 u46 46),Z2010,Z2010⟩,(R Z3077 u64 64),Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R Z5664 u106 106),Z1076,Z1076⟩,⟨(R u120 Z2070 120),(R Z7091 u46 46),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3201⟩,⟨⟨Z248,Z4707,Z248,Z248⟩,⟨Z1325,Z5826,Z1325,Z1325⟩,⟨(R (R Z2424 u15 15) u43 43),(R Z7512 u30 30),(R (R Z2424 u15 15) u43 43),(R (R Z2424 u15 15) u43 43)⟩,Z3491⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4883 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u65 Z1689 65),(R Z6278 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2681,(R Z7836 u64 64),Z2681,Z2681⟩,Z3733⟩,⟨⟨Z864,(R Z5374 u106 106),Z864,Z864⟩,⟨(R u117 Z1903 117),(R Z6662 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 (R Z2910 u119 119) 120),(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4550,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1121,Z5700,Z1121,Z1121⟩,⟨Z2151,(R (R Z7167 u46 46) u111 111),Z2151,Z2151⟩,(R (R (R Z3259 u95 95) u119 119) u123 123)⟩,⟨⟨(R u87 Z310 87),(R (R Z4765 u78 78) u124 124),(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),(R Z5854 u124 124),(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123)⟩,⟨Z2496,(R Z7645 u30 30),Z2496,Z2496⟩,Z3568⟩,⟨⟨(R u68 Z586 68),Z5082,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1744,(R Z6362 u30 30),Z1744,Z1744⟩,(R u53 Z2729 53),Z3778⟩,⟨⟨Z914,(R Z5416 u124 124),Z914,Z914⟩,⟨Z1951,(R Z6738 u30 30),Z1951,Z1951⟩,(R u121 Z2942 121),(R (R Z4038 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4624,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,Z5742,Z1182,Z1182⟩,⟨Z2259,(R (R Z7358 u30 30) u46 46),Z2259,Z2259⟩,Z3353⟩,⟨⟨(R u4 Z353 4),(R (R Z4816 u78 78) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1469 u30 30),Z5978,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7722 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3619⟩,⟨⟨(R u79 Z640 79),(R Z5151 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u107 Z1805 107),Z6486,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2753,Z3830⟩,⟨⟨(R u4 Z978 4),Z5541,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1975,(R Z6835 u46 46),Z1975,Z1975⟩,(R u121 Z2979 121),(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4670,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1271 121),(R Z5773 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2345 u111 111),Z7461,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3427⟩,⟨⟨(R u65 Z418 65),(R Z4853 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6098 u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2613,(R (R Z7764 u30 30) u46 46),Z2613,Z2613⟩,Z3684⟩,⟨⟨Z758,Z5182,Z758,Z758⟩,⟨(R u68 Z1853 68),(R Z6570 u95 95),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2789 117),Z3874⟩,⟨⟨(R u68 Z1015 68),Z5570,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2028 u111 111) u119 119),(R (R Z6880 u46 46) u64 64),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,(R u57 (R u53 Z3122 53) 57),Z4394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4403,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1033 53),Z5576,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z2051 u56 56),(R (R Z7005 u46 46) u95 95),(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z207 65),(R Z4682 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),(R Z5781 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2382,Z7472,Z2382,Z2382⟩,Z3446⟩,⟨⟨Z440,(R (R Z4860 u78 78) u106 106),Z440,Z440⟩,⟨(R u32 Z1611 32),(R Z6166 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2635,(R (R Z7773 u95 95) u111 111),Z2635,Z2635⟩,Z3696⟩,⟨⟨(R u32 Z778 32),(R Z5191 u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1862 68),Z6602,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 Z2898 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4510,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1100 u30 30),Z5682,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2083,(R Z7127 u64 64),Z2083,Z2083⟩,Z3206⟩,⟨⟨Z270,(R Z4726 u124 124),Z270,Z270⟩,⟨Z1330,(R Z5835 u124 124),Z1330,Z1330⟩,⟨Z2463,(R (R Z7530 u30 30) u64 64),Z2463,Z2463⟩,Z3501⟩,⟨⟨(R (R (R Z519 u15 15) u27 27) u43 43),(R Z4889 u78 78),(R (R (R Z519 u15 15) u27 27) u43 43),(R (R (R Z519 u15 15) u27 27) u43 43)⟩,⟨Z1706,(R Z6310 u30 30),Z1706,Z1706⟩,⟨(R u120 Z2699 120),(R (R (R Z7850 u46 46) u64 64) u111 111),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3741⟩,⟨⟨Z887,Z5390,Z887,Z887⟩,⟨(R u117 Z1913 117),(R Z6686 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2920 57),(R Z4002 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4563 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1127,(R Z5709 u106 106),Z1127,Z1127⟩,⟨(R u107 Z2217 107),(R (R Z7234 u46 46) u75 75),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z4788 u78 78),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u32 Z1406 32),Z5862,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2501 u111 111),(R Z7650 u30 30),(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3589⟩,⟨⟨(R Z595 u75 75),Z5110,(R Z595 u75 75),(R Z595 u75 75)⟩,⟨(R Z1763 u106 106),(R Z6398 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2736 53),Z3786⟩,⟨⟨(R (R Z942 u23 23) u27 27),Z5525,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨Z1959,(R Z6747 u64 64),Z1959,Z1959⟩,(R u57 Z2947 57),(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4640 u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u120 (R u87 Z1215 87) 120),(R Z5751 u124 124),(R u120 (R u87 Z1215 87) 120),(R u120 (R u87 Z1215 87) 120)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7401 u30 30),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3375⟩,⟨⟨(R u68 Z371 68),(R (R Z4823 u78 78) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1490,Z6006,Z1490,Z1490⟩,⟨Z2581,(R (R (R Z7737 u30 30) u46 46) u95 95),Z2581,Z2581⟩,Z3633⟩,⟨⟨Z657,Z5167,Z657,Z657⟩,⟨(R u4 Z1825 4),(R Z6532 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2762 53),Z3841⟩,⟨⟨(R u4 Z987 4),(R Z5549 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1985,(R Z6859 u46 46),Z1985,Z1985⟩,Z3060,(R Z4274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4414,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1058 117),(R Z5584 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2055 u56 56),(R Z7064 u46 46),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R u65 Z218 65),Z4691,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1310 u30 30),(R Z5788 u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z7482 u64 64),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3469⟩,⟨⟨Z456,(R (R Z4866 u78 78) u106 106),Z456,Z456⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z6194 u30 30) u75 75),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R (R Z2661 u119 119) u123 123),(R Z7807 u64 64),(R (R Z2661 u119 119) u123 123),(R (R Z2661 u119 119) u123 123)⟩,Z3712⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5339,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u53 Z1874 53),(R Z6618 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u120 Z2903 120),Z3883⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4528,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,Z5688,Z1105,Z1105⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7141 u46 46) u95 95),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3211⟩,⟨⟨(R Z279 u78 78),Z4731,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1335,(R Z5840 u124 124),Z1335,Z1335⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7563 u46 46) u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3527⟩,⟨⟨(R u4 Z554 4),(R (R Z4895 u78 78) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1723,(R Z6334 u46 46),Z1723,Z1723⟩,(R u53 Z2721 53),Z3757⟩,⟨⟨Z895,Z5398,Z895,Z895⟩,⟨Z1924,(R (R Z6697 u46 46) u64 64),Z1924,Z1924⟩,(R u57 Z2928 57),(R (R Z4010 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4578 u106 106) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1161 87),Z5725,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u111 111) u123 123),(R Z7297 u30 30),(R (R (R u107 (R Z2240 u75 75) 107) u111 111) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u111 111) u123 123)⟩,Z3331⟩,⟨⟨(R u4 Z340 4),(R Z4793 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1418 u27 27),(R Z5872 u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2505 u111 111),(R Z7678 u46 46),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3595⟩,⟨⟨Z618,Z5132,Z618,Z618⟩,⟨Z1788,Z6450,Z1788,Z1788⟩,(R u117 Z2741 117),Z3801⟩,⟨⟨(R u91 (R u87 Z954 87) 91),Z5530,(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨Z1966,(R Z6778 u64 64),Z1966,Z1966⟩,(R u57 Z2951 57),Z4142⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4653,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1235,(R Z5763 u106 106),Z1235,Z1235⟩,⟨(R Z2319 u46 46),(R Z7445 u30 30),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3386⟩,⟨⟨(R u68 Z378 68),(R Z4842 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1499 u95 95),(R Z6028 u64 64),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2602,(R (R Z7744 u30 30) u46 46),Z2602,Z2602⟩,Z3645⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5173,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u4 Z1833 4),(R Z6550 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u120 (R u117 Z2782 117) 120),Z3860⟩,⟨⟨(R u68 Z1002 68),Z5561,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2001,Z6864,Z2001,Z2001⟩,(R Z3073 u64 64),(R Z4302 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4470,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5660 u124 124),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u120 Z2064 120),(R Z7081 u64 64),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3196⟩,⟨⟨Z242,Z4702,Z242,Z242⟩,⟨Z1316,Z5822,Z1316,Z1316⟩,⟨Z2404,(R (R Z7487 u64 64) u111 111),Z2404,Z2404⟩,Z3477⟩,⟨⟨Z464,(R (R Z4880 u78 78) u124 124),Z464,Z464⟩,⟨Z1659,(R (R Z6230 u64 64) u75 75),Z1659,Z1659⟩,⟨Z2674,(R (R Z7814 u46 46) u64 64),Z2674,Z2674⟩,Z3726⟩,⟨⟨(R u65 Z840 65),Z5362,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1885 53),(R Z6650 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u120 (R Z2907 u119 119) 120),(R Z3977 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4546,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1115,Z5696,Z1115,Z1115⟩,⟨(R u121 Z2128 121),(R Z7151 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z303 u15 15),(R Z4760 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1339,(R Z5850 u124 124),Z1339,Z1339⟩,⟨Z2493,(R (R Z7629 u46 46) u64 64),Z2493,Z2493⟩,Z3550⟩,⟨⟨(R u4 Z563 4),(R (R Z4902 u78 78) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1735,(R Z6346 u64 64),Z1735,Z1735⟩,(R u53 Z2725 53),Z3763⟩,⟨⟨Z908,(R Z5405 u124 124),Z908,Z908⟩,⟨(R Z1948 u46 46),(R (R Z6708 u64 64) u111 111),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2933 121),(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4621,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z5737,(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z2254,(R Z7339 u46 46),Z2254,Z2254⟩,Z3341⟩,⟨⟨(R u4 Z347 4),(R Z4798 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1447,Z5966,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7696 u30 30) u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3614⟩,⟨⟨(R u79 Z637 79),Z5147,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u107 Z1799 107),Z6470,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u117 Z2750 117),Z3808⟩,⟨⟨Z970,Z5537,Z970,Z970⟩,⟨Z1972,(R Z6819 u30 30),Z1972,Z1972⟩,(R u57 Z2955 57),Z4166⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4664 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5768 u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2330,(R Z7451 u30 30),Z2330,Z2330⟩,Z3422⟩,⟨⟨(R u1 Z392 1),(R (R Z4849 u78 78) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1544,Z6078,Z1544,Z1544⟩,⟨Z2609,(R (R Z7759 u30 30) u46 46),Z2609,Z2609⟩,Z3674⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),Z5178,(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨(R u4 Z1838 4),(R Z6562 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2786 117),Z3866⟩,⟨⟨(R u68 Z1010 68),Z5566,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z6875 u111 111),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,(R Z3078 u64 64),Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4490,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,(R Z5665 u106 106),Z1082,Z1082⟩,⟨(R u120 Z2072 120),(R Z7094 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3202⟩,⟨⟨Z249,(R Z4721 u124 124),Z249,Z249⟩,⟨Z1326,Z5827,Z1326,Z1326⟩,⟨(R (R Z2426 u15 15) u43 43),(R Z7518 u46 46),(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,Z3493⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4884 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u65 Z1692 65),(R Z6280 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2689 u56 56),(R (R Z7841 u64 64) u111 111),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3735⟩,⟨⟨Z877,(R Z5375 u106 106),Z877,Z877⟩,⟨(R u117 Z1905 117),Z6666,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2914 57),(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4552,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1123,Z5701,Z1123,Z1123⟩,⟨(R Z2157 u46 46),(R (R Z7169 u46 46) u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123)⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R Z4766 u78 78),(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z5855,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨Z2497,(R Z7646 u30 30),Z2497,Z2497⟩,Z3569⟩,⟨⟨(R u68 Z587 68),Z5087,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1750,Z6370,Z1750,Z1750⟩,(R u53 Z2731 53),Z3780⟩,⟨⟨Z915,Z5417,Z915,Z915⟩,⟨Z1952,Z6740,Z1952,Z1952⟩,(R u121 Z2943 121),(R Z4041 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4626,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1193 32),(R Z5744 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2264 u43 43),(R (R Z7361 u30 30) u64 64),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3355⟩,⟨⟨(R u68 Z361 68),(R Z4818 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1470 u30 30),Z5982,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7729 u46 46) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3620⟩,⟨⟨(R u79 Z641 79),(R Z5155 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u107 Z1808 107),(R Z6490 u64 64),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u53 Z2758 53),Z3833⟩,⟨⟨(R u4 Z980 4),(R Z5543 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1976,(R (R Z6844 u30 30) u46 46),Z1976,Z1976⟩,(R u121 Z2981 121),Z4182⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4671,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5776 u106 106) u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2346,(R Z7464 u46 46),Z2346,Z2346⟩,Z3428⟩,⟨⟨(R u65 Z421 65),(R Z4854 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6130 u30 30),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2618,(R (R (R Z7765 u30 30) u46 46) u64 64),Z2618,Z2618⟩,Z3686⟩,⟨⟨(R u32 Z770 32),(R Z5184 u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u68 Z1854 68),(R (R Z6586 u46 46) u95 95),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2817 53),Z3875⟩,⟨⟨(R u68 Z1016 68),Z5571,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2029 u111 111) u119 119),(R (R Z6882 u64 64) u111 111),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,(R u57 (R u53 Z3123 53) 57),Z4396⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4404,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1044 u23 23),(R Z5578 u124 124),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2052,(R (R Z7033 u46 46) u64 64),Z2052,Z2052⟩,Z3158⟩,⟨⟨(R u65 Z208 65),(R Z4684 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1288,(R Z5782 u106 106),Z1288,Z1288⟩,⟨Z2388,(R Z7475 u46 46),Z2388,Z2388⟩,Z3451⟩,⟨⟨Z447,(R (R Z4861 u78 78) u106 106),Z447,Z447⟩,⟨(R u32 Z1612 32),(R Z6168 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2639,(R (R Z7775 u64 64) u95 95),Z2639,Z2639⟩,Z3707⟩,⟨⟨(R Z780 u15 15),Z5192,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u68 Z1863 68),Z6606,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u120 Z2900 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4511,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1101 u30 30),(R Z5684 u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2089 57),(R Z7131 u30 30),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3207⟩,⟨⟨(R Z275 u78 78),(R Z4728 u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1331,(R Z5836 u124 124),Z1331,Z1331⟩,⟨Z2472,(R Z7542 u46 46),Z2472,Z2472⟩,Z3503⟩,⟨⟨Z546,(R (R Z4891 u78 78) u124 124),Z546,Z546⟩,⟨Z1712,Z6318,Z1712,Z1712⟩,⟨(R u120 Z2704 120),(R (R Z7852 u64 64) u111 111),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3750⟩,⟨⟨Z888,(R Z5394 u124 124),Z888,Z888⟩,⟨(R u117 Z1914 117),(R Z6688 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2921 57),(R Z4003 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4564 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1128,(R Z5710 u106 106),Z1128,Z1128⟩,⟨(R (R (R u107 Z2236 107) u111 111) u123 123),(R (R (R Z7253 u30 30) u46 46) u75 75),(R (R (R u107 Z2236 107) u111 111) u123 123),(R (R (R u107 Z2236 107) u111 111) u123 123)⟩,Z3317⟩,⟨⟨Z334,(R (R Z4789 u78 78) u106 106),Z334,Z334⟩,⟨(R u32 Z1407 32),(R Z5866 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2502 u111 111),(R (R Z7651 u30 30) u64 64),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3591⟩,⟨⟨Z599,Z5114,Z599,Z599⟩,⟨(R Z1764 u106 106),(R Z6434 u46 46),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2738 117),Z3787⟩,⟨⟨(R u91 Z945 91),Z5526,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1961,(R Z6756 u75 75),Z1961,Z1961⟩,(R u57 Z2948 57),(R Z4047 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4642,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u120 (R u87 Z1218 87) 120),Z5752,(R u120 (R u87 Z1218 87) 120),(R u120 (R u87 Z1218 87) 120)⟩,⟨Z2295,(R Z7413 u30 30),Z2295,Z2295⟩,Z3376⟩,⟨⟨(R u68 Z372 68),(R Z4824 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1495 u95 95),(R Z6014 u46 46),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2582,(R (R Z7739 u30 30) u95 95),Z2582,Z2582⟩,Z3637⟩,⟨⟨Z663,(R Z5169 u124 124),Z663,Z663⟩,⟨(R u4 Z1827 4),(R (R Z6534 u30 30) u95 95),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2763 53),Z3854⟩,⟨⟨(R u4 Z989 4),(R Z5550 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1986,(R Z6860 u111 111),Z1986,Z1986⟩,Z3061,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4416,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1059 117),(R Z5585 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2056 u56 56),(R Z7067 u64 64),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u65 Z219 65),Z4692,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1311 u30 30),Z5817,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z7483 u46 46) u111 111),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3470⟩,⟨⟨Z459,(R (R Z4867 u78 78) u106 106),Z459,Z459⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6202 u75 75),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R (R Z2665 u119 119) u123 123),(R Z7808 u46 46),(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩,Z3713⟩,⟨⟨(R u1 Z814 1),Z5355,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1877 53),Z6622,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u120 Z2904 120),Z3884⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4530,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R Z5690 u124 124),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7147,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3231⟩,⟨⟨(R Z280 u78 78),Z4732,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1336,Z5842,Z1336,Z1336⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7568 u30 30),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3530⟩,⟨⟨(R u4 Z555 4),(R Z4896 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1726,(R Z6336 u46 46),Z1726,Z1726⟩,(R u53 Z2722 53),Z3758⟩,⟨⟨Z899,(R Z5400 u124 124),Z899,Z899⟩,⟨Z1937,(R (R Z6698 u46 46) u64 64),Z1937,Z1937⟩,(R u57 Z2929 57),(R (R Z4011 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4582 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1167 87),Z5732,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R (R (R u107 (R Z2241 u75 75) 107) u111 111) u123 123),(R Z7303 u46 46),(R (R (R u107 (R Z2241 u75 75) 107) u111 111) u123 123),(R (R (R u107 (R Z2241 u75 75) 107) u111 111) u123 123)⟩,Z3333⟩,⟨⟨(R u4 Z341 4),(R Z4794 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1422 91),Z5954,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7691 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3596⟩,⟨⟨Z619,(R Z5135 u124 124),Z619,Z619⟩,⟨(R Z1789 u43 43),(R Z6454 u30 30),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u117 Z2747 117),Z3803⟩,⟨⟨(R u87 Z956 87),Z5531,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1968,(R Z6783 u30 30),Z1968,Z1968⟩,(R u57 Z2952 57),Z4146⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4654,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1242 57),(R (R Z5765 u106 106) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2320 u46 46),(R Z7447 u30 30),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3412⟩,⟨⟨(R u68 Z379 68),(R (R Z4846 u78 78) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1531,Z6054,Z1531,Z1531⟩,⟨Z2606,(R (R Z7747 u30 30) u64 64),Z2606,Z2606⟩,Z3647⟩,⟨⟨(R u79 Z733 79),(R Z5175 u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1834 4),(R (R Z6554 u30 30) u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 (R u117 Z2783 117) 120),Z3861⟩,⟨⟨(R u68 Z1004 68),(R Z5563 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2004,Z6869,Z2004,Z2004⟩,(R Z3074 u64 64),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4482,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),Z5661,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u120 Z2066 120),Z7084,(R u120 Z2066 120),(R u120 Z2066 120)⟩,Z3197⟩,⟨⟨Z243,Z4705,Z243,Z243⟩,⟨Z1319,Z5823,Z1319,Z1319⟩,⟨Z2409,(R Z7488 u64 64),Z2409,Z2409⟩,Z3481⟩,⟨⟨(R Z487 u78 78),(R Z4881 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u1 Z1663 1),(R Z6254 u30 30),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2675,(R (R Z7816 u64 64) u111 111),Z2675,Z2675⟩,Z3729⟩,⟨⟨(R u65 Z845 65),Z5366,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1891 53),Z6654,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u120 (R Z2908 u119 119) 120),(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4547,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1116,Z5697,Z1116,Z1116⟩,⟨Z2138,(R Z7163 u46 46),Z2138,Z2138⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z4761 u78 78),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1340,(R Z5851 u124 124),Z1340,Z1340⟩,⟨Z2494,(R Z7633 u30 30),Z2494,Z2494⟩,Z3563⟩,⟨⟨(R u4 Z564 4),(R Z4903 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1736,(R Z6348 u64 64),Z1736,Z1736⟩,(R u53 Z2726 53),Z3775⟩,⟨⟨Z911,Z5407,Z911,Z911⟩,⟨(R Z1949 u46 46),(R Z6710 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2934 121),(R Z4030 u78 78)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4622,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z5738,(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨Z2256,(R Z7343 u30 30),Z2256,Z2256⟩,Z3351⟩,⟨⟨(R u4 Z351 4),(R Z4814 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1459,Z5970,Z1459,Z1459⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7711 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3615⟩,⟨⟨(R u79 Z638 79),(R Z5149 u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u107 Z1802 107),(R Z6478 u46 46),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u117 Z2751 117),Z3809⟩,⟨⟨(R u4 Z973 4),(R Z5539 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1973,(R Z6825 u46 46),Z1973,Z1973⟩,(R u57 Z2956 57),Z4168⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4666,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1268 121),(R Z5769 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2342 u111 111),(R (R Z7452 u30 30) u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3424⟩,⟨⟨(R u1 Z398 1),(R Z4851 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6086 u46 46),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2610,(R (R Z7762 u30 30) u64 64),Z2610,Z2610⟩,Z3675⟩,⟨⟨(R (R (R u79 (R Z756 u75 75) 79) u95 95) u111 111),(R Z5180 u124 124),(R (R (R u79 (R Z756 u75 75) 79) u95 95) u111 111),(R (R (R u79 (R Z756 u75 75) 79) u95 95) u111 111)⟩,⟨(R u68 Z1848 68),(R (R Z6566 u30 30) u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2787 117),Z3868⟩,⟨⟨(R u68 Z1012 68),Z5567,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2026 u119 119),(R (R Z6878 u46 46) u111 111),(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4382 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4494,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R Z5670 u106 106),Z1088,Z1088⟩,⟨(R u120 Z2073 120),Z7107,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3203⟩,⟨⟨Z250,(R Z4722 u124 124),Z250,Z250⟩,⟨Z1327,(R Z5829 u124 124),Z1327,Z1327⟩,⟨Z2454,(R Z7521 u64 64),Z2454,Z2454⟩,Z3495⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4886 u78 78) u124 124),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u65 Z1694 65),(R Z6290 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2691 u56 56),(R (R Z7845 u46 46) u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3737⟩,⟨⟨Z879,(R Z5376 u106 106),Z879,Z879⟩,⟨(R u117 Z1907 117),(R Z6670 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2917 57),(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4558 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1124,(R Z5705 u124 124),Z1124,Z1124⟩,⟨(R Z2159 u46 46),(R (R Z7171 u64 64) u111 111),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u79 Z316 79),(R Z4767 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),Z5856,(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123)⟩,⟨Z2498,(R Z7647 u30 30),Z2498,Z2498⟩,Z3570⟩,⟨⟨(R u68 Z589 68),Z5107,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1760 u106 106),Z6378,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2732 53),Z3782⟩,⟨⟨Z917,Z5521,Z917,Z917⟩,⟨Z1954,Z6743,Z1954,Z1954⟩,(R u121 Z2944 121),(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4628,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1196 32),Z5745,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2267 u43 43),(R Z7373 u46 46),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3357⟩,⟨⟨(R u68 Z365 68),(R Z4819 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1471 u30 30),(R Z5990 u30 30),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2560,(R (R Z7731 u64 64) u111 111),Z2560,Z2560⟩,Z3625⟩,⟨⟨(R Z650 u78 78),(R Z5156 u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1814,(R Z6494 u30 30),Z1814,Z1814⟩,(R u53 Z2759 53),Z3835⟩,⟨⟨(R u4 Z982 4),(R Z5544 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1977,(R (R Z6847 u30 30) u64 64),Z1977,Z1977⟩,(R u57 Z3000 57),Z4186⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4672,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5777 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2347 u111 111),Z7466,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3430⟩,⟨⟨(R u65 Z422 65),(R (R Z4856 u78 78) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6138,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2622,(R (R (R Z7767 u30 30) u64 64) u111 111),Z2622,Z2622⟩,Z3689⟩,⟨⟨(R u32 Z772 32),Z5185,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u68 Z1857 68),(R Z6594 u95 95),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2818 53),Z3876⟩,⟨⟨Z1023,Z5572,Z1023,Z1023⟩,⟨Z2030,(R Z6972 u30 30),Z2030,Z2030⟩,(R u121 (R u117 Z3136 117) 121),Z4398⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25650 ok25650)
