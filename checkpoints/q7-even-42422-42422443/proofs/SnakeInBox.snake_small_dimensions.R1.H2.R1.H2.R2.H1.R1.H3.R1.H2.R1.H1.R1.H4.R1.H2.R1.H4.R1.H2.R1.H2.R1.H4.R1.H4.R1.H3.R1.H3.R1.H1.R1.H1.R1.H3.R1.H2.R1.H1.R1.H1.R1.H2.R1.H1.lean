import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s18515 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 6493947546356924235790) (lf 155659) (lf 155659)) (lf 11745452171) (lf 117112149942421) (lf 3350935)) (node (node (lf 927828394321764490) (lf 828744801116946454) (lf 927828394321764490) (lf 927828394321764490)) (lf 3959840803) (lf 6375989279) (lf 138549069316126)) (node (node (lf 2214797333) (lf 1153024869840420902) (lf 2214797333) (lf 2214797333)) (lf 103916399665325) (lf 17114718439) (lf 7822338308443889827870)) (node (lf 6509830175) (lf 1646665) (lf 1153061709118619886) (lf 1022435873407041568))) (node (node (node (lf 598057) (lf 7969822180245194080270) (lf 598057) (lf 598057)) (lf 130304812916909) (lf 119311441748119) (lf 3342681)) (node (node (lf 11879456909) (lf 1044923084815204378) (lf 11879456909) (lf 11879456909)) (lf 103916265447603) (lf 2916420) (lf 102266661453876)) (node (node (lf 1269787) (lf 855780692532379696) (lf 1269787) (lf 1269787)) (lf 140200551866543) (lf 2007251) (lf 117659824472116)) (node (lf 12013854883) (lf 13893214411) (lf 3211529) (lf 124806381682736))) (node (node (node (lf 11476770955) (lf 1044923084412551188) (lf 11476770955) (lf 11476770955)) (lf 91277957943850287122169870) (lf 123709622509781) (lf 3441009)) (node (node (lf 12013756563) (lf 1153012774809681952) (lf 12013756563) (lf 12013756563)) (lf 1515577) (lf 909387) (lf 2080894)) (node (node (lf 34636831121431) (lf 1044942878038065208) (lf 34636831121431) (lf 34636831121431)) (lf 4094042145) (lf 2023543) (lf 1022401787338113038)) (node (lf 127005338427555) (lf 13893197967) (lf 3277077) (lf 15571116126))) (node (node (node (lf 918828891648401546) (lf 693636812295585814) (lf 918828891648401546) (lf 918828891648401546)) (lf 8781505959233624260750) (lf 1024097) (lf 3416479)) (node (node (lf 10256777031044749778962) (lf 1153030366995988512) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 103916399583387) (lf 2056363) (lf 138552290541646)) (node (node (lf 88521357615247) (lf 140753059151932) (lf 88521357615247) (lf 88521357615247)) (lf 112163609419970) (lf 25502392380) (lf 1022413882503069718)) (node (lf 11879653541) (lf 1728595) (lf 3309861) (lf 1044936278015410188)))) (node (node (node (node (lf 1161964990027153418) (lf 6493974567954688507918) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 1417261) (lf 134704470204565) (lf 3195205)) (node (node (lf 1187857) (lf 1153024868766679062) (lf 1187857) (lf 1187857)) (lf 12148170899) (lf 6510338137) (lf 1409068)) (node (node (lf 5972959257) (lf 6936804530807277813808) (lf 5972959257) (lf 5972959257)) (lf 103916332548268) (lf 17114718383) (lf 8264925065921484406828)) (node (lf 123705863954577) (lf 13490512069) (lf 1148555360443678910) (lf 140754333990944))) (node (node (node (lf 1646737) (lf 846754801579950094) (lf 1646737) (lf 1646737)) (lf 6936768500368374268044) (lf 118211661586583) (lf 3318163)) (node (node (lf 1450129) (lf 1153018271965249562) (lf 1450129) (lf 1450129)) (lf 103915996995733) (lf 1612353545167495206) (lf 123157382692916)) (node (node (lf 102815008776331) (lf 1153029268558086192) (lf 102815008776331) (lf 102815008776331)) (lf 139650796044462) (lf 2023635) (lf 9298086856935755857978)) (node (lf 3557138469) (lf 13893197963) (lf 3178765) (lf 1022435875017654328))) (node (node (node (lf 13624270987) (lf 1153018271562596372) (lf 13624270987) (lf 13624270987)) (lf 97318524477583) (lf 123709622509721) (lf 3424627)) (node (node (lf 46732801155093) (lf 792721501656055840) (lf 46732801155093) (lf 46732801155093)) (lf 12416614568) (lf 1958125) (lf 117660227125306)) (node (node (lf 52231030448159) (lf 1153030368606601272) (lf 52231030448159) (lf 52231030448159)) (lf 4765294659) (lf 8523800679) (lf 1022413881966198798)) (node (lf 126455515512999) (lf 1071970524325265550) (lf 3211543) (lf 5903597691702104670220))) (node (node (node (lf 9961448981879765196810) (lf 6789122477532624715798) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 401455) (lf 6510256205) (lf 3359103)) (node (node (lf 118208171548823) (lf 140748226543648) (lf 118208171548823) (lf 118208171548823)) (lf 9224227824150620029082) (lf 16980484269) (lf 138552693194836)) (node (node (lf 105014166282383) (lf 140750239809598) (lf 105014166282383) (lf 105014166282383)) (lf 1630279) (lf 9445872513900345131196) (lf 127558583762966)) (node (lf 15637815465) (lf 14295916691) (lf 3309863) (lf 140746884366348)))) (node (node (node (node (lf 1335443) (lf 720654012013346830) (lf 1335443) (lf 1335443)) (lf 103915728511147) (lf 9002984002601856041108) (lf 3211591)) (node (node (lf 2214731789) (lf 1153040261929697302) (lf 2214731789) (lf 2214731789)) (lf 1482805) (lf 17248821465) (lf 117659287601196)) (node (node (lf 12416393367) (lf 1044936280431329328) (lf 12416393367) (lf 12416393367)) (lf 1564735) (lf 24696963120) (lf 117659287601196)) (node (lf 123156108132496) (lf 1646789) (lf 141304291885280) (lf 1022420480646676518))) (node (node (node (lf 109962438312080) (lf 1153025967741452302) (lf 109962438312080) (lf 109962438312080)) (lf 8707709974640019669132) (lf 1108004270019068054) (lf 3359079)) (node (node (lf 1812127763) (lf 1153022670011826202) (lf 1812127763) (lf 1812127763)) (lf 134702591025301) (lf 9076843046387410583718) (lf 1523770)) (node (node (lf 102265185853578) (lf 127555160752176) (lf 102265185853578) (lf 102265185853578)) (lf 4228358201) (lf 2056371) (lf 8486466160781729382484)) (node (lf 99517413531813) (lf 13758980237) (lf 3293453) (lf 140754334220348))) (node (node (node (lf 1206988890464952330) (lf 1153022669609173012) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 105015105904807) (lf 1008925627905638552) (lf 3408249)) (node (node (lf 117110136283283) (lf 1044936279357587488) (lf 117110136283283) (lf 117110136283283)) (lf 1531963) (lf 1941675) (lf 139650460008506)) (node (node (lf 34636696870927) (lf 127555697623096) (lf 34636696870927) (lf 34636696870927)) (lf 14161600707) (lf 17114783959) (lf 127558583697422)) (node (lf 3288670247) (lf 15101190289) (lf 3162395) (lf 6493974566855176880140))) (node (node (node (lf 96216999387275) (lf 1044923084546768918) (lf 96216999387275) (lf 96216999387275)) (lf 97318524526761) (lf 6510338079) (lf 94568603549726)) (node (node (lf 117657945956498) (lf 1153022670682914852) (lf 117657945956498) (lf 117657945956498)) (lf 1548349) (lf 909391) (lf 138552827412566)) (node (node (lf 105014031999119) (lf 140750776680518) (lf 105014031999119) (lf 105014031999119)) (lf 118211393151171) (lf 2089087) (lf 1022425977399590938)) (node (lf 3959791659) (lf 1744981) (lf 3424565) (lf 5903633721598635327502)))) (node (node (node (node (lf 204817) (lf 7010555459613533536270) (lf 204817) (lf 204817)) (lf 103915728511141) (lf 52232775721031) (lf 3178841)) (node (node (lf 10805715087) (lf 6493974574551758274586) (lf 10805715087) (lf 10805715087)) (lf 31339638464533) (lf 140752589619360) (lf 116559910174766)) (node (node (lf 14563877013) (lf 846773493277622320) (lf 14563877013) (lf 14563877013)) (lf 8523341871) (lf 203417570656306) (lf 117659421818926)) (node (lf 11208532131) (lf 1908937) (lf 3416479) (lf 1022420481317765168))) (node (node (node (lf 1812062219) (lf 5903633724897170210836) (lf 1812062219) (lf 1812062219)) (lf 26941189316623) (lf 5973401685) (lf 3457387)) (node (node (lf 14161191059) (lf 127553684357146) (lf 14161191059) (lf 14161191059)) (lf 9002857885867424759956) (lf 128108541313192) (lf 1753174)) (node (node (lf 18144022454287) (lf 1153024871048380472) (lf 18144022454287) (lf 18144022454287)) (lf 4228325409) (lf 9224480056518695862450) (lf 1022413881831981068)) (node (lf 1368103) (lf 1062962225558880396) (lf 3260687) (lf 124807858077766))) (node (node (node (lf 1207006484530069517) (lf 5903651740395191353366) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 8781505959783715651750) (lf 778267) (lf 3187075)) (node (node (lf 954862087250813074) (lf 7969849211738563002400) (lf 954862087250813074) (lf 954862087250813074)) (lf 105016045559979) (lf 1958059) (lf 139651667968076)) (node (node (lf 52228882882575) (lf 1153029269363392572) (lf 52228882882575) (lf 52228882882575)) (lf 11953868503918762827842) (lf 206716105588792) (lf 1022435872601735188)) (node (lf 11342766245) (lf 113263389507728) (lf 3211553) (lf 6936768482219049484300))) (node (node (node (lf 96217938911371) (lf 792716004097916950) (lf 96217938911371) (lf 96217938911371)) (lf 97318457376912) (lf 6376054863) (lf 116558836432926)) (node (node (lf 1677910037) (lf 1044931881713664038) (lf 1677910037) (lf 1677910037)) (lf 4094074925) (lf 7449927727) (lf 139654889193596)) (node (node (lf 855771900802154638) (lf 17181769822) (lf 855771900802154638) (lf 855771900802154638)) (lf 1035941177416278210) (lf 1720444884026638398) (lf 1022408385615937568)) (node (lf 12550774955) (lf 5973385237) (lf 3440955) (lf 675618015739559950))))) (node (node (node (node (node (lf 286731) (lf 7010456380421731205134) (lf 286731) (lf 286731)) (lf 12550758563) (lf 134704738771141) (lf 3375425)) (node (node (lf 927837190414786698) (lf 1044936278686498838) (lf 927837190414786698) (lf 927837190414786698)) (lf 3959840787) (lf 8523603999) (lf 139648580960286)) (node (node (lf 3825410069) (lf 1044939578295173158) (lf 3825410069) (lf 3825410069)) (lf 139100906021045) (lf 16040911055) (lf 7896161313535881281566)) (node (lf 6509830161) (lf 4899528773) (lf 9445881521099734106302) (lf 124805307940896))) (node (node (node (lf 1188989886728962064) (lf 828740403070435342) (lf 1188989886728962064) (lf 1188989886728962064)) (lf 130304007577741) (lf 135804250415303) (lf 3359067)) (node (node (lf 1187981) (lf 1153009475872096282) (lf 1187981) (lf 1187981)) (lf 101716973740197) (lf 2916388) (lf 112162266251316)) (node (node (lf 3959676955) (lf 1044939578966261808) (lf 3959676955) (lf 3959676955)) (lf 140200551866527) (lf 2007219) (lf 123157382692916)) (node (lf 12013887651) (lf 13758980291) (lf 3227913) (lf 127558583975984))) (node (node (node (lf 13624254603) (lf 1153009475469443092) (lf 13624254603) (lf 13624254603)) (lf 105015240155307) (lf 119311441764553) (lf 3457393)) (node (node (lf 14161240211) (lf 6789194540624220913696) (lf 14161240211) (lf 14161240211)) (lf 466997) (lf 909355) (lf 112162668904506)) (node (node (lf 52229017165847) (lf 1153029269094957112) (lf 52229017165847) (lf 52229017165847)) (lf 3825606689) (lf 1040503) (lf 1022405085873045518)) (node (lf 95668787273890) (lf 16040714439) (lf 3293461) (lf 17181728862))) (node (node (node (lf 112161729937549) (lf 1044919786011836438) (lf 112161729937549) (lf 112161729937549)) (lf 1450033) (lf 696397) (lf 3441021)) (node (node (lf 1252047977019793426) (lf 972865486751203360) (lf 1252047977019793426) (lf 1252047977019793426)) (lf 105015911276699) (lf 1663147) (lf 139651802185806)) (node (node (lf 105014166282395) (lf 1153030369009254462) (lf 105014166282395) (lf 105014166282395)) (lf 116561655931074) (lf 141304224719037) (lf 1022425977131155478)) (node (lf 12416524453) (lf 712787) (lf 3162407) (lf 1153022669072302092)))) (node (node (node (node (lf 1204363) (lf 6789122473134578204686) (lf 1204363) (lf 1204363)) (lf 26941055082509) (lf 1098997070630109380) (lf 3260741)) (node (node (lf 1140973581) (lf 855766398881218582) (lf 1140973581) (lf 1140973581)) (lf 12550824099) (lf 6510338081) (lf 102266124582956)) (node (node (lf 5973155865) (lf 7010591507102250238000) (lf 5973155865) (lf 5973155865)) (lf 138551150198964) (lf 16040714415) (lf 9297942734051098345516)) (node (lf 88521290481808) (lf 1646791) (lf 141304359002337) (lf 1022420480512458788))) (node (node (node (lf 1384601) (lf 1153024868229808142) (lf 1384601) (lf 1384601)) (lf 8707709976289488486564) (lf 135804116066455) (lf 3391845)) (node (node (lf 1204243) (lf 7969822186842263846938) (lf 1204243) (lf 1204243)) (lf 103916265447589) (lf 131407277777095) (lf 126455917625396)) (node (node (lf 837756402512576650) (lf 1153030368069730352) (lf 837756402512576650) (lf 837756402512576650)) (lf 139650796044446) (lf 2023603) (lf 7896161328929044070458)) (node (lf 10773132750418941878306) (lf 1679437) (lf 3195149) (lf 127558584041528))) (node (node (node (lf 11476885643) (lf 7231952420594004721684) (lf 11476885643) (lf 11476885643)) (lf 105015240155279) (lf 123709622493385) (lf 3539315)) (node (node (lf 1243022086067363858) (lf 1044931881311010848) (lf 1243022086067363858) (lf 1243022086067363858)) (lf 12416614552) (lf 1941731) (lf 123157785346106)) (node (node (lf 17044242358287) (lf 972878680890736696) (lf 17044242358287) (lf 17044242358287)) (lf 5033730115) (lf 8523800663) (lf 1022418280012775438)) (node (lf 126455515504802) (lf 15101190349) (lf 3227927) (lf 6493893502061884063756))) (node (node (node (lf 9961593097067841052682) (lf 6936696430122569564182) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 401453) (lf 6510338135) (lf 3383707)) (node (node (lf 118208171532435) (lf 140753058922528) (lf 118208171532435) (lf 118208171532435)) (lf 9224227824150619963546) (lf 15906480301) (lf 139652204838996)) (node (node (lf 87421577519247) (lf 140750642462788) (lf 87421577519247) (lf 87421577519247)) (lf 56630687948871) (lf 1153060609606975676) (lf 1022405086678351898)) (node (lf 15637881001) (lf 14430134467) (lf 3391789) (lf 140753058758668)))) (node (node (node (node (lf 1597587) (lf 1044923084009897998) (lf 1597587) (lf 1597587)) (lf 97318390292621) (lf 1098995421161226388) (lf 3260743)) (node (node (lf 3288473613) (lf 127553415921686) (lf 3288473613) (lf 3288473613)) (lf 31339638579237) (lf 15101272225) (lf 138550008840236)) (node (node (lf 14563877015) (lf 1153022671488221232) (lf 14563877015) (lf 14563877015)) (lf 4228341807) (lf 3014704) (lf 7896161321232462676012)) (node (lf 1008894837821472912) (lf 14564270277) (lf 17249059040) (lf 1022421580158320678))) (node (node (node (lf 1138699) (lf 127552879050766) (lf 1138699) (lf 1138699)) (lf 8707709976289488437388) (lf 1108004270018969750) (lf 3408231)) (node (node (lf 10134659219) (lf 1153024869035114522) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 9076870067985174806694) (lf 1671244)) (node (node (lf 102264984453258) (lf 140749300285488) (lf 102264984453258) (lf 102264984453258)) (lf 4228358193) (lf 1859795) (lf 9298122900026426048596)) (node (lf 94569275629730) (lf 15906480325) (lf 3162383) (lf 140754334236734))) (node (node (node (lf 1207006482650996746) (lf 1044938477575569428) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 105015105904783) (lf 977398781112287384) (lf 3424633)) (node (node (lf 117110136316053) (lf 1153022670414479392) (lf 117110136316053) (lf 117110136316053)) (lf 11584834534455804051498) (lf 1958115) (lf 116561923440716)) (node (node (lf 52228882915343) (lf 140749837156408) (lf 52228882915343) (lf 52228882915343)) (lf 8338874188302428700867) (lf 16577781975) (lf 1022405086275698708)) (node (lf 3825541159) (lf 15101173961) (lf 3244315) (lf 1044923083875680268))) (node (node (node (lf 113809185431691) (lf 1153009475603660822) (lf 113809185431691) (lf 113809185431691)) (lf 97318524526737) (lf 53332690001999) (lf 1294366)) (node (node (lf 117658348617879) (lf 1153024869706203172) (lf 117658348617879) (lf 117658348617879)) (lf 4094124085) (lf 909359) (lf 139652339056726)) (node (node (lf 720663361889681550) (lf 140753059233862) (lf 720663361889681550) (lf 720663361889681550)) (lf 127007486173379) (lf 1720444884563640414) (lf 124804905287706)) (node (lf 3959808043) (lf 48933972369477) (lf 3473717) (lf 6493929531958414721038)))) (node (node (node (node (lf 335889) (lf 792711606051405838) (lf 335889) (lf 335889)) (lf 97318390243469) (lf 52232775720983) (lf 3211609)) (node (node (lf 11879456911) (lf 6789122479731647971354) (lf 11879456911) (lf 11879456911)) (lf 33538661720085) (lf 1892579) (lf 123156980039726)) (node (node (lf 12416458905) (lf 1044938479454617648) (lf 12416458905) (lf 12416458905)) (lf 8523341855) (lf 2023669) (lf 123156980039726)) (node (lf 11476967587) (lf 15638143177) (lf 3547567) (lf 1022421580829409328))) (node (node (node (lf 5033385995) (lf 6789077440436839301140) (lf 5033385995) (lf 5033385995)) (lf 34637904994319) (lf 6510288983) (lf 3285391)) (node (node (lf 10403111059) (lf 140747823890458) (lf 10403111059) (lf 10403111059)) (lf 9002839869819446395028) (lf 128108541313192) (lf 1835104)) (node (node (lf 34636831121435) (lf 1044939579503132728) (lf 34636831121435) (lf 34636831121435)) (lf 4228259873) (lf 16980549845) (lf 127558583681036)) (node (lf 1324083581899038754) (lf 1695823) (lf 3178773) (lf 127558584156230))) (node (node (node (lf 112711552835723) (lf 6493947550754970746902) (lf 112711552835723) (lf 112711552835723)) (lf 8781442908838841073806) (lf 1558297153620230170) (lf 3219847)) (node (node (lf 116560313385109) (lf 855771896439357472) (lf 116560313385109) (lf 116560313385109)) (lf 105016045559963) (lf 1859787) (lf 116562057658446)) (node (node (lf 52231030431767) (lf 1153030368875036732) (lf 52231030431767) (lf 52231030431767)) (lf 117111747289283) (lf 2072827) (lf 127558583746580)) (node (lf 11879653543) (lf 123159128408208) (lf 3244321) (lf 7969786150348663422988))) (node (node (node (lf 113810124955787) (lf 1153018271696814102) (lf 113810124955787) (lf 113810124955787)) (lf 97318323159184) (lf 8523604055) (lf 117658348077086)) (node (node (lf 2214797335) (lf 1153018272770555942) (lf 2214797335) (lf 2214797335)) (lf 8389107765) (lf 8523735119) (lf 6420241643651337650206)) (node (lf 855771350710796430) (lf 1035945575462789314) (lf 141304358953151) (lf 1022413883174158368)) (node (lf 11611234443) (lf 5704818709) (lf 3473723) (lf 1044917586451677198))))) (node (node (node (node (node (lf 286739) (lf 693632414249074702) (lf 286739) (lf 286739)) (lf 12550758539) (lf 119311307415701) (lf 3522881)) (node (node (lf 927837191354318991) (lf 1153022669743390742) (lf 927837191354318991) (lf 927837191354318991)) (lf 12550840499) (lf 69825364353055) (lf 95669054717996)) (node (node (lf 5972893717) (lf 1153025969352065062) (lf 5972893717) (lf 5972893717)) (lf 139100906021037) (lf 16040911023) (lf 8265096195010743402526)) (node (lf 10625756950164884619280) (lf 5973286983) (lf 1153061709118619838) (lf 127558583844896))) (node (node (node (lf 1253521) (lf 1044936278149627918) (lf 1253521) (lf 1253521)) (lf 130304812884133) (lf 119311441649815) (lf 3391835)) (node (node (lf 11879587985) (lf 6936768489915630878746) (lf 11879587985) (lf 11879587985)) (lf 101716973740181) (lf 1892455) (lf 116560312827956)) (node (node (lf 10404224882845061103626) (lf 1153025970023153712) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 140200551768223) (lf 2056439) (lf 138550545711156)) (node (lf 8338730055520019054755) (lf 13758980235) (lf 3260681) (lf 140752723509296))) (node (node (node (lf 10403045515) (lf 1044925283435839508) (lf 10403045515) (lf 10403045515)) (lf 97318524510351) (lf 119311441764505) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 6936768493214165762080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 466985) (lf 614443) (lf 113262180548666)) (node (node (lf 34636831121423) (lf 7969885253729721565240) (lf 34636831121423) (lf 34636831121423)) (lf 1441185969646010416) (lf 974951) (lf 1022407284896333838)) (node (lf 1035923583082487970) (lf 13893165199) (lf 3326229) (lf 17181769955))) (node (node (node (lf 1171471) (lf 1153006177068728342) (lf 1171471) (lf 1171471)) (lf 3288719405) (lf 1024085) (lf 3473789)) (node (node (lf 1252047977422454807) (lf 1153040262600785952) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 105015911211163) (lf 9224444023323630321834) (lf 117661971955796)) (node (node (lf 88521357582479) (lf 972881979425620030) (lf 88521357582479) (lf 88521357582479)) (lf 116561924366530) (lf 141304224653501) (lf 1022435872735952918)) (node (lf 15637749925) (lf 14430150867) (lf 3227943) (lf 1153024868095590412)))) (node (node (node (node (lf 1335435) (lf 6936696425724523053070) (lf 1335435) (lf 1335435)) (lf 11068316686594672508964) (lf 972894631594852500) (lf 3342661)) (node (node (lf 2214731791) (lf 1153025968278323222) (lf 2214731791) (lf 2214731791)) (lf 12550824083) (lf 53332690018337) (lf 112161729380396)) (node (node (lf 10268893333) (lf 7969822198936891752496) (lf 10268893333) (lf 10268893333)) (lf 138551150198956) (lf 3014766) (lf 98967589650476)) (node (lf 1008894837821472912) (lf 14564270279) (lf 141304291885280) (lf 1022421580024102948))) (node (node (node (lf 1646745) (lf 855762000834707470) (lf 1646745) (lf 1646745)) (lf 8707655931444491223180) (lf 1108004270019068102) (lf 3424613)) (node (node (lf 1543675923) (lf 828747000140202010) (lf 1543675923) (lf 1543675923)) (lf 103916265447573) (lf 9076870068535266394310) (lf 138550545711156)) (node (node (lf 86871821664394) (lf 972874282844225584) (lf 86871821664394) (lf 86871821664394)) (lf 1144019321196232862) (lf 2056419) (lf 9298122885732774887482)) (node (lf 99517145063587) (lf 5167947789) (lf 3244301) (lf 140754334187576))) (node (node (node (lf 13624369291) (lf 7969822183543728963604) (lf 13624369291) (lf 13624369291)) (lf 131404458762415) (lf 123709622493337) (lf 3252619)) (node (node (lf 1243039678253408274) (lf 1153018272367902752) (lf 1243039678253408274) (lf 1243039678253408274)) (lf 12416516248) (lf 2056429) (lf 126456320278586)) (node (node (lf 34636696870935) (lf 1044953873154506808) (lf 34636696870935) (lf 34636696870935)) (lf 13356277955) (lf 7986798679) (lf 1022421578547707918)) (node (lf 1384489) (lf 13893214353) (lf 3277079) (lf 1152999579327774732))) (node (node (node (lf 9961593105863934074890) (lf 7010483406417541988374) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 401449) (lf 6510338127) (lf 3441023)) (node (node (lf 86871620378770) (lf 1153018272636338212) (lf 86871620378770) (lf 86871620378770)) (lf 9224218816401005428890) (lf 909415) (lf 123159664394326)) (node (node (lf 105014032031895) (lf 140753059217476) (lf 105014032031895) (lf 105014032031895)) (lf 12027664488512367419458) (lf 1153060609606910140) (lf 1022407285701640218)) (node (lf 1400875) (lf 14430134419) (lf 3440941) (lf 6789068429939049660430)))) (node (node (node (node (lf 1597603) (lf 1153009475066789902) (lf 1597603) (lf 1597603)) (lf 103915460059301) (lf 1098997070629994644) (lf 3359055)) (node (node (lf 3288604689) (lf 140747555454998) (lf 3288604689) (lf 3288604689)) (lf 33538930286629) (lf 141302345441441) (lf 139649520484396)) (node (node (lf 10805780629) (lf 7231970450385677025328) (lf 10805780629) (lf 10805780629)) (lf 4228341791) (lf 974931) (lf 98967723868206)) (node (lf 123156108083344) (lf 15638012101) (lf 17249042656) (lf 127558583894054))) (node (node (node (lf 1006739467) (lf 140747018584078) (lf 1006739467) (lf 1006739467)) (lf 1433647) (lf 1108003719927611542) (lf 3424615)) (node (node (lf 10403094675) (lf 855768597904474138) (lf 10403094675) (lf 10403094675)) (lf 6936804533563976614036) (lf 15638249672) (lf 1687630)) (node (node (lf 1302559) (lf 140753059053616) (lf 1302559) (lf 1302559)) (lf 4228358177) (lf 1859763) (lf 1022401787203895308)) (node (lf 98967322140834) (lf 13758931085) (lf 3211535) (lf 127558584139844))) (node (node (node (lf 9887797121270329483274) (lf 1153024868632461332) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 131404458745999) (lf 1008925627905540248) (lf 3449251)) (node (node (lf 98966248267922) (lf 846764697184600096) (lf 98966248267922) (lf 98966248267922)) (lf 11584834534455803985946) (lf 2056431) (lf 123158993305676)) (node (node (lf 52231030431771) (lf 140753059119160) (lf 52231030431771) (lf 52231030431771)) (lf 1613893) (lf 25233899608) (lf 1022413882368851988)) (node (lf 3288670245) (lf 15101173905) (lf 3277083) (lf 1153009474932572172))) (node (node (node (lf 96217938927759) (lf 6936768487716607623190) (lf 96217938927759) (lf 96217938927759)) (lf 97318457409704) (lf 69825498701903) (lf 112160789856286)) (node (node (lf 117658348609682) (lf 1044939578160955428) (lf 117658348609682) (lf 117658348609682)) (lf 4094124077) (lf 8523735143) (lf 138553498501216)) (node (node (lf 855771900802187414) (lf 140751984640088) (lf 855771900802187414) (lf 855771900802187414)) (lf 127008023109831) (lf 1720444884563640382) (lf 127558583795738)) (node (lf 11745468587) (lf 48933972369429) (lf 3359035) (lf 6789077437138304417806)))) (node (node (node (node (lf 598033) (lf 1044931880103051278) (lf 598033) (lf 598033)) (lf 130304007577765) (lf 48934106488855) (lf 3227993)) (node (node (lf 1187983) (lf 7010483408616565243930) (lf 1187983) (lf 1187983)) (lf 11363464596172608782372) (lf 1859779) (lf 139649654702126)) (node (node (lf 14563942553) (lf 1153024870511509552) (lf 14563942553) (lf 14563942553)) (lf 69823216705583) (lf 2056437) (lf 8486430111093989425198)) (node (lf 12013838499) (lf 5302231115) (lf 3383707) (lf 1022425978875985968))) (node (node (node (lf 9597722763) (lf 6789095454835348815892) (lf 9597722763) (lf 9597722763)) (lf 34637770711055) (lf 6510288981) (lf 3375473)) (node (node (lf 12013723795) (lf 140753058873370) (lf 12013723795) (lf 12013723795)) (lf 9002857884217955877012) (lf 128108541313192) (lf 1884262)) (node (node (lf 52229017165851) (lf 1153025970560024632) (lf 52229017165851) (lf 52229017165851)) (lf 4094107697) (lf 16980549813) (lf 1022398488803180558)) (node (lf 1324114368627277863) (lf 52232104501263) (lf 3195157) (lf 124809066037336))) (node (node (node (lf 94567664820362) (lf 6789095455934860443670) (lf 94567664820362) (lf 94567664820362)) (lf 8781505959783715651726) (lf 794709) (lf 3375485)) (node (node (lf 1237015) (lf 1153025968949411872) (lf 1237015) (lf 1237015)) (lf 103916399648939) (lf 1859755) (lf 117661569302606)) (node (node (lf 52231030431759) (lf 1153040264479834172) (lf 52231030431759) (lf 52231030431759)) (lf 117111747322053) (lf 2089211) (lf 1022401787874983958)) (node (lf 12416524455) (lf 123159128375440) (lf 3178789) (lf 1044931879968833548))) (node (node (node (lf 113811198828687) (lf 7305739397988488773654) (lf 113811198828687) (lf 113811198828687)) (lf 1466419) (lf 6376054815) (lf 123155906297886)) (node (node (lf 3825410071) (lf 1153022670817132582) (lf 3825410071) (lf 3825410071)) (lf 8389107757) (lf 8523735087) (lf 113260301500446)) (node (lf 1318945) (lf 1035945575865450695) (lf 141304358887615) (lf 1022418281220735008)) (node (lf 11745452195) (lf 119311307530437) (lf 3522875) (lf 1153003977508569102))))) (node (node (node (node (node (lf 548883) (lf 1153006176531857422) (lf 548883) (lf 548883)) (lf 6862972516324592599178) (lf 134704738771093) (lf 3547567)) (node (node (lf 927837191354310794) (lf 846759199626461206) (lf 927837191354310794) (lf 927837191354310794)) (lf 12148170915) (lf 1843297) (lf 98967589650476)) (node (node (lf 3825475609) (lf 972868785286086694) (lf 3825475609) (lf 3825475609)) (lf 139100905971885) (lf 17114718415) (lf 95669054717996)) (node (lf 123705863954585) (lf 5973286981) (lf 1153061709118554302) (lf 140752723378208))) (node (node (node (lf 1384593) (lf 1153022669206519822) (lf 1384593) (lf 1384593)) (lf 130304812884109) (lf 135804250415255) (lf 3539291)) (node (node (lf 1319057) (lf 792718203121172506) (lf 1319057) (lf 1319057)) (lf 103915996995749) (lf 1612353545167495238) (lf 117659824472116)) (node (node (lf 102815008776339) (lf 1044942877501194288) (lf 102815008776339) (lf 102815008776339)) (lf 105015844126878) (lf 2023651) (lf 7896161325630509187124)) (node (lf 1351717) (lf 13893198019) (lf 3326217) (lf 140754334122032))) (node (node (node (lf 11476787339) (lf 6936768486617095995412) (lf 11476787339) (lf 11476787339)) (lf 105015240155303) (lf 123709622509769) (lf 3391859)) (node (node (lf 1220629) (lf 7010555469509138186272) (lf 1220629) (lf 1220629)) (lf 101716906541208) (lf 199018987208746) (lf 116560715481146)) (node (node (lf 52229017165839) (lf 891813887597920312) (lf 52229017165839) (lf 52229017165839)) (lf 1441185969645944864) (lf 974935) (lf 1022408384407977998)) (node (lf 126455112851618) (lf 16040714383) (lf 3162391) (lf 17181925608))) (node (node (node (lf 43433863667727) (lf 6493974572352735019030) (lf 43433863667727) (lf 43433863667727)) (lf 3288719405) (lf 1024077) (lf 3539325)) (node (node (lf 87421443301523) (lf 127554087010336) (lf 87421443301523) (lf 87421443301523)) (lf 9224227824150620029098) (lf 16980484301) (lf 123159530176596)) (node (node (lf 105014166282391) (lf 1153040264614051902) (lf 105014166282391) (lf 105014166282391)) (lf 116561924391109) (lf 1153060609606975724) (lf 124804636852246)) (node (lf 12416589993) (lf 14295916739) (lf 3260711) (lf 1044939576550342668)))) (node (node (node (node (lf 1597579) (lf 7010483402019495477262) (lf 1597579) (lf 1597579)) (lf 11068316686594672508940) (lf 1098997070630109332) (lf 3162439)) (node (node (lf 3288473615) (lf 972859989193064470) (lf 3288473615) (lf 3288473615)) (lf 837768498751226002) (lf 6510288929) (lf 116559775957036)) (node (node (lf 10805780631) (lf 828759094768107568) (lf 10805780631) (lf 10805780631)) (lf 138551150149804) (lf 24696963120) (lf 116559775957036)) (node (lf 123156108132504) (lf 15638012103) (lf 17249059068) (lf 127558583877668))) (node (node (node (lf 1646761) (lf 1044939576684560398) (lf 1646761) (lf 1646761)) (lf 8707709976289488486540) (lf 972895731106496662) (lf 3457381)) (node (node (lf 1812111379) (lf 1044936278954934298) (lf 1812111379) (lf 1812111379)) (lf 101716973625493) (lf 9076870068535266394278) (lf 139650057355316)) (node (node (lf 102265185853586) (lf 1153040263674527792) (lf 102265185853586) (lf 102265185853586)) (lf 139650795946142) (lf 2056403) (lf 7896161338824648720460)) (node (lf 99517413499043) (lf 13758980293) (lf 3260685) (lf 127558584074300))) (node (node (node (lf 7453250302387237781643) (lf 1044936278552281108) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 131403519221903) (lf 1008925627905638600) (lf 3375481)) (node (node (lf 1243039680132481045) (lf 828750298675085344) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 101716906541208) (lf 1941707) (lf 138550948364346)) (node (node (lf 52228882915351) (lf 1153040264211398712) (lf 52228882915351) (lf 52228882915351)) (lf 13624713411) (lf 17114783975) (lf 124804099981326)) (node (lf 2751782949) (lf 15101190345) (lf 3293463) (lf 1153003977374351372))) (node (node (node (lf 9961593105864873607183) (lf 720658410059857942) (lf 9961593105864873607183) (lf 9961593105864873607183)) (lf 401425) (lf 8523620447) (lf 3473791)) (node (node (lf 963857191877664914) (lf 1044936279626022948) (lf 963857191877664914) (lf 963857191877664914)) (lf 9224227823600260169882) (lf 1040495) (lf 126458199326806)) (node (node (lf 105014032031887) (lf 1153040265150922822) (lf 105014032031887) (lf 105014032031887)) (lf 127007486189767) (lf 1139548161054703804) (lf 1022413882771505178)) (node (lf 3154485291) (lf 963886882651390098) (lf 3359023) (lf 5682272792713718054926)))) (node (node (node (node (lf 106663500726410) (lf 1153012773601722382) (lf 106663500726410) (lf 106663500726410)) (lf 103915460059277) (lf 1761367) (lf 3408207)) (node (node (lf 9731956877) (lf 140753058840598) (lf 9731956877) (lf 9731956877)) (lf 33538930286613) (lf 17248821409) (lf 1425454)) (node (node (lf 12416393365) (lf 7969840213335401267248) (lf 12416393365) (lf 12416393365)) (lf 8523341883) (lf 974899) (lf 116559910174766)) (node (lf 2617548835) (lf 1777865) (lf 3162371) (lf 1022418282294476848))) (node (node (node (lf 1812045835) (lf 140753058775054) (lf 1812045835) (lf 1812045835)) (lf 34637904994343) (lf 1777753) (lf 3359083)) (node (node (lf 12013707411) (lf 1153025968546758682) (lf 12013707411) (lf 12013707411)) (lf 9002857885867424759972) (lf 15638249640) (lf 1736788)) (node (node (lf 18144022454295) (lf 1044938479991488568) (lf 18144022454295) (lf 18144022454295)) (lf 4228325425) (lf 1728691) (lf 1022405085738827788)) (node (lf 98967590576290) (lf 15906480269) (lf 3244303) (lf 1022435875957178438))) (node (node (node (lf 1207006484530044938) (lf 140753058824212) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 7010555477762724118670) (lf 1008925627771322520) (lf 3473785)) (node (node (lf 116558434312338) (lf 1153024869437767712) (lf 116558434312338) (lf 116558434312338)) (lf 105016045559987) (lf 1958091) (lf 138552156323916)) (node (node (lf 34636696838159) (lf 1153025970828460092) (lf 34636696838159) (lf 34636696838159)) (lf 5704884293) (lf 25233899576) (lf 1022418280415428628)) (node (lf 3825541157) (lf 123159128408264) (lf 3178785) (lf 1153012773467504652))) (node (node (node (lf 113810124972175) (lf 7010555464011580047382) (lf 113810124972175) (lf 113810124972175)) (lf 97318457409680) (lf 53332689936415) (lf 113260301500446)) (node (node (lf 1253401) (lf 140753058955300) (lf 1253401) (lf 1253401)) (lf 8389107771) (lf 7449927759) (lf 139653010145376)) (node (node (lf 855771900802187406) (lf 140753059381336) (lf 855771900802187406) (lf 855771900802187406)) (lf 963883583378350274) (lf 1720444884563509310) (lf 1022407286104293408)) (node (lf 11611234467) (lf 5973385285) (lf 3391803) (lf 6936651389728249266190)))) (node (node (node (node (lf 598041) (lf 1153018271159943182) (lf 598041) (lf 598041)) (lf 103915728511117) (lf 52232641372183) (lf 3277145)) (node (node (lf 10805715085) (lf 720660609083113498) (lf 10805715085) (lf 10805715085)) (lf 11363464596172608782356) (lf 1859747) (lf 1474612)) (node (node (lf 14564139161) (lf 7969849220534656024624) (lf 14564139161) (lf 14564139161)) (lf 105015911243935) (lf 2007267) (lf 116560312827956)) (node (lf 11476983971) (lf 647243) (lf 3178761) (lf 1022435874480783408))) (node (node (node (lf 10403029131) (lf 6789122476433113088020) (lf 10403029131) (lf 10403029131)) (lf 61027123585063) (lf 103971162662587912732344344) (lf 3408241)) (node (node (lf 14161207443) (lf 1044925284241145888) (lf 14161207443) (lf 14161207443)) (lf 9002857885867424645268) (lf 15638003880) (lf 2064508)) (node (node (lf 18144022421519) (lf 7969876246530466807864) (lf 18144022421519) (lf 18144022421519)) (lf 4094107681) (lf 16443416757) (lf 1022399588314824718)) (node (lf 127005338443943) (lf 12322920488879339945998) (lf 3227925) (lf 127558584303704))) (node (node (node (lf 112159850864778) (lf 7010456384819777716246) (lf 112159850864778) (lf 112159850864778)) (lf 8781505959783715618958) (lf 794701) (lf 3391869)) (node (node (lf 1252017190694215698) (lf 1153029267484344352) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 103916399648923) (lf 2056395) (lf 123159127523406)) (node (node (lf 88521357615255) (lf 140750105591868) (lf 88521357615255) (lf 88521357615255)) (lf 954875284611965122) (lf 2056379) (lf 1022405086409916438)) (node (lf 15637749927) (lf 123158994157712) (lf 3260709) (lf 1153018271025725452))) (node (node (node (lf 783713206245908618) (lf 7969822184643240591382) (lf 783713206245908618) (lf 783713206245908618)) (lf 3959857203) (lf 8523604047) (lf 126454441230366)) (node (node (lf 5972893719) (lf 846767995719483430) (lf 5972893719) (lf 5972893719)) (lf 11658900734477227950124) (lf 7449731119) (lf 117658348077086)) (node (lf 2214846481) (lf 1035945575865442498) (lf 140204310388927) (lf 1022425977802244128)) (node (lf 12550791339) (lf 119311307530389) (lf 3277117) (lf 5903651735997144842254))))))
set_option maxRecDepth 524288 in
private def p18515 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1316262845a94fb046c1664a7b86b6102a53cc02507bd29de14282b894c30b6c0974485890a2982112c22509c929d608780ec94e7009422b4a7185ea07c416a4a6f8a161392536c1f905cd29ae1428538810f011c0434a6983f2269a533c203040a10ca532c04100b9298e0d7822a94c30c6c4f34a5f8a9e14042c04a5d85fa158252dc00d051d270e4e1856094b30d341bb420187ca102a038c20100e2097252bc361081529560ef81c294a70a9406a402386b218040114a518c761554527c6310c9d29360ff826094970b0415b4a49808a01fa523c5990ca129160f182cc948702ec520c11101d90fb61f6801306f128fe0f584bc947b097412f81fd038d28ee0ff82e6947301140434a37944a24ca4fcc04513f128d6022808093ef077c12c49f38a12197a4cac5090b0d021604e80848cd7141c32f466189ce159a32dc0a70319196640a81410ff9195605d80ec87db10bc21683ed01d9194e0f484bc8c9b141c2c0464b81360212322c34d06f5190e08a89b88c7715344fb42c783c60b1a31cc0a1132917ae33085ea8c57198431546318cd618c2305c63b0c15179e31d85e68bbf18ec2ef45af8c7616ba2dcc63b0b71184e31d86128bcb19342f245cb8c9a172a2dfc64d0b7d18b632286388c53191432146218caa194a2f8c6550be1183632a862c8c03180430646098c0218822f4c6290bd1178631485e08bc7196c30440098cb200222d3c6590bc5146632585188047169c01145a18b42008a4e3c50913e5197e2ae865e937707644dd49b1814226c20c8c55b032126ae28589c68adb156c2b649a78abe26aa4c7c1d9134d165e0f5898e8b0b15742c245838aba160a2c3c55d0b0d16062ae85808b1315742c442ef8abe0bba2b5c55b0ad5069624f81a486a712741a944b3893612ca258c49b096112be24d84ae895b126c25642e78abe0b9a174c55f05d10bae2af82ea85db157c17645698ab615a22b3c55b0acd00262cb8008809301fc023804909c928ce41b813911791c2e134826b0e1528c626e8205040614e4517c3eb07da005a516c4dd09b6013c4ea4a2b91ae24e41a1891c945302741e08049010108360d4820c944f127c26e81b5045928964a9834311d1241641882391209288e00783a91421288608e8194937f1b5c23186e88d031a040c086f4930b23cc42a8299127117462e881248ccf07cc4c2462f842213922fac561137e17d22f9c47b0ae5166e333859b06890a7614e862f0c8a17ca2f6c62d0caa17b22f7c66b0bdd287e0e78794942b28540114a1d8046285402c460387b6180a50dc6450c5d0cb62ae855f04960cb22d1c64d0b46008a50cc62d0caa198a3d9c3390f65285e30c85c78cb2171a323c6610c8e14622edc1850bb6172a30dc61b0b7b196c2de4a1594161682509c0ad01c126b608980ec8b5726b42d54a1186f60f22324c6550c921462507c5d70b6719642d94a0d830a187630e85db8c9a176a505c65b0b55273e05380308b4b008c2d2861e8bfb02740184131823e00c2097c131001604ba20ac2d50bfa116a206c40d0a4210521a8c351069a102a313c0a70326181e01683dc8bfb17f43038626938315742a785010b0518de2ad89c0898f131c28689cf0c6d28260548030940f181c2fe4669872e10ba120c265048117d633485f5140b15d428b82d294070f6c32e4a0181520f7c4ffc02f04f527f618a897e93f7157c2b4852305cd1856335861493f3026c04049f786d6129a2e8c6590ba127d62d2802293db11044f649f38abe0c842c349f189de15ca31cc639098d197e2a885808b33166432f49ef8abe07fc19085090b1214ac17749ed87ca10c24f5c5230a6e103a4f4c55f03fe0c8428482e70a561622311c66b0c45279e27d85788adf157c2b749e5817603d2228c53b081d113e227802d08a110ce1f383e9002d09de2af83230b1109d613b802704e910be2198529085d0e9e1d483a7002d13d62a484f50ae9278e24d850306ea154c25949e18742268a4efc49b093e07122cec59d0c6e131a4eec4c70cba19ac31b46258cc218924edc3a50746005a4ecc0130259275e123827893ab127424f80168adb139c2b649d38cbe198431f49d192f618f24e7c66b0c79268e27589a2939b13bc2ba49cb84d614424e4c1a10395271e03e81ff063e09724e2c1ff04b9270e4df86688c6b195431a49c18a76159a4dfc66b0cb926f60e18505038d26ee0e18505131926e605c80d48b4b18ec2d249b7869a0de215fc1d9033206d215ac2b50a460afa4dac0a5032926ce0ed8247038526c610f805c935f16f44d6c65b0bb102e605c80b70a7126ae14282e6935314ac29b842c934f06640d949a583ca12ea4d1c55f03f213924d0c503133f0e84272499d83ba00c24cdc0b501a9266605a811701a9265e1c78030932b087c13d4993893615742a78538858f0aac163499180ba017c275822a931f0e6425e498d83b206640e3459f80460db42cf860f8cb2183a4c5c3d3006126261cc8030930f142c1e443db8cd617d21ebc3d700520f6a302c371002d15be17482eb0a4613442b7459b8b3618122fbc6610bed261613f82d28597156c2b742c9859600ac16449838876151c4c0c2c30ab125fe09182d492fb099427e8319068a15d4301897b8cd619a20c8c53b0add063e0c78025032112de012802b04f512d625a802f096d) (ReplayFast.packedGroup 6 0x2cf659f8b3d08152cfe21b8554967b0d5425049a18936268258bcb1709452cee14480b905792ce6314850c966f15d426182d287eb17c43108649053e0fd42ac4b358aae2cce310864096630b0c2ab4b2f958615d21a2c60306892cb62c58636949719bc3368a1b0c42128c2ab81a714952cae29582b692eb25d43374b298a560bb2315c62b0c7d2b6e56d866c9633128c2ab8b178c56194254eca1b1539196e08e865a947f08cc11781af03f6005a4bac6290a1d25be4bd857291c3274428648df87ae0f7c04e83c88fd30a640d547c381e202fe05f80bd0a711bfe01e809700ba017c571807f0c030e84285896e8b3f0a2c10182ec88ef0e0c1a480cd0c020d62163c3b306c109b62d085bd0199091e008800d0265064e280858880ab064c02a8247005a00bc1368933059a2892136c247005e00a40c9805511d2060416382790c4e1bfc21d839712e9091e0c9805511d21f0c163855d090e091c4998aa701520f7428383a104da00ac22a8381891e25d2136c27912de09ea123c19300aa297c5128a3f12f10156163848b00aa064c52f8487048e115401584bd11d5091e24488e480ab0e04017802d00aa09bc1368193072e0e2c1c8846d059a11dc1a188e511c2237c123810b0692167a23bc7e911a5091e472841911c101560c982c700aa11cc23b8b17048e189c37f4b1780aa0eec1638a5f090e0df41ee80a9013a24ac1de881e848f00a40178279119a12341cb892e80ab064c02a8397073225dc24688ea80ab01541d58193058e121c1238aa781520f7a123c487119a12341ef8ae5125d01560c980550916091a3c3c0a307b9091e2438247119916d6017802b08a9091e05087870aba091c284858704862c2c58c83de848f02842ae827504f22c4c109802f0a0e2c2c1ef4055832601540448183119a1f540458815165609e40f488ea80ab064c1638b171652122c3ea8815165e234c596805483a700ac5534055806a01ac2db85b50b9617945058055041209d425b82350a12189c079858710e6091c07e88c103a6001606f800503752cbe01a81e7165a01ac2da8a0b00aa082425b82cc965b04d40a98159114627944394b2981362cac13c81e9032623ac04d8b2b04f200bc1638487091a2ca41ee4b2b8a12092c2c34b298136141c2c3824b04f200bc01581e908aa25da58bc193162d2c9e08d8194964b12d44bc4b238a3614a42074b21823a19a458ec0290329189e28483250b0d064e1638a5f090e189c283858703260c940c74713887a10ec389496f89d62a520c9cb1d04d22c8424381930cd225d4448c46b0e31064e053802d07160e5c0c9896f12ea059c38c841f11212c8621d8718963b029c2438b21163a065401584bd12692c86017839904f224d2300c6010b8919a608e84548c4f029c24383dd005a0652163c4870cd615442c282c70c4e029c0b383dd071619a258ac39b09792ba608f82cc858f2c54135826f04d219ac24383d707562b2c16388e916320f7404e80a3102a1f5401a80550b5216cc034847715d12c661cc88ea959700bc01383dc858f2c541a183410302121c33583d704d609bc13482630cbe136426489f3058e0f741c58397085e2b2c51287e9891a253a163c02501462c643f480350fc61f9434282c704592c6604e848b10691fa605183ab00d216d4505805909161fa258ac5510b0a27cc335848707ae2c4c1d58933162a24bc1cb83dd0112029c04e80a3119a207c3ef8181006a014c2d485b3163201a258fc0bb13592c7605282790056065258dc09f14412c66134848716262c54497839707ba029c58bc48b11992c562438437091a233431380a702ce0f741c5842e962702a41ee8b11805e09e2587c2fb0ac12c36274853d05952c2e1d883b709c92c260f58a9a960f0ff42018538960b0f1404140c1818214e2581c0ad01992c060668ab314252bfe0ce81b48bc307640e145c3878a0df22d8c40501ad008600f801d004206ac2f085c30b62032c000805095ef007c00e8003000a2bda57ec42501e12bee01384ba95f302d406b4af780a22aa40664af5815e0332579c3f90dcd2bc601f805e95df17842e14aed806a01ac0298aeb941616d2574c03500d92b9e1ee8ae5804a1152571c03d012e0202502c97b07b62812302ca2f159210b4075860495c307840da4adf88ce1b5256ec13f01f62b5405885b70b96038256dc6210aad2b66235892c943328642504ad7822e0ab41674ad5807201aa0dec1d103792b4e08b82bc95a30fe40664acf8136092c1968048959b00b401782cc958b009c5624acb82220b32564ca2f08612b1e295853708612b1601282cc8c8b0e243224ac38c4219b2560c19703552afe10d81b2957b0bcc17c868a9577259c4a78337125d2ae608c80da956f07e41754ab5821e03ca559c5bd0b912ac601f812c955f01140964aad812e018a555c4d105d92aa62d785c0954f009413c4aa583fe0bba2bbc5430aed0fbe06183ef001e04b2551c0bb01dd2a8626c82ee953f14fc29c4a9d834e128a54dc39b097d2a660d484a28ad314f42b44a9783ea097254ac1f509c92a4e28483210b112a460f08278951f0b7c29c4a3194620bb253fc5850b0e14ac53f4a8d807a005a545c10d01d92a2614282e8950f00bc0158456950b138c1174a83873e019c27f83be9503044c07941c983ba072253fc4d905cd)) (q (ReplayFast.packedGroup 6 0x12045414569860e15a2098c1e7026101861b0800f00c1307e0f0821b04f5307621380f08563045c06d82b11779018e051806298370e5c2294c1989ce0b2a60bc395097530560f381d305992b46057810515a1304e05088a49823136427183c895ef00ac25f402195ee0082607c0a7032930361fd89ae98170eb45764c098926115a603c1a3040d30160538a209807046422b4c01813a020a4c4c1e913112ffe026804b09c91a1611c868497fb0d341b04bfb814e0f7a255c4ab07860de25fcc287002d2fde0f484be97eb0ed41b049cf81520f622f0c1990bc110ae08789ce86b310ac1ac4a6b8abe29aa5f5c24517cf026c0244bcb84d2143a5c9c38b06f12e1e2ae85090b02149c2724b61822a062a572c5b30b8e01ac00080de84bf00a4572425784be136412b4b0389a20b2a48bc49d06c5231604f88a5807e0172373c6e708ba1184374454d8a9a10e45284875815a2e4a373c6f508ca1b9a1afc0f9160508ce119887501762fd4452423386be08cc0178417005623145e58916922b0ddc5db837a8183030c06048c597ce0d7a3ecc0350fb10d7e1af88c5122a125c48e49158466211e0158b608fb3022c02945c98056009c0c5435f97ea229405a884701f602ac5f58b870b92171c2de85d7019a0fc41fd8915123208cc017801306be0ed43ec8091091606125fac45912312fce0cb81ba92370e5c01845ab812200dc2d58052846708cc48d4bed81462fb25f8c38b078a0dda5f7c5c90b7a2b425f6c00b076a017a5f5c143123108ce1cc84be845308a42688232974704745d14be982c21bfa215c42b087d2d565aa818497cf106c48c4bcb979611525f2c09f00bd2f8e04f805c97c30d341c4835e97bf00dc0294bdd8202050c5e94bdb8aa22c322edc0fb026e176c0704b9b83d600c25c9c0f917362e4a5ecc4cf07912a8e0af8aa297af00d4045806a97ab0e341bb4bd3815a26ba5e8c0bb01e12f3e01e809700bd2f361a4841f06d92f2e248891c97932b8c18f8b78932f07944cb4bc7816603c25e2c5070b0d2f0e20f8b0097830e5c2498454932300fc4c84bbf833a0a3a5dec0b901ad2eee012802908aa0f9422b434f869e0d825dcc00100a5008e1a4802285470a8c0da40d981b20a941588538976f140c2574bb582022bd2021c041008613925d9c39506c52ec60b78a48975f088413a45b1816a16c25d6c53b0ad52eae0898aa2975319dc23f8682974f025c02e4ba587ca10d25d1c09f00612db61e083c709c918461cb849107bd178e1c1834906da0d642f18610961b141c2c4466785e60c4c3334a05862e07c450249bf860e2c32369c50716da161a127c9bf08ca119c3694245848a093c2724477815e0fec23b4ba1815e0a640654607804a181a5cfc48f07f218760c2861d087d186e066861b087d2e760078082960303e4056814f16012e6e55980cc973300940148452935f06144d780cc931302a44c449f5870e27d23ccc33b066a1e625cbc04513a92b760468adc972b1d4c0828780972702b406f4a1f943e1e3a3acc10902021d625c8c03700a12b8624f8ae0963b00b458e4b8f821a02cc06b4b8d8936165a355c4e90d56147c1654ad385922b4c1664b8b83ce0b325bcc03d01051c9e3d181d10f291c8e04880370e4d1aae18382c909d2147c39186ab16df125c2b34b6b821e059c0c546a585861a9250bc11501b51eae07f841b0d5f038450b843e8d571aac24d84b50f551aae5c087c517021e140838723090e0c1c274858b0d561abc5b5821f16e12dae5ac876909ba08241168b6b0e752d660868b5896d702445798775133602d40e989d5046a00cc02280510ea216a409f85b300d12bce0488037026e1c9e02885ab8b560612357c49f0d5d1aae3c2849f0d562dec357c1b503c22dc2355c49b0d561abc1a1833909da25d427a472395e613a4183872716d61c8c5b1cb810f091c8e24d849f16c60654016802b022a06d425d8b7b0e452dae579830709d22dac3c2849b03d612ec01682ce95e72de45c08727060e13a45b78af30f562e2616186a895e7079c56b82cf023e1efc3ad85330a3e103c5794b6f89ba127c1168b6f16e12de65c08307043e0b245b84727893612d43938b78970f03ec0704b8587f61a92513c3fb0eb11c9e2748307144e14cc24d849f0a3e2dac5108195005a00ac0878115036a12ec2078b830f7e10ec21e8b7b0e4d2e0e293853308612e0624d84b496ff127c0f281b4944f009c05180a9144d2df61c8836096f71e3c3ad82990f552de63c28b7789161f02573c39715cd2dd608b80da96e70e4405183b507bd2dc63d583430f452dbe0f181b48f7b1df43bb82990ea51d9e3dc87bd083a1d9a5b6c16f07912dae5b18b2696d302d45b3c03f13a92d9624d802d005612e25b1c027014a027c5134b61804e06525afc0a907b92d7627785430ae916962d2843e96b71324268825c95fb044c57e4b598166035230fc3e901e1182e1a683628857182c30f4429885210ac29c4b57903e0d0c4134b558bb216f40654b53816604340784b518a7619825a7c0a100b912c60ed81e909612d36145820305cd29562598a5509592d2e08c899a969302645244b4787c6116a4b7c96f0c9d2a7e1f28a9e968b141c13b4b438b2a19aa52eca5d13a6272a34cc45d0d3129462788a5096832ce433245f38a9617ca59fc5990ac1) (ReplayFast.packedGroup 6 0x1afa250c1f30941337e290851b0869279e23f89e699bb2c444e74cdb85ee29562b086650c522f2a1b9c37314a92fe61c781e5097d06c62f081b117f117462e885ba99b313ec23f857299af0c8c2c249d393a6158229fc53f0d6d33562b88c5299a70e341bd40a5814a09ea668caa906bd2e6e1cc8b9a999f20d409f8894999b01f44c383cf06f5332e2a18572999313940d1828e9237047448d45e586361b42002c5cb0bca0012663c03500d1304e10f8c12998b04544cd4cc3867624f2537c1ff14dd330628686290bf532fe20683e706c109b6056826c988f080c62348d585ee235261ac319186927ee2a8858485470c144fd419d833a0a8a65ecc85013605e2256c54f095932e60168cb894e700a45394cbb80fa261a65cc02507b126a62ae85510a7210d44d48113196f02fc0764cb583e60b4a659c42f0716320a658c437093132762a98c9c850314ec140419189d20642657c2f30d591abe07f86ae81a714fc205840f06ba034a656c4d7077132ae31085f8952b156c54a4ca9865205da653c3930825034e0698030994b0d54209456989d215a2651c50b152d32862188553136d10f621e86ba993f0b441844c9d86ea10d264dcc99023e126264ccc1b09312a562858a94992f03a422b4be586e20d4a1f9c3f316b92a664c6825893e3150c4f845f389de17ca2f6cbff0265099e24d84b50f8908361338a990bda0832324c03f17c90a4e2a1866f0cda0fcc50d862109460a4c2ab43f38a8619bc3368a1b0c420fcc32444a1873e128264ac07d02f1324e26c822e99232de40bb4b3792f60f6c59b4c8f868a1a6a646c5510a7125f6161854312f9322e1538538991316542c240ef821a03ba643c3750aa6140c52a45dd8632321a141cc6305dd0a062c9856a835714f42b5400985060a0400485dd0355321e27e857498fb13bc4e1497d85f225f2503c4e718f90fd618b8543058609fc17983f50bf317e464345198a3219245038c878cda2cda642c17902ea01140414c83886210bc1f5837899032de40b94b1180522c4263fc2c30b3531f629e85668c5b18b41774c7b85c2139263cc31505a509de2a8827686cf0e441b3470984d609a43844af797fe2bda63bca21023a00a422b4a3b860a29b2064c0c90b550a76161829c8a030c8451d44ad8a0212b254ac4e90d562a5263ac39306cd31ce2a88c6e966713b42a28b32868b0b0c1a2429d85f20a72638c551085931be28483250b11221e44383b88c5b07e418742eb85de0bac142830e89ff07fc18f82ea894313fc31643f38aaa0fcc25045e789c608b20ddc1bb0bce17320e2c4ed0a1d06660cc81c4895313b42a284a886af286c1ab406b80d6283c0c24c5388ca314a5aac0af02022d52636c5450aad31ae188819285ab0c4c0f982d496672ccc4e5435786ae1282634c00b01ad2c660b1818a95ef03040994517805a2bda14ec1a91632128c28b829c987313c41ab862b894218ac2864c31896e2e2a5fcc4af187212ca49fc287127d2136280854f095d212e426884a9027239c409815910e124fe0fb8c30868f09ac1a348d585ea1a4a40cc1471031221e1e983629047019c240882290d7232444c814f10cd2036406886b02b22352426c3f907f624fa3fbc84d110e051c3fb484d828604fc414480b97f2202a425c84b07ee2132405c8cf10d205644054bf997f222040a387f49137226c467814f10d1319e0fc828506020bb2534c30114d13196464886702b22022631c52b0b112a961908aa498c3074c6264c5f860a07e427482ed0a460b2a62ec4a10c56143a62dc2690d2d31661c9836296072c0c17649d9801e276262bc31f186d3156014802d0315314e62586be98a3028c4524c41931e096413081e1188118c6318863c989f096412b850b14693136052818a928b09ac34a487f929621fc20f89449897162c3604c49935226b421a4c47851630a41774c458a8a13b42548a4f0aad1c96161872496672ccc2aa4c4384c2310604d827a987f02a413d4c3d83fe0c7c17745798636120c2bc459d8b3a18f261dc6290a252a764ba8b5d04c619bc54e822a98730e3c25f4b2b8a362caa531c1f714c530de0ff89a6986b09a44ba40ef816603ba5e5c4f3179530ce27583b895a72b4c15b4c31835e06924c5c3d5131530be4ba8543067a2b6a616c1f9045530ae614859e95b72b6c5ae497589de25d45ae4c29801a00440964b35966a143a4fdc4e903f227ea606cac316b9270e4e185749463157c5184bd3820230321acc38706b12e7e0848b9e870703ec5e940238706008a06cc11701b126be08089ae9817022c6054a0585ea28122edc0b10bb52f762458bdc951702cc5454b1583d62c52610c50118412e860818ba095e703ec5794aed820203323f4c08b15d9075e0eb87e895bf118456f4c1f8142307a60ec11318392f260f28c16858f0e6416344ab871e12aa5e0c3990ca52b0608e8bc0812f025c5e442a383c60a8a2d8c1190b6118ee2a88a92839f073c56044f789ee18ea55fc1e1157d284e07c8a128c73079c31c4ba7807a2e9a613c11515f1182e1c4860a96f3025c5bc41938a9e064a612c4e7032129661c48a58937706644dd49b7871226da611c50b00fa0982610c54f14a90d16179826906892fe609f81431045166e17d82690b362c3a30dc28917f10416082861a868b0c4c1a286669507))) (q (q (ReplayFast.packedGroup 6 0x1dd425c85d9030a04d43e28491148610d422a44b9941616f4576805287070d743da806d19f60fc41c980590f7634041c1435d8f6a01b467f8059019e1d541a187570eee1d6a067c7b500da33fc1c98c170eb61ed4036839306ba305c02c80cf01221cea067c05902021ed4036839319fe305c0548cfb07e212e42d685bf019e0a44570813116f512e63da806d072633fc1b2835d182e0eac67d83f100b21cec0db87d90eea1d445cb83838f822f743b441b781222ed45548bde81a702bc09c89ae813704fc1c1407981362ec2036cb8106ba126c24f806d004e02a40e381b680db016425d8109093a1ed41c88361075614cc28f8917081e0d7424d849f0b52042c06981c7039a1cec3d180791706191403685971a2a137203cc05906ba12743da839106c212ec28f80d30e76126c24f81c7039a00ac0e585a9021604241d58533122e103c0598adf01da00cc03c84b900a506de39d872700b20d7408584bb021212743da839106c20eac299851f122e103c24d849f0b462e0c322806d0b422874505820900a600cc01b89d501a202d40db87348b53346c069c7b50722245c24e836106ba034c39d80590976042424e87b507220d841d585330a3e245c207849b0122168c5c1864500da168450580530fb200dc3a88d150ee9168e02c8091021202cc0868adf01da00cc09a8053141617642478184897312e450a40d38a66127c0e68a1f01a606d22cbca1d0b46082410585ad131e2f7c3b644b989721d4226ec5a3143a16b4104820b0fb2263c3a244b9893a1ed41c883610756016424d806d136e0eec25c87c089771ed41c887bf182e1e7c02c87b506861ddc3d444b9828e1fa21aec7670f69063625c86e482170254048873880db343c3dd40598f6a099c02c806d06ba02640c6406d80da042c3a844b988ca1bc2085c05904ce042c0538115031b125c0ca410b8f6a01b41338059021634c41ca8c170e921ddc3a5849d17660fc426984dd0a6a126c28f8cff092a19a439e80a709762f2420b81df0e8a0aec12d8299031a12e40b381630e7e1d04580874e89731d1c3a682370e29042e02c809904ce125c5b2819480b301b43da8533093a147c3a187851766042c02c840e821712743c28cff0f020e541b083ab09361d9c2d48597182e1cdc25c877f0efa1dec3b581cd070a042c0498a1c80b31d9c1c88c170ed61cdc3bd8093093a0d841d5891707e233fc5c687530efa040c02c85ad0b7e033c1488b7f0f791dae24f8209196a1daa2d4c3c5136d01b63da806d0b521e0c1c889168c5713cc31547838f0614cc28f840f014e124c299851f1442103a3c1c52709a634a424b85810d8213ec31545a989360eec4db877f077a1e0a036c7b500da2e04299849d0a3e0e44053891706c20eac2d487e9026a2bec3db840e95f704542d4849d07220d841d587e9026a1de6053818a8b531d9c39d426d81f209b20c6c35d031901b624d849d07221d9c1b08737075600d404580530b5216cc03682350f0a2bec3bc82390ca61dea1b2c533093a147c1b28d3306c12fd604f8b608f6f04740c5435d893a00b40158025023a245c1b085330a3e0d74207811500611d9e24e839117e91d962498c048ec71d9c3b2841908361d8a3b2c7b7083e1d92551c10f15452d9e05d8b669a670e4c2074d318a66127428f840f17652bae57580509a5f0e346804d2d823231a61cb84548f6b126c25a87b495bf02cc4ea46f598d2017236bcadf0dea117c36b4d2b891603ec0c24d29822a303a678c49b093a33c2693c43d087d277e0ed824913bd2ec61258bb09a4b0e5c22b4b19813e046c58c4d2382363132690c21f04e9347e04680950e911d7e3af813702721cfa68ec9d30a1d346e24d849f1a33076c0e34d0b8a6a342a68bc09916c11d7e3af814b0e85345624f849d008a02d400b4d1385b60c2a688c1230d05343e1c287be9a1b047c166802f08ad342e6768c3c9a130ab41644b75855a2dd2676c1270252275260bc1e919d91dde24d81eb182d1dae39b877b04161dda3aec75d0e8204fc3b547358eda1dbc10587349a0f0e6c6764d058c1e0db2681c22d0619340624d849d084a0dea67fc40519f533f6087818a95f7077c4ef402980522bea13dc1db04f533ee1c9891699f32dc43c24cf7813e12545104aed80022bb25cbc0bb172d338e539862d872e0f72106c1ef041917f61cb85fc85d318b41744ccb87ca11425ecc4c917b12cd628383a1079128ce5a88456938713ec6654333946623aa198c4ef0a86338c4e1833106662cd2671cce30ac10dde1c68afd084a004c1bb424183de0902624c52b189101ae01a806a97cb0e841ad8be499eb13a416545f589fa17d2679c2c9127930de1818c36905b04e44164cf187160dea677c3a900f60f22250c561094219924eec9dd0ac133b624d84ba99d714f42f081c303ba0ada65ac1e503652fe6145820305dd0ac629e82b705620af2501c4b317f212ba37dc26b0df514fe5018cb48a7b14f429f472994a21ca2592ca5f164929462a38a5099d312d44b04ce792c2255419f88ea99cb140c1ba8c9d02d60f22606c543181a1552671c4ef0a861994331865d0c5218844bd850f0aae0cdc5ae4703890611ec38149c389de270a670c3190d2d270e2a18c2f138514f6232853c9587117435d431b863619ca4f8c54313e22b0c2aa453d8a7a) (ReplayFast.packedGroup 6 0x250c43945a38b460f7a3d5ca190ac10d0629e80cf132612f2136c851110a1f8c4ef88268417098c1058a2a84a32214458814b104d082e1a0833d11a502c6058814f0f5507563c684d30b11024e128832680431f4c0498020811f023c04987c881c702b40714021917e21c43e981d5041600841364a05912e04fc41b49df806a250a4e1c147027e224a4dec8571346225a24fc49f0a6a06ce0d982ba9363028c1ef49af822603c24d1c45508ae105c1f8835f94262acc1af4999871a109408984548ff305b45454687957a1a8417a8686800308e400046398c2618e409b813d0ff1263e02a867c8c27263c31c8612931f1ffc42c8159113d250e6688050926f0d6c00b4917850a1ac42958917128624da4bfc3130d2d250e1898c6f0d2d250635a86b914a21af249bc3170d81245e47c83150ce523e614286b08c470a944cc44c58246188c1ed84c512fd1df6685877c9133276c4d1411b8932046c0538b9a90a714f46454845816a2ac2302c3e50c0a068c29c48358a4614dc205404b808a012c12e461d82121872417c36306c20fc41d581b6903b027408f8b9a900302a41cc83d88c7304e431c47f19002226409f885a851f003414741a18342071a3f3c4cb0acd1bb623d86ec8f6f03043db47c58cfa048c365428f80160a3a3dec9e3033e321a3dcc1df00611ede52d81328e3b13cc27884ed0e391ed61e883cf00611ebe2418ba88dbb11ec23f86dc8f5301f45ad46858fce248c10589230d0a20ba3d0c861027e20123cfc253145213923cec53d050a0c0c581479b84d224d2158c53908160d5402c41e3856214f401581e3177a0ae23ccc0b50259069e30686210946155c0d382c1056d16de277826b140a18f428841d1805a29e2067c1e503d60aea063cca7081d01a60f381e3045100160458b908007031c207400183a200142db80690002000c0674797864629fa3cac1e1056d1286264858083b30bdc250419983b206621d1c3a306a51e4e05183d88f230e441ec4189830e062401842658d2e0994346478f8a66329402c478d8aba32323c5c25f0c211e0e1cb8a088cb319640ab814510e50d9608c83648f030244695477f8a6e31223a2c52f0e891df62af8a6e819703e40654747813a1d1a1bdc38d06f51dee1f58be48eef022c66347738a7a29da3b8c53d14d50ade29e82b6857b14f415e42b98a7a0ae23b7c16116911db629e8a4a801309fc004476b8a862b6a3b3c53d16751d860af8a8a819702b406541d783ae2374474815d1029075e0eb8969028a20d20ebc149028e20c20cbc19703ad1d5e186830f05be0aee29e82ba8eab2834693475387720e4404e83dc8e9f107c2ed435d82320d741b240d3811a034a3a6c2fb05fa1a1a3a5c11714a51d260a381848e8f0f14040450b80fa142c18f8a4c8383142c2a98375096632ec67781c1074e28bc07584348e8b04641ff83648e8713c459c4741808a288a39fc0a716c11cf61f4812c8e7307c417a8c788e6f003c0098132866f1cd446e833711a51cd61a18cc28e4f027458242898a7a0a2415e470581fe03821bdc42515fa004c1bd4231899213641184701903a248c11e88f88b0713242c145f5828a055c43342978ace13a418441bb837624dc14d884e852b0a5c42241bb852a06ea18ec31d03e617d2378c3bd0fd1143e277850e8dcb0fec4a046c784ba26f412b466992da0eb43f5447588ea270a2d1c5a3077118e60a9814b10dd184e408814f0fe1183e0c088d28b9b14dc20945a985ee32ba2d3c51b0a52104a2d1c3a107b9168642883fb1285165e03e8c111845137601a808b15d6331a25dc40d049d0e261c48bfc8973049c1468c3c893b02741c583c5173a0de20ebc1d715de2e821c1c53d05910db63268a5f06f90d9655c853d17790d761ff84070a710cd622e86c683770a644294183892e099a085c49f093a2a32036c4db09960ee200cc09100da00640bf873a803301b40bf808d00321d4203fc3c500350066036801902fe14cc0368c130a3e01641aa8b69082614d424f8abf057a1d6c0c18b848037126c24e8b92803301b401e808900fe020c11a810b13aa02ac4ef817f093e2afc00c801b0ed21e543c78adf0eb6060c06585bb0b4e2fca03fc10b007a2754055806d02fe006400e808900b2149c26983bb078a1f043dd876906922b7c03f875b0b121b040c180cb0b76183c23d836c83071d6c24f8abf0f1e0a6c5bd86390f5d01fe0b8824b00fd05fe1cc8c168217042c09b81430ee5042e01e89d50112042c04183bb078a02ac00c80df00da00742e6861302fe060c22c87b88307037402c834906da107c3b187c1072e305a0bfc0590ee62f343b8410b807a275408580ab0032037a085c06d049608d401e89b113be127c55f801b0b9e17a408583350f1a2fcc3c9410b8f222fcc3c540cf8376037a036c09500b2033c1fd875500da042a067c095021601641aa85330a3e033c209806d96d201b2067c0951a3e042c06780dd0a4e14cc0c1817f06ba1c1457183cb078a2ab438087a10f3a10d423386ab083e1cca1aec35d0f3605bc036435d86721e643cb887516ea1d52067c76116ce01b63b784590f41016602c806d09162e043e0406d893612d40368059019e2dc2036c0590f6a01b467f8767019e042c1ae810106ca0eac67d83f10726149c299811f171a1cec1c181b706d2)) (q (ReplayFast.packedGroup 6 0xfc456086d7090e112c1ec89cf158a027410580d284330ae452282bc80030084000864d0a36297c2d3864504321b4c29480c7069d0866010800114be19342d386450a52146c0638ac10432044c44980f08433193429585290a36031c5e28323114e0d041f8813502e601dc0fe844d0bfa21dc14887d304de22f4475884310ad000601088670e5a214c5608a5f044a189c09a85cd0b4e16142c083230f96132426c886b0a7a159c1868219045a0aac4dd80fd07ae121c000486b8042214c435421990ee0862433c0211582219c4298a0d0b4e160426488a70a7a287c2b381730dae112c45dc09d07b1229e14b853b0615214e56088a70e5a0e4c1ec809d149624ea000c08f096a00040c285d7106e1fac4b989790b66214a453c393158200843138361001e004c60088a69127004c1b0486b8b4e16142c08323099218dc1854297852e0c2a433c32319ae161c2958aa090a70ef45eb484380aa2d523e5c16f1471023e04787ca908304040838850836706cc528482f90ca050c45d475389ae136426483b90ea60d6c027861a85970b2c43547c98672249210ac4d9099208b410a8bbe8003233440a8873000223023c7c8d50d160bf4367478b8fd623ac42b882f1179031602d80c50ebd070e0cf81c28ebf13ac10b84e48ebb03e408188848e17233419c89128ddf286430088928d431d7c3ae408f812a023a117c4eb045d0866186830b04322ba415d46778fd6215c47581b71179187e07d8107110916d62648cac87fb092c325433f841628ac466833f12250bae47588bd026e225a136c4070321097e0e88454827304e441841b3932606cc403813f10c907f61cb83de836704e409b87fc8127210c13683430f91011e175830c8043219c0d98021025e124422784910042296c283855d141a26943c583a1184a139c63d402187fa06cc52d8507004215744d2858b0a76097c2da83970f1611541d08c2509ce044c50684e514ca0ee41ad8a9b0c3e0c240238b3519a6064c049884c808f2834024804703fa186c4e1461f85ba081410189c2836706cc1fec61f134906ce4338491072e008452d867707fa141c2ae8a0d134a1e2c22a85b507423094273811f077213945ff835b05c20c24099861b002206ca1fec3fd004219da33dc70b0dde155452385608cef2e9c3b280a30ced0ff61fe88528c3f162c22743fd892234b42ca853b0d42296c28380210aba1e2c61283a109ce1e3c30f884109ca05cc0ba83fd05b2094c2bd817300f6031429c8c0709c919de452805d0016229a2a6c67f0cf619e42a6867691cf05b45d5404f874a013a453c9af02e506864c681a10575219e2488d2c8beb17d443348a1840a020a349c74d0d260be4356487184d619c242dc9db126e0d4a429c491089d20ee2ae80c114ee2bda062c5350a660312365c87111ce053c450462f82322be2201c39b097a00ac22940218922008219dcb1103a6114a010c021089d0b2e42d8143026e229a14ac2210c5d008e0838022842b132426c84d310a608b2010c491004106461ae82a914390086696855d14b6141c12f8021141a0b2a010cd2d14b61a8428383f10aba28343c583a109d60e5c1dc84e508aa100c1ad81fb03ee00ac08f8113097e005c0c885070aba20ec10a82110d9615ec010833b05291b2e2ae80c1004228f45c4834312211aa63548c8f0d95267e28388de8fe3202c3f886128597165429d84e90596010c10b899f00bd1b361d08c328d43125459045a98b521b3417d86a08e7b00fc39e4a7993360ba418545ed81820b6c2f6419183221652377c5470a8a1bba53bc323025929be01f8a6b816a04ca52dc49115cd294633f867b14a219da529c4cf150929362648c9294970c8c0bc483b937e165207ec83b01f928f63f088af105e213a50fc55d02261f0a112c38d06f9085610a8224943b04644dc461f8226115430f80c69433074c588845493ff064c2848a98934b12442ca493b8e6e0d82477c8e708b22282419c33b106522fe58b85548e1b09ac38645e7899e179a1a9c01708660d4a396c11317a10a5641988ca837706ec14a88ee8e532d042b046cd8d9a1ca4396486983c2310c13a483f843209d241cc39b134903f6434883901fa20fa19dc33b068624ea45ccacb187d224e25b8892910703ec083888290830e5c2098bbb0b45008645f88d11196210414c802090cf231c464815b10cd224e12f89ff08a9218e4318137027a224a431c863028622e250ac3970b451fce3f98c64941b147c3c745cd8a461732062c0c513a91fc61a187f08fdf051c3f746fb84d21bea43cc1930a1228f242dc85b027a21e20a0c1370282050c45a49b7910204f442e493197b615440c989309077040441d4931936e10d23f9c7f31262051c43c478182861e02504c26b04d213724efc1db006117d62fa87f392621fca32cc6591062237409f888c90d3040c08080f910d11f2640a87d5006a1f223e8c1e103ce0ad23e5c7cb1012022c3e841ad835a0aea4e1c4330826031449b4993914620540a58872926304fc0a1881a9223122c498483392220ce449147fb93861fec0a188329077041c07d883a92870c940bc47f18c721fc243bc1e103ce0aea2fac5f5027e21da3e5c091011a1f2a421c84910f61f7c4a18035103d1f4e4958849115221ec5e1893281a7207c466884901a622a23e4c7d51086) (q (ReplayFast.packedGroup 6 0x23ac3f58669117a187c2d540a181420c343c7867b1239028610480a105920ab403440a191d6220c3f587231179020e5118a6b02e500a601080010106113c08c8c990106008401480a10002046406340a18c4e0cea041c001010600845a980291582028452f839b15c60722050c2eb14de0282041cac1000210140108a5f00520e6c08c8437178e065c10585b50b02161c0418b8b02f6266c5308b2b03c2262a041c405041616d42c0852b0896046405489df0c4e09d413c84eb03c2020c18580b502e5065e69680008143189c64040298002046460d80290002008452f84b5032e028457180ef039310dc1294197805202845fa8000814300a400080210c4e2de45a98ac102e6292c5374029800202840108a5f086e00a425a8d2d15820f540778a5f032e28d4129419794be05ea014c02900020284077802114be10dc25a819704a505ee1a08a50805300840008119014210dc0c58a5f005203bc32540a1804202842648587026a297c0bd816f096a09ba0bdc021014213242c3832314be05ec25a84e709d60c343c7896082f700045a98ac1032e05ca050c0010392134c010840707fe15740bd822d064615fc0b180a10a72188c19f422d800210140108b530c4e2b04041817882f70724269800107fe101c2ae817b0afe08b429c82a5143905ee000840500422d4c313808302f5072601086270002101452f85810a560a241648ac515d2072406882af005e0f64185c3b909c606944ed42898042161c116c32301420084560833e814300040108a5f044a0282041c09d032e020c1d283b8832f0e5c45d40a1880e159c202830b061a0344159822d0bce07ec0fb8352800300840508197022615340008397079611520cbc6271501000600085cd0042028456085a91a42044c078800b11ce2d3c10d8289017a084c17682090a9a15b400889b314be10dc60a81968b532654540872d1921065e2d488f3120224e442a8197116517360508a810142044c0108c1b000215341da85a70b0a283450f853d072e11541e58b511582297c21b83230592229c2d48a2a8a9b0284089800100420e5c60d87930c9a30745f685a687370e6c32941b3828e050c3fe40a1800200840d9864d0c8a06cc010864d0a4e141c1cb80010146028452f855d07fb1bfc2e641b3804200041fe854d0142297c57184b5036519161da83cb0b4e113a2a6c0010042297c05183970a9a08941e1836d078a191451185a700be0f2c227454d8042000405180a114be15741cb854d0c9a141c29386ff166a1736511805e8a9b0084050843714be29421fec001013e04740c580a18002008452f84370c4e0ff456084b505d61534050827504f2286419d821f01021f441e585a912c115360108a5f096a189c3cd869685d7189c19182eb1495113636d84650dc10ff60008bcf00022b04051837b95e205ca175cbc516f102062748b2c800302040008a80856b134c58385b480030204089802101e2002c52f837b0c4e04d400084b507560ad41e583d501060baa15ac081022631a2040c08115820ad40108a5f000212d421b83fd089e0cec4ca824b0796297c12943fd81020ad400080210aba283422683fd07961bba226c0010042297c25a8ac1056a10dc33883cb04a706cc5284081886e00840008a5f096a0ad45608671079608941ea83cb090e297c2268c9b0a9a02145148081138e26541298b87001e139c2e6833e8a9b15343f9880b0686034a226ca51089a28d40d9467195820ad40108a5f096a263c475889702862c92325ca5f0316294404c8837112e056459242b595820084313813514be000425a83ab056a28640e98b8b090e03f41e58225197a0bac03c88eb0fd616ac45e42eb906e2c943f586f112e50ad617582b51582008452f8001096a121c3138a5f07960f5424e8083190a003c1d280450646113464d833f0b9a139c44345cd861a13ac443444d87e21f4c13588eb112e1fac57988bc85d7008409a8a5f096a113c1f8889710ea215a15ac02114be12d409a826f926a20dc50487ea83671fec40940d390e623a40ac881480030004540802114be000406981b317822b04137833b138e04bc175426f978a141c326852b0a4e0ad452f83970b4e191413742b580f2092c5678327175e2aaa137c50704dd06ce15a802114be034c19d89c700020ff45608437025e06ca1fec3fd132a192a15ac0d307ae082e22589ce81a70004540821915820004010820b056a297c25a80d288071e7c02440d387a20bac0698a488683218c36542eb85d619ca15ac20b00420864560800114be10dc15a84031936193428d8bc514be0cfc530824f0ace23bc27488630cfe2ccc33842b5872e082c283802114be19342d3864504df0d3c1e4425f85b60cfa10cc39704bd082e1cb8ac10002008421b83d9013a297c0d980d314be29440ddcc5b0fe5034e4e3812e818f2e640c5400180420004313833b14be100c34b8c7504d21acc3ee83ad124d000600080d3018e00843cb81bb0c9a169c39b839706c106ee010839707b2273c562833e818f008406980010f2e058c2c2851b0a52169c063893a81a700840008a5f01a60e6c3298839162a08a415a80210f2e1a1c48e89850e19034e00080210f2e189c069864d0a562b0402a81bb0432047c15c41bb85921aa41e8833f04f2078434f81bb1309034e0008021175a) (ReplayFast.packedGroup 6 0x16540108b1b009a0e5c3c389b100ee014e1cb8c970042028c035804d00a605ca035c11915720c1c37a4053872e1e1c1e389b10762156c0628ba68047147c3f34021804201341cb802317f607f41eb809d02e6109c0598425145a2e3c2038191006f135426f83c88047008403584050b6a00dc2ca865f07e20eac08c84170eca014c0ea83c50bfa0eec03e86cd039a008c2a689290bc624aa029c06b009a008401b84050eca01b420383e502e6109c19d8b58809f133426f83b8806f0e5c2ad8c03080e10145a8806d0afe0642010c04f00d600842218bfa8043013c010806b07e201341d58a21004e022454d88bd0fd6215c01b80530b5a16fc57a810308b22542027c04d004201ac506804f0aba15444fd864d0cbe0c8c1eb85b5114e1d4c583404f809a0084035844307ca013c1eb83df013a05dc0b984270dae28342ad853b082614e414b82d71951013e1f88135086e0eac027808f0776115403e833704d20c44116408f809e14c4512404f919a1f7c42481b711510086035804d08860f94027808f00420f7c04e8173084a0a9c2c98413069e267a047c3cd144201de03b83c50b2615445868171174901de0b98425166a164a027ca0d08860f9417880c703aa2b2c1eb8177062212fc15385930b2a104c3c6855d0aa231bc0b9857d0aca0ebc13e80bd084a139402784ad03da23e438e8cc105a501ae026806b0eca0e5c64b817480d7024c671806b00ee05c4047406b809a1d94035409398ee024a063c3970187029c1ee40938186085404940c38b2a024c0b881d500ee164c2a883c50b1a10d41f58c5881270134035c5a902e50136026816102f605bc4fd804500d6046405a85b1133618bc20381c902660acc1f883e508860b8418082df084602740ea83c70782237c2fe807d07560a940e680230a9a24d2035c06b07e201340b5816102f605bc09a833709c501ae026817b02d601ac03b808f8dce07f427383c519be159a035c1d5009b0134061844500d602d41d2899a80d7013458d8227009a030c22189b102f6030c1f283a119ca12d40518b73018e169c1e18ba502da20cc475404d818605ec026855b0a762d442b384c90996133c03583c9018601340bd8b5107ad01ae1f2842307120644209404d8186089c035804d0dae0f34510404d880e0f941fe80b502f20b6c09983a90dae101c2d8804d0b6a108c1e4406b818605ec1138443088a0f9409a806b02be327425a89bc80d7030c0bd8227077604d4035816d066e023a035c3bb07e204d407e809300d5089e061844302f6089c2a889fb14be0b6c0b68ba50e6e0de21fec42705be013436b4227844e029c061844307b9089e0bd80eb8a6228da061c17b14e611e457888a5044e085c373855b07fa1aac2b380eb0186146c6718b0b078610d223cca7308f2047422b802f123511e623c85a981d2349223ccce302f61b9c09a817905b611e22c6c39707be139c2d14479877629cc047839707be0e8450383d9152a0c2222ac47908a90dc619b870b124905ee0bd816f042b164c2a88b0d03ab0274316417b82f6058c08e82a7042a309c4cd83e50552164c2a881d4842b05ec153816302be08541f284131262164a10acc7702f705ec08c899b0c5e14f415483e506e2085424d84b519f10dc61b881d50b2515fe2a8859286e3109c0bc42a78ac616520bdc371141a08540bd8bdb0b2508562c985950aba15442be85630aca17b20bdc3d7072e1e1c1b88179084e085428e8523056a16240bd421582f2109c05d8acb06e20f9454d83970f0e28341ff85930aba31bc0c985890f1a27243db8215054e245c47a868512050ffe2af8a8e86e30e5c1b88ce285bf157c16f437188ae29cc2c9859503a215442b18565166a0dc41b183ff0b450b7e16f8ced0a711536384846f128914c6298846d08de1b8a298c6f708fe1b7a1ecc26907b1023e48988cd020e01ae04787df103e24cc466848b00d514be3f4883689c7212443a887a88f32d5c1a187e90fc5115640a87e90fa90ffe62886ab0ab603041fec03f114a0c1409943d98d321a6a011c8e912a624cc4b58971012a008a1d2c03f18a20c0409943538f4a1e9c0c8852500860baa063ca0d018e14740cb4093811e09ac049433b856606443b884cd09c2340a175c5270a4a01763af805c85bb14c429a8190832f28345b98197082614bc3af404f8a62013c66442a58f72069442d404d816a101403681330322013426683b8852f0d3c1c4898685171b0c1a286a285131b7437984790dc509c64f8868284df27344e8850e84a70f2c5e7422d981a1a72105c27304e200c2027c35b160e0a2c14682dd009e005a0f0c1e10dee11ac37941e188de1bb20e4c0b516960a140994197941a0edc1da805d082614bc021417b8ac61632063c75f18a1008605386108003000408c80211835020e04188a310e6053c47440a1813a2922041c82f026e04f444a4029896a0282010c02114be12d40418ac10052000420280210c9a149c2838b5314be15741cb8d2d07960f441fe80a10e821e62050c3410cd219d2041cac100520004010864d0a4e141c5e28b5314be1574313832301420e6c13a8c151622020c1e0829519cd02860108a5f096a00840148bc50646189c09a8ac100021014326851b0a0e2d4c08c8a5f086e0e5c69684870796020c0b785fd179e02845d68297055a))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc6558980806f0c8c4fd400b806e01641aa84cb00160e5c054817f0eca012c02786ab04ea168c31d8c7318261e143ba87c109161f12027c00b072e2d7c5a1804b80160e5c5af8aa7006e136c027804b0b2628ca027c59104cd00de005839716be2a9c1d0803709ce013c5ed804b0b260e5c519404f8ab6013c03bc243049a1392025c4b7152a074a01bc08f00160e5c5af807717b6164401b8aa7074202a41788093078a0f1c069839b01c2115c5d2852517d60ecc02540e1896e1f1c14a40938cb60e5c5af8bdb0b222a9c1d0826301260e6c475851313a61a02069c55313c612c4124827881270dd428183c8811f002c1cb8b5f00ee00dc55383a1011e0f141e3807d03a609d40698456811f1d940bc407780160e5c5538b5f074201dc2c8857b01d609d4549830c80ef1d94005839716be02a406789e3006e0eec20b808f00ee0e6c530889711d6024c45e408f8eca002c1cb8b5f0152033c4f18037154e0e84373808f04960f141e3827501a72e942928294811f002c1cd8135075605cc609808e80ef092c19683c7175e2f9a01bc00b072e2a9c5af8421084e044c21280370ab6034c29c80bf0efe10842ad84270a720e84212807709ce32ec13a8211060e0c145b687650f6e05da069c53b08ad01de070804f84ea0c140758328806f002c0898989072e2a9c1d58b5f006e2f6c2c8876500ee034c22b83f1009e2c7c33b40778eca002c1cb8b5f006e2f6c2c88113084a262455383a107760eac0548135197609d41108211043e042c5b68076821704c43c487b30f5900de212800b072e2a9c5af83a101c209d4075832f00160e5c5af8aa707421094070827501d634842138171079200dc19482d7056a1b9a075c55d0cd615f414a40e18496261a069c427171e101c3e3819081a3054c40740c7920a08dc11d881681130224063814d02a21ff2063c80702ae2192044c831111a052c45b40738e6a1f24489406b818e184c3d081430fdd00862eb85d90b8e282c5dc80e0801700840058266807b00f4069404f805225e422c88bc807b06cc667402981762ac2010c0291332008400583970226115c01e86d68043002c014899902260e5c22b802116e61e1c085804b87760eac1f88417011100861d5800b00522664089839708ae00f421384210042013c58f810b0095013e5ac84070675012e1f8865b0ced00f65a8853b07ae01cc0fe40298042002c01486d7007a0e5c08c8457080a0084005818f009e30a44ec812f1696298442280b5002e0c042da80450096042c0eb86fb1269013e010800b031e01ac027409395ba20da035c66b086e020c0498270809f00f41cb811908ae1014010800b031e1e1c565804f15ae09b42a880ea807b00f40058021031e00a436b810b02f611141cb80d1025e01ac170839703aa02741e38a4913c2313c620899d0ead05ee01e810b0042002c53080d0821712d454d8acb03be278a068c18f07ca11141cb80d116e6104c28e86ff11d628144de40d1831e0eac1f88676807b008400586e700530e5c2ad8029007a046422b8b5104da14ec1eb81fd084601ce2b3809d17b100f61cb818f007a11145a881fd004e027425f806b8cb226f201ec397031e29cc1ef84e7007a276409783630546314450a40298ab60e5c0c7806b0232115c5a8826d080a26c42a98a61005101ae1cb818f00d60f942228b510a7607f42098027013a0d8425f89d9066626f2035c18f14c200f6041803c801701ac29384d30b26162403581b70b2a1aac2c98021031e29840cb817b141a1114221800b01a227540858611136201cc516410b80b20d54036810b0d4234bc59a400b8a4e0c245ac80d506422e94350800b0e4d06de2c981b717b6338a0dbc06b0b2a1aac2c98021031e065c53081b7072e115c0158119023e127a0bdc49b096a05ec3e041b786120c841cb845702260f641654197893612d443887a282f711c424086de80d70084035817b032e12d41f28593054e06dc1ba89a8836f2b2c54d406b836e11141f2817b0042063c2c982a70aba15440358cb7068106de0bd8021032f338c1cb84570226047c539818f0b260a9c2ca855d0aa22f6c28385650bda100c3f8417b804219ca081c08d0e91038e3fb880c819f076c4eb40c7824218e205bc0b70e95031607c80e2817b14a43a240938d0611bc33e406b87fe04ba02ec0310c36033a026c04d1241010e021805c80a70c542f2404d9032231a01ec67908ba19f2010c0211a120084029803d01322c9a01ec02100a600f402681d507ca02740fe881d0ef60f1c1e08443023e04d4164853d0826065c4de816b0f15013650683e50099014e010803d07ca2c240298b730706104a029c021007a0f94506804d00a61b5c010803d07ca283402681350756023c221806a811f0eec03bc52f0fd501ae56283dc80a70f945a8853b0ace0f5c20984c9099e0e241e4404d854e164c3c682a1059100f6686802180422c6c0298077004201ac026840708860f9405189b107621e1c1db808f007a0f1c1e282eb06a610d40b88336811f101c0b98427084a2d6416e80370792134c54f407780422c6c03b408992e6178c4b6407780d6014c0108443136201343c383e516e6104c28e83b7141a01dc5d3821716d901de1d58173084a30444d084b5117a23ac4b9896d10ae210423b40538dce29cc510805280d7) (ReplayFast.packedGroup 6 0x24bc247817d0195006e497848f025605f40b58499103e023400d40cb89321aea039c0730586244a039c07302fa0cfc530807302fa0cfc16d8913020e04ac0b7816d103e21ec499808d0852122c2eb85d90b8e16f4065884904be297c35d8ae501ca12641dd83bd082e18bc225837d1255097e2d98329046a1ddc53787de825704ac43d8143126504ae09a8933028e04f40a4881f1152249405d8a41008a05f412f812a888b03ec080887b15162122221c93309121aea219c0b5007e231453481328853122c08143a7874e21fa1e7c1a90b16193424c8529164604541e780d500260b3a17cc2f90e9a1ab2211c3f9087d107605f89ac882719ac11344118c0e03ca201c3970922115a1ffc0bf01e90ff61f2853b06a50fee2768d1c87c3162c31343df84d61a32025c2c30e19000e025843704fe0bcc2fc85f10586000c28c43d98a8631f21a3c2f5068d0f1e0b18c66868f06041a343c387c611f426241a98882000429d84910ace13a42b58441086e0f641e181a906060f644f8847b0d920f1c34841a9886e124429d856709d211041ec83c3035211ec4f841a98d221a9c0d488be87871a5413583c287b3054c36043c784d60c5c13743c38aaa30ec32b409383f6024a1e0c3b3075e075a1d4c0ff015a2fbc50943a7883a106c4a3414d9a221b42086c1dd189d01660a6810d00b10e9629e8ad2863b0bdc18e439b95f21dca1b6c38b06d90e560228c0086cb0f946384255810a09541b2432b814200f2116c32b116d006600c822c870700644dc41578032055a03bc01900ed010e00c8042870300643e1437f803220ea1bdc01911310d9600c879e83c700640f14363803218121aec01917d10d4e00c878c817b006405e434f80320d721a4c01906c90d0600c89e0867700645ff433780321802197c0190ee10bae00c8b6c848b006412240c18032030206cc01901b10b1600c8428852b006454f40bf803202fa13dc0190ecd099e00c86fe8487006458540498032012205cc019017107a600c864283af006427241b3803214e20c6c31f0a1626ac534827a83071514162855682b7279432c4155848605462a284ed094d053e62986e88283263443489fe82770c5c3584059829a01640ad814110bd04360a4815a81a303440868155029205743ff410d81a206cc44f815110210346086813b01a2227209dc13d028e200a086c1b311b5042627a86bc81c7038c3f9833d101501fe188813a80db0b0c3904063804e07a2017c1eb005d016609e814e80970bcc02540238926196a00dc1090ea9006600c87650036006429681d70dce2c7442386ab052a006402c835509a6126c036878708562f8c5d38b831445006e0c1801996c601641aa806300da006c011839700322da45c0877508b21f0200cc01900b2283454384571a0e044c3ad876907f62f743e0406380362e043c2805900c61cec1d68b770da9018e03186ab0dad008e5c0801b0f0a0cbc35d401b890e126c00d80230b1612d4360849100b21e143df87c100320e1c1fb810d19e201fc20b8751028e1872086c0590f7e0e1c00c87c10a5a075c2998527085a1eec3818419026a187200dc01b0922099a082c0ad0209006e24380590a4e14cc24d84b505d60634678801b082e10c408687b50f0a1efc0e68019070e0fdc0848336831b0bac2938533085a14b40eb8b8f0ec60632196ccd50b1d0bae24d84b5090e01641758785065a1efc3ad87c106821eec19d834908320eac1ac434180b20e1c00c8cf100fe105c3a88147173d0cee3e085330f7e14b40eb8527085a1eec20c872f08ce1cca19bc5a50f7d0cb61968058865f123c3df432d87ee289a175c75917290b7e54582ba808f0c340238285187a22820d6c433081d04ee0d681450276201a16ec1b504510b5e38c843b0e350b4e61481c6859f2d4429d8a568597002c00042b58a862cbc2ac42b3979e0dea157c95510ae0a6447b423d855e058c0948b4d05ce14ac56440c7818e249447d823d103d0ac61de8ad4855f2ca421882a70a6e28c2153c51b0a4210c2152ca971376095a151c5e113762712067cc1f019e069214fc6ab053d0a860fb8a2e848f2d34123429f83f213a45268a5309c90a5e161894a84970c14125422189ce088214ac1d1181d09c64538bac84db098c289424b952a2d341d34225844a0d441bf42498a0a0972121ca4f18d907a606781e9109908b65a987c30a5210420dcc4ed0952129c0dc83690b2d089e000849880070f84001829e84430e843be421792ba222420d895e83af149c0eb4215860a33d20cbc537042905360a6819711b5056e0a7889d02b6216210aca6705dd084665f845083af147c29a8533056100be017802b03ad07f621d872a83b701a411482af059d075e4ce8914829b065c0a641d5872a1ee20e4c747001e2fc20dbc919105208e447f41b3836604ec41641b3916a05144024197832e0504430814910bd053e0a7815510d906b6451881502a223720cbc13b026e222a0c8c43314f6005a0bfca0f15a9055e051815700c505ee21d869082af2994585414d913e053443741318a52102a069c13101a5054e2a586b88297028c57841318912122c46c410b8a8625bc2ab40e181c21aea075c27f0c8d03862c9808e81a7236c2478964812707dc00b408f811e0e04474408f8912122c472404f850e06b2025c543062e)) (q (ReplayFast.packedGroup 6 0x6a42ad817f03d2045406a8893003d05fe1f8807102e306a462a821082a3003407ac2c30d3d01c635b80f502a215bc038815186461b02038c15100e21b020a8c1510d2e07bc62d817109e61ad41cf859d0a2105c600386c082a30c1434440718a76065c0038bf90a120f8425c82cb00e2102a07ac6b701ea0c14344879d02e212e418f8197060a09ac0bf8b51003612dc06a8151140105fe0b8831f032e15c42c9826b09de14ec0d4840b06aa31720b8c3050f3a1a5c344897d0d3d03d627f8697063213fc62d897481e725dc44b841b12f103be0778a8101ea03cc2068013005a0d820aac1a91571016e02d8a3e82a306a422841398a860c5c179827f166e193c598413785ee2cfa098c315068d03de5348cf281cf13dc1b586330c6a05542cc86410ac20cf40e240df8176005a05cc4410d6d012626c84d1013a012203dc311147501b619d837e80c709a400d405d88c21afa02ac43b1259010e1a782b880831c9423286a4806308e400d402f964610341c4842c802b162c52f400d913626dc0a181371159001e098811f001a001a008c45f07bd001e2838587064604e408f801100aa19ac2b486bb000209d4344849904d6001a008c11f001b162c35d800d08be1aca006c11f00220054006807b0592000435b86970d3e1ae41348439058624344a68b110ca5005600a811f09ce2cb403d800105921aec34f86b908d610ec14b4015823e004627385070aba0e840eb83cd137e2994017400d80f6141c08f84e70aba0e840eb81930a9e0c8c0068373002200541038041005f0ee41aa862b0d2d005629d855d03f6024c05c80010359004608f8507079a064c031854f001a0dcc6108a5f0b160c8c03d84e70aba0e840eb86bb0022024c0178015087a05440fe401589ce0e840eb8093005e0b2435d844f002a2244134806d121900be0d8830704f5005627383a103ae024c22783cd125a0054015802f12960d0c0ca88e2802b24b4055836f094a139c1d081d7079a04d40e18031120e03dc073888f01be173c2f482690379004608f81930646297c2c5807b001a0c4428384e70aba0e840eb81ed075604d41dd8275040e010435d844f00221c1c389871104d22b62008c6bb089e09ac00882d715b21c62008c26b0d76113c2798bcb0c7e18f42f585ef04821fa410787db05ea10f40fe400d823e064c191854f0a0e139c2ae83a103ae0f3400a800d0022067c0fb819b034612bc259804309ce2ecc532830a80870e3c1e683a1184a14ec0d9851706123094273805d008610041dc407b8a0e047c273855d0742075c3de807a82a31c5c1a2871e80f701ec08f866b0b16141c13b855109ce15741d081d7184a0ff429d800b06c627ac154828e80f7141c1d0807b07920da434b86bd04d20544318851282731a5c35883450d3d01ee283811f09ce15741d081d70cd6162c13b855117b601ec0b883c5086a10bc29b8a2f02722a1c57484030336046415d86870d2e1a24106869e82fb0bdc358411f823e04c61928130823f047c35f8cdb0d2d04c65868541032604c435e406380c609e209cc4eb03ae07ec150411f823e1ac2098c4ed037218d4320850c823f141c35f811f068204ae23386b2823f1afc08f874d061e27a4095406d88d601b208fc323178a16540988139023d057e62986b68273125c5e241318a0e09dc000412b94aa1a5a08fc323178a165408f83d114d2063413a86bf0d2e2d14294851b0326093c2058355026212d409589230672232a095c9230256311435e413188ce0992095c237047e317208fc323178a0f2c2ca411b885e0a9c1f28ca10401043e46988b1027a254a082c2c9119d03fe46e8139116d01c61eb839107ba2d7c038819081b3160c2b340bf94ea2ad42a880be816710742138a808007150c001408b8a7e1582039c0b3011603c200fc51b026100763d78ba909021b8a00dc25f000f001c3b2892e800f110c0be801d01ee001c43d801b01fe233200dc073082e001c43d80bb003a007c3d381070202111400d891310921104045c42708420362039c00710f62a8c03988cc803b007412f4061811a05fc081401d803a124c497401d800e21ec00e884919621d840be401d803a10dc08d8934803b007456888a91962001c053887a803b10dc24c891301161f7c49a85c10bbe001c43d810f013e00741cc842b0f7207340f288fb11da0a644fa81cf125208241da8060803b001c43d84870b8a182400e8423082e2a8c0be408b890e171430485bd0bb2001c43d8105003a02440458423119a207c20b8165039224cc20c892a820b001c43d8487020a2334053817c820b04ac0c240ff82be1952053c0bb02be29d2003c25f090e029c2498933125e03fc20d811f12520fdc1c381050162212445483290d5e001c1ac83ab075a19243ef411f9266124c497841b0f4e0e141a6811f10920fe458088a9126a0b1c255833b075204d40ac8747103d047e499811f070a029c08a834d09261e9c05a8cc5126a046c163899703aa12ac19d80170c36069415b82e102650e164998493125e106c07f80a7090e24ac1c2810510920ca40be8c2708520fc440f86af087e0ef40038d050c3110a605a8161155d0ca609a8b60820b106c1fc810484bf2334039817c83d70d345f8417d91521164499411f88b222a2072c41b075101ce03980e5023e0b340f5893481cb) (q (ReplayFast.packedGroup 6 0xf844f98a5f00e61ae425a80f28017281c4df800b03220042005c00b140e26fc35d80a3064a063c0568551014902b629e84a10acd028e13a809b98b6006a008c68d01161b62005c1ab137e281c181853d0ace028c35d80110136002c04786ba81371aec056809b07ae280400d87a918b5029610c808e802326fc42380a5140e004400d40ad908e02945908a7d00362aec135817a814714f42b384c90b0d026e339818100a6237204cc0dd074d025609e81a28127001c339409184120be2039c55d017d01be2af829e80931384024403f822e076a010c09902ca33f200ec02112ba003c42a803f07f20074444800f10aa02b407c80cd0b76171c062403f8042007410b4021812220ac010803f00e6235c0378487003a22240078855015a03e404d818507e2175c2e38a13082e257c20f8bd312b625645f083cb14b10246010803f00e6235c0378487003a22240078855015a03e44af818517a6175c4ac85c71426105c20f81eb12b500860108073892600fa02fc1810d7500fe01f88d7038a1aea01fc023023a0e5c00e8889001e215409a89a28043235c00e88890286257a007c00f022a303c0078021003a124c10b86b88043003c010803f00be33140e18c2680bf00844ac803f12ba0e1c00e88891166257c02f83f70161017e0d2800e807f00fc2208d29001d00fe1cb800f022a3022010c00f0042124c0078021080a0e4c08a845680430074217895f001e11644598c2702360dd4674400f91ae257c24586bb0196007444488d700de003c20b84410c5e176c459400f91ae01bc065801d1112257c0a180fb00e600840078013016a2fc45ea88b310560eec030400f92be032c46b806f00e600842028959080e046400e8889028603540078bf117aa20ac1dd83cb07a200fc1598672807f302c3f2400f803a222446b895f028603ec007803f0fca1e041d686730bb216ac50588b30fb204cc4158c570e4d00fe00780a300be0f2c0ea82248043032c2028959017a235c037895f003a22244ad841f0bb622cc05a8b4b0042052c1d1803f0c360242010c01d1112235c0a180fb0fca1e041d68020812300fc0518c510296005c2758093048e033c53140738232007444488d70f62035c3178349002622cc039874f12b501ce1c681a719a500760de88d712be122c039895d003a1cb40e04073837a10dc065401d92be06f446b801d12ba123403986ba803b06f446b87b1016e007404a8091011a24740d887e4816f06e42108427037a235c3d88107020224e442a8407016e06ca00ec1bd11ae257c2458073033e044c00e41b9822601cc692419f837a235c4af867d027a2c7c4594073837a12640de88d700de121c2208073163e06f446b819f12bd01ce089801d022606f446b87b1020e040449c807310a901be04a8091011a073c48e87e510560f2c0dc401d826a00740de88d712be06142eb85b308b222cc0b6816b12ae20ac037823b12c2262448e401d92be07240e68425003a256c1de882b02d6070200ec1c90776257c212895b077a20ac04289f3003907260e481bd093206f40eb88d712be2eac0cfc19f1165075e1dd895f038205ac41583bd12b60e2c1be81d594be0a220e7c7b1012a0244046891d0fca20ac5e78b7907620edc12241cd837a12640e4c6bb037a235c0e2c48b12bd06f60de845912bd070e29e82008383257c22c88b2837b029c45941b9955a1ec4109822305d620044b041b190562f3c5d384eb0762084c175824516f1030e24b80c2835b2e3c5ac840905520b145a9402f87ca00ba0d3c55308a506962438d2883470234158419f827a19ca0cdc16b13c9065632e85608307060c2788a5d0d11060e0c181950d8101b62ae853d14d201b4633419589e2143431f863d0b3218540ca8560832f1884306853d167a14dc0d3419585e20bdc47c817d14d214041918697150619ca0c1c4f10a1a18fc2cc8b0f0d3d048609084670d7d04fe24c8cb90ef1048609f81210d6a060c0c8c45f0d75060e61c858b175a1ada090c13f0d6a06440908c4b175a060a0c8c6b5027e1aec140846909e21bac4708474827f04fc35a853b18721ada0c1cc390dd504fe1d583d7026f1ad42788137027e2384032413f873a13c4625856709d21a240f884c6826f1ad409086b118960c0c09b829d0d3d04de2b384e90d11048603287430cdd0426090807080cb01942fb808b0d1204fc35881090d2e04dc33386bf02a726fc34f410989de04fc35883170aea054c084819103061ad20c8c13f0d620c5c4f3413f81161a2403285990c4a064434b813f0d6a1214339831f14d233641cf847f0d3e145422d8b0f0242317c35f413f83221a5c045868900ca166409f810906220c6c53484b90d3e092c58786be827f064434b813f09de060e0e0818280cb019434b81918a861772032c191027e022c34481f90c7e185c27781950a921af40c184ef063e070435a839f08fe0efc032826d0491065627785750ae60c6c23f86b51356098c288419182762d720c1c5790ce504fe2f986b8811709ac2a185b704de0c6434b83310d7e1ac4135854304de0c4461b826b0a86143c320862116621a7a01dc7cf0f9a04fc3ea40098ac219741ed82d50cc618843328a1b0626022c0f984f9030627743d584a300760d2c004418d985606d20bfc17f0a76139c5b7417f87e201c462a879d0a76) (ReplayFast.packedGroup 6 0x162c2ae803f05de148c29b82850166103c020403f93de125c017803e8093125c024406f8a122712024c091005e012403a858b00de04d44058077016204d44ec880b0176064c07689e5135a00b41bc836501b502c631d89e480ef2f6c4f2406f812200bc0c9804900ea01bc2c580b1046a07fc28489c513d201dc609830f04121f8426e8824816300bc037858b0d3e1afc34b819305f61af413483fa8123012401780b08093024401780b501ba012404285070505037601780b500de162c2ae857102ea03745a982e90a4614ac29b83810226103c0af40dd812202d401781930aa209dc26c82ef0a6e037424e842c81bb15c462980b8816b162c04880450142047c60040918c7627bc0cd802f03fe14240c989e905e22a4c4f780450c7601d42c58cd50122037404e801f01321cc439984ed0e51026604c887f1102106443e401f8aba2c8c00f80b507821e4408f812c812318ec00040778732194c4fb84bc80eb01bc164404d809a01d40ae8149101101d640d8145119101be03a8673005e064c048807500ee0a14078804500de03e63cc82ba80df29a46188ac5149207fc2848259185201bc0e340f1812201d403b8285005e03c452182de81e329a440580f914d203c207cc1ff0a1230c412e40f38ce603c613a80f0812300bc03b807501a20242078cc5b0be9024653480f109b216242a889e50142024433940f194d209d44d382ab0ce6316c485890f0292230a068c02f14d207fc2848c4080eb00bc534819301a207fc284814101a22a4c31d850903fe162c08f82850aba124407982bb16a6250c03a80f1003e0f043c840f18b16047c07840f3892227a454982ad1646162c078c44d01c7162c2b88183029d034603b858b005e0a14534853d01a209dc05b83530992135c1f58c51110e093a068c02f01a205e403b8193024e29a4071819904ea03c4016802b097a03be34b8c5b0e01038e01780d102f201dc093828514d2162c0788b5302221d5c15e40d18b16047c1ca8077850a00bc2c58aa505de081403b811f180205da03bc02f050a0bbc552803f8ce60124068402f864615ec2be858b092e00bc33983230642028416d82e506460c842ae80f3007e290c32a877303a603d403b800f01c500fe16d83230642157404880f9059200fc29e80c101dd03e6405877301e903ce17182db05ca0c8c190855d151602d403b809101de00fc007880b1622074c4e780f5019e1ed2077cc2906f5024613a81ba80ef090c0a5402f8ae2057c2c5802f079604ac35f402f87e20c8c24b83210af615f42c5855d005e02e4000402f810a01ac545802f081a0ecc1ad83c1075e0b640fc8203040a299c03b8c5b0d12005c19780910465038e62d86931211036e34b8823089900be01780ee807f0c841648ac5182a0c046338af1007d01ae03580da81c3055424c81150026285a06ec38b0b85036e0b9867281af00b4566839a819f079c3ca40cb861a0072063c13b0d81031667086c0817f095c05ec0c70d2d01fe03f80fe816f0f941a9409f82fe063a037c027021901a63b2806903f20bb42918cf503f2027c0378167047a05a418f806918ce0c8c176828d0b3e02dc275837b0d3e1a5c11589bb017a0a241e581e0817b06dc17d86be816f07e40348c6705da148c2af852b03d227ac127409f83f201a4176852b001e027c0c5811d0b92157c2918c6703d2167c62f89eb036a30b4275824e80d3003c04f806f02c62c64422877303f201a44c8406f801e027c0fc855f156e0d744c882a505461a5c0638a6d0a6e148c0078ab7016e01bc67b840e80df003c55b809f03f22644534864914da148c0378c19065a1ada037c84715fd01a62e4818c804710341f38b7c801f08a40fc800f0a560bb4173802300de163c03481e5097e2a6c05e816318a901a6011806f00d202fa007c069004608a40378a4d018a033c15f8a03096a163c065800e819f08a40628069004607e4117806f149a163c00780cf140612d406540cf850a157c06b858f0086033c36b40d798ae1782067c73f093103161148a4d00d21dcc15f8a03096a008c03780bf8b1e032c00e40bd89320382034c06914fa07e4117802300d201bc2c780be804707e41178a53149a02f4191803f0a5615442bd854f05da03144f480228197006c19e895480471dbc0c78c5500462764508813e818b07e401f8a4d017a15ec117833f00d202fe57482cd0932074201fca4d017a07e411480bf05da0c8c01f87f9148619543b9802b18560b7201fca4d0b0201bc2ca8497149a02f40fc8229017e0bb419189e9007e02840718672807f293403780bd03f20c8c114822f017e0bb44ec806915d22b3401f8361097502fe19182e3051a0a1457f819d005603b42e481510ce502f66318a6c816f10cc66240b181a205dc339407b80f62a72056c2c91295029623086ba80ef01dc13a40138a76002c2ad838300260e4400f407380162eb40bf88a680a705c40c740138016035406d801307d20b3a005ca070d6626fc29e80a3001606ac09b805313e60004039405380a626fc3608065011619bc1ab868e80a706ac503853d0ace132426784d1001626fc051813703520294181807300a5029629e807d197612641c5838906a20624100801f199a06fc5db8bf704b5014e339812f00a608b4339814d0246022c3454073937e14f4051800b0826)))) (q (q (ReplayFast.packedGroup 6 0x154402c822680bb056c03f405980ba0164630405d80b2000c00f852b00ca01742a780bd188e072a02cc003003e026c001801f0f2e153c2958275107e2c440e9865314d21a7c02c8b8b055d01ae03f8ab50111000e00186ba80cb007c5e2405d80ba28e417740638016126202fc3c714d101760ff80868007000c02e4059800629e202ac0031a25014e0018c88809f000c2ca404d80061642025c0030d7d011600186ce8083000c370402f80061be2012c02f0926007c52f866b0aa231540208c83004a0fb453a404198aa2dac641402f8926007c52f866b0aa2059c65940238f061262009c0030e49002e0018040800f00bc001c003009a1a22001c0230d6e014c02286c100161ae400186bb07fa09f447c8013009e19cc00381210d65011602580528047000c5614015815e1744066400b8016000c23586ba8017002c0118c6b0029008e00580030d7610ec20b80010046001c4a040238006063c02288e28017005418880c5018e002c61b869e802b008c20b8055002a000c35d804d000201640bd826b00be123c463818f163a001c061405f809a000c25b89b501a501660268059123e09ac34440598006013425b89b511b2011400388b8802b005402ac02300061aec235896880470134344808b00b21b0400186bb08d6008c02f80030d76013413a8c5b082e015202fc3250ce6048c358402380061aec235802280ab000402a405980b2000c35d846b00c6017c19280030d7611ac0318417009a0c9c003843b04ea316c573892c80c7000c011c04d06460c840c7804504ea008a02cc0030d76117422f846b0db21bac61280630da20b6c038809f00b1018e00186bb08be1b6422e86eb184a0bc4026869507c611ac53881f10bf6105431484c11395017e001818f025e0166022889e80a7002c34f404d8016054a023c32314d90056001859280271ce430181308017011c00a800b000e1ad2005c0470006005435d800b05860a44164804d0d72260c23986510c4a004a026c0030d7631cc23686970776000c1348b13121d004e1cf845d02122d1a005c2c3009a011c148801300161ae4000843b00a61b1423980ac80a7005400380468017013414880150026011c00580070d89002e63986970776002c0278334809b000c02686ba809f0f941fe85510006156c61282cb06ca10c466581ad1069013600a8047068a1a5c63986b9130619442a383e301d5011e00186bb0d8211bc00182910d821aec2a18b310c9e25ec02682d101ea011c085404d818e11bc2bb40478d62000c00a86c109fa1a5c27d86bb0d6a117c11086b2802b000c35d867303020b0c00a402398b6232200ac2910ce6000c0c784710209004e00186ba8023253c1fc885080170484145400380260044001800b008e008c330851b0b0a0f545b583d3002a1934641836d01ea0b2404c86b8808f124c00940238026124c00980030016008c50b80f505920d9c42586b68047004c001800b002206a41388047009e2c8c66b40138022000c2ad8013004618dc04084c902ad008e02f80030016004c5a880e10022005425a80f50d6e0b2442783b50dc9004e00180110046004c27386610ada2d4428d85810b0a135c16d8737110d004e00180590006002c00881a9175a14ec13883cf05b632e406c80131645008e029804d00c606a429d802280c7013402fc00300b3126400880030826000c008805913e61a5c66e806280b332e460d404d8006198428d83cb16a2139c1d580530022002c34f84870ab6013400a8c990932161425a80b900be095402c405f826a03d4164884f115e234406487e080b30ccc339404d87aa146c2c0849909ae14240898887173a01aa008c6c1002214ec35b804d0d3e0a4c032401180b2000c2b384e90cc21adc231801080b3000c33081a900a6008e011840e80a7000c02680e0809f000c6628072808f000c5d688a7008e027a026c0030015011e66280528007312c001808b009a013c18b8b5d0cda150c02c8197008d016618b8b5d0a86011c3b6827d07e61c3a027c04d000626fc2748317186a2a7409c81f50e29013600180490d6233d429184e903f201ea001c003009726fc024c08b0d11000e2b18049062e012c0a983f500061ada025cc9f0093158c04586b1042a1a22023c97500961daa022c05f0ce501062c7801f0b2900fe2848a91046100be3c780ca805b029c58f8498803f162c35f858b003e00b417b85610cba0f6c39484c309e227f404986fc805b047c35f86b503b21a5c1928c7303261ae407386bc803f007c358402b850e24fc0d782b703ba0e92013c2f7062a0f0c0ca401f805e0124013803f01ea29a424b858b0252047c35a82850056292c2488395013a07fc2848a93003e038a015c0f503260b040b5804117a22d4c016802b096e12f40d0887901dd010607a853d058215742a880e9052a0d4c57c8a2f009e262c127403f8b1600bc0138497009203d408f817714d22a2404e8046804f00bc24b803f004e01643394027809203d4017803f092e009c020804501420a1402482c101a203e2020c507032601040ff806e804f00bc0c9804d147227e451a81ff0a12096401382d2809b00bc0c9804d03fe1424037c26100de30a468c404d892e00fc017804194d203ca01fc497005e00fc32a807713ca00ac0128a350c7609e43398c5b009900fe5458049005e) (ReplayFast.packedGroup 5 0x824243800b11a62144413801d0536023408188f10bb2178450588fd0472006c10d80350fc5003e007800b0049003e339801300aa0b2407a818f101600a4007804f008900963398013059203d40118017005a209c0ac88848047002c00982c901ea254a00fcc7f005d005e16d855f04ce010a009c00b0602004c02f80171a46313408a8772802f0c04034801386020a1400980cf03f2269c633802b074a087400b81d3004e008c35d401780f2157c18f824d0ce6276419d80df0079004e18081f9134e319c2af801b001e316c18f867304ce00a401e4009801603d407b400384d600242b08c3b0cc9000600589c70d2e002c00c80170002009411a867300061614009818f0822020a009c9e50f960162000c025046a000c2af82d100b6007c042803700020a4429e832f050a0ffc051812104120c04633802b003a030467583ef025a1cf401980130bfe16bc02b803b0fae1f3463080308027002417f4001806e000c00f823500b6021416480010026209c03380408003000418880f50b361a7a01bc05b0ce5009611a80030cd600dc01f8001004a0184339805301061f2c01e4053884200b419782c901ea043a01fc2350d7600dc33580030abe0b4405181f9007e23e414a830118ce035c029403f8ce6063c07a82c90c1d006600c803e80c3009424c401f803e193202ec14700c1016e0018cd680b3063c01e405396260f5c3c3822e80a30eec1de83771291011e24c848d0d7501164698953021e051c0224035972201444588035008b01e4413404380f2003a01fc0030646014a013c783011d00960128000802f000c326400985fa1a2400484eb0255002609582f105fa1a2417d80070d3e029400b82f711f21b04633853d0abe000c0238043065e030403689d907de1cf400480a9007d005e00382fb0d3e0bf43448a69062230ba004c4eb14c6016c00b400780960114004800b0d82001c02289f30c4e1ae4013867280130bdc18b83d8800f118435d8059003e1a5c0038209008a0bdc52f80090d7901663608697063a0112003c00b000d011602c86c5008a05f4278872880b3016435d804508ce0f2c361405988c20112021c0010aba14f405b855100de078c574804280330c8c000c01f132a007c4fd800100ca157402e85850932146c02c81870d721ac44bf896912ce106420d843912c6223435b8a5900310176339801f13f6019409a8085138201740358c4718c2072c05f406b803e27ec0328135010a04bc035403f807e2932037c01f004a1262001c003003e016403784990646154454083210ce60cac041406f80b20c841918003003e318404d40598006007c4e38003003e)) (q (ReplayFast.packedGroup 4 0x24062807d0a620a2456389ed086a125405c860b0b4100260098009000b004c16480f5000a2d640078673002a345c00b800c802b003c3398013000a2d6416480f5101633140058250801f004c0028b59059203d401182d1026a003c00a8163022a0354055800b1162209c4428039024a174c2e58765129e106c3824015801e008c00c8013000a2d6416480f502e600745a58062801f004c0118019000a0b2407a820902de05a400e800b090e2d64458888511a62bcc3f18253012d00161888013059203d4011869f0036006418f8697000a05a4005801f09e6234c15a8437008d001600d8023001e004c16480f505a20824002801502e60094013800b1161009e243802300260b2407a800b0932234c028884100b9009600982c901ea002c4134015826a059c01280150fda209c3fa849501ca2082012c85d107a22c424a80e51155005624b803910a2221405781250ba6172c509841708362b044a74005803204d416886bb009a22c44288827015e00e409285d50b7216bc00287e3004a059c58e884717461d740088014804b209c458817311a6123404a894f1332252200dc6730046000424186c0801f003c0b78016801f004c02a82c901ea008c007801902c605b407e801b003b1aec026848b11a5006e18f86970046004c34f82c901ea) (q (ReplayFast.packedGroup 3 0x6c00c8005002603d4164801d0012008c00d80190026001409a82c901ea157c10482350972002c41384dd0fc60034008800f0a610046651833704e62bc2007c1350512105c007818701aa2144053888506be124c008400d802603d4002800900160b2400d8135046a082441384dd0fc607e455b8bf9043e1b1c12b81df12a90026011801b0032001400982c9001a008400480c500fa0052006c01b0032004c00282c901ea003400b801d818a002c49e40178046006c00c800500260b2464a80158a620a24005800f8932111c224820b06e10036011801b0032004c00282c901ea07e42af816105de148c295853703d2) (ReplayFast.packedGroup 0 0x96001c00080050092000c34a4005800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18515 : (runProg 6 (evenMask 217) (s18515,get4 s18515 0) p18515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h27 h32 h46 h52 h64 h78 h91 h96 h104 h109 h111 h114 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3989 u14 14) u27 27) u78 78) u91 91)
  have u66 := (R (R (R (R Z3990 u14 14) u27 27) u78 78) u91 91)
  have u3 := (R (R (R (R Z3991 u14 14) u27 27) u78 78) u91 91)
  have u67 := (R (R (R (R Z3992 u14 14) u27 27) u78 78) u91 91)
  have u45 := (R (R (R (R (R Z4805 u14 14) u27 27) u78 78) u91 91) u109 109)
  have u50 := (R (R (R (R (R Z4807 u14 14) u27 27) u78 78) u91 91) u114 114)
  have u56 := (R (R (R (R (R Z4809 u14 14) u27 27) u78 78) u91 91) u120 120)
  have u60 := (R (R (R (R (R Z4810 u14 14) u27 27) u78 78) u91 91) u124 124)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have u54 := (R u56 (R u53 (R u50 Z2754 50) 53) 56)
  have u58 := (R u60 (R u57 (R u50 Z2948 50) 57) 60)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s18515 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6920,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u117 Z1065 117),Z2171,Z3613⟩,⟨⟨(R Z329 u67 67),(R Z7245 u111 111),(R Z329 u67 67),(R Z329 u67 67)⟩,(R u57 Z1253 57),(R u45 Z2416 45),(R (R Z4749 u14 14) u78 78)⟩,⟨⟨(R u4 Z557 4),(R Z7596 u64 64),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1531,(R u117 Z2843 117),Z4992⟩,⟨(R u32 Z768 32),Z1818,(R Z3258 u111 111),Z6330⟩⟩,⟨⟨⟨(R u4 Z157 4),Z6987,(R u4 Z157 4),(R u4 Z157 4)⟩,Z1117,Z2219,Z3732⟩,⟨⟨(R u68 Z372 68),(R Z7305 u52 52),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1315,(R (R (R (R u50 (R Z2581 u49 49) 50) u52 52) u54 54) u58 58),(R (R Z4785 u14 14) u78 78)⟩,⟨⟨Z599,(R Z7657 u111 111),Z599,Z599⟩,Z1594,(R u121 Z2933 121),(R (R Z5318 u27 27) u91 91)⟩,⟨(R u65 Z851 65),(R u117 Z1900 117),Z3352,(R Z6482 u111 111)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z7080 u52 52),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1153,Z2269,Z3828⟩,⟨⟨(R u65 Z430 65),(R Z7422 u64 64),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1394,(R u53 Z2728 53),(R (R (R (R Z4812 u14 14) u27 27) u78 78) u91 91)⟩,⟨⟨Z711,(R Z7710 u52 52),Z711,Z711⟩,(R u32 Z1620 32),Z2999,Z6038⟩,⟨Z956,(R u104 Z2007 104),Z3417,(R (R Z6702 u52 52) u111 111)⟩⟩,⟨⟨⟨(R Z277 u66 66),(R Z7185 u111 111),(R Z277 u66 66),(R Z277 u66 66)⟩,Z1181,(R u46 (R u45 Z2351 45) 46),Z3875⟩,⟨⟨(R Z515 u3 3),(R Z7473 u64 64),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1481,(R u117 Z2750 117),(R (R Z4857 u14 14) u78 78)⟩,⟨⟨Z733,(R (R Z7768 u52 52) u64 64),Z733,Z733⟩,(R (R Z1761 u66 66) u114 114),(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64),Z6186⟩,⟨(R u68 Z1008 68),Z2083,Z3495,(R Z6837 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z6934,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1076,Z2182,Z3633⟩,⟨⟨Z334,(R Z7256 u64 64),Z334,Z334⟩,(R u121 Z1271 121),(R u46 Z2455 46),(R (R (R (R Z4753 u14 14) u27 27) u78 78) u91 91)⟩,⟨⟨(R u4 Z564 4),Z7633,(R u4 Z564 4),(R u4 Z564 4)⟩,(R (R Z1547 u78 78) u96 96),(R u117 Z2847 117),Z5066⟩,⟨Z793,(R u68 Z1848 68),(R Z3263 u111 111),(R Z6348 u64 64)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z6998 u111 111),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1123,Z2230,Z3756⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z7342 u64 64),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,Z1320,(R (R Z2635 u49 49) u52 52),(R (R Z4792 u14 14) u78 78)⟩,⟨⟨Z639,(R Z7666 u64 64),Z639,Z639⟩,(R (R Z1601 u91 91) u96 96),(R u121 Z2937 121),Z5540⟩,⟨(R u50 Z882 50),(R u117 Z1913 117),Z3372,Z6514⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z7117 u64 64),(R u65 Z214 65),(R u65 Z214 65)⟩,Z1161,Z2275,Z3837⟩,⟨⟨Z456,(R Z7431 u111 111),Z456,Z456⟩,(R (R (R Z1442 u91 91) u96 96) u124 124),(R u117 Z2737 117),(R (R Z4817 u14 14) u78 78)⟩,⟨⟨Z715,(R Z7717 u64 64),Z715,Z715⟩,(R u1 Z1663 1),(R u57 Z3010 57),Z6054⟩,⟨(R (R Z968 u67 67) u91 91),(R Z2029 u111 111),Z3424,Z6716⟩⟩,⟨⟨⟨(R Z302 u3 3),Z7191,(R Z302 u3 3),(R Z302 u3 3)⟩,(R u56 (R u32 Z1191 32) 56),(R u46 Z2359 46),Z3880⟩,⟨⟨Z526,(R (R Z7487 u64 64) u111 111),Z526,Z526⟩,Z1496,(R u117 Z2788 117),(R (R Z4866 u14 14) u78 78)⟩,⟨⟨Z739,(R (R Z7795 u64 64) u111 111),Z739,Z739⟩,Z1765,Z3206,(R Z6226 u52 52)⟩,⟨(R u68 Z1015 68),(R u121 Z2119 121),Z3505,(R (R Z6882 u64 64) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6943 u111 111),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1104,Z2186,Z3644⟩,⟨⟨(R u4 Z345 4),(R Z7286 u64 64),(R u4 Z345 4),(R u4 Z345 4)⟩,Z1288,(R u104 Z2497 104),(R (R Z4759 u14 14) u78 78)⟩,⟨⟨(R u68 Z580 68),(R Z7641 u52 52),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1553,(R (R u56 (R (R Z2883 u40 40) u54 54) 56) u64 64),(R (R Z5093 u27 27) u91 91)⟩,⟨(R (R Z808 u78 78) u96 96),(R u104 (R u68 Z1857 68) 104),(R (R Z3314 u96 96) u120 120),Z6410⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R Z7008 u64 64),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,Z1127,(R Z2238 u111 111),Z3784⟩,⟨⟨(R u1 Z398 1),(R Z7352 u64 64),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1330,Z2663,(R (R (R (R Z4799 u14 14) u27 27) u78 78) u91 91)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z7685 u52 52) u111 111),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,(R u32 Z1607 32),(R u121 Z2941 121),Z5756⟩,⟨Z901,(R u104 Z1954 104),Z3378,(R Z6568 u64 64)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R Z7127 u64 64),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,Z1166,(R Z2291 u124 124),Z3859⟩,⟨⟨Z476,(R Z7442 u52 52),Z476,Z476⟩,Z1447,(R u117 Z2741 117),(R (R Z4825 u14 14) u78 78)⟩,⟨⟨Z719,(R (R Z7730 u52 52) u111 111),Z719,Z719⟩,(R u65 Z1700 65),(R u121 Z3037 121),(R Z6094 u52 52)⟩,⟨(R u4 Z976 4),(R u104 Z2065 104),Z3441,Z6781⟩⟩,⟨⟨⟨Z310,(R Z7200 u52 52),Z310,Z310⟩,Z1209,(R u45 Z2405 45),(R (R Z4733 u14 14) u78 78)⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R Z7521 u64 64),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,Z1500,(R u56 (R u53 Z2809 53) 56),(R (R Z4874 u14 14) u78 78)⟩,⟨⟨Z748,(R (R Z7831 u64 64) u111 111),Z748,Z748⟩,Z1802,Z3211,Z6266⟩,⟨(R u53 Z1032 53),Z2136,Z3566,Z6902⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z6973,(R u4 Z152 4),(R u4 Z152 4)⟩,Z1113,Z2194,Z3725⟩,⟨⟨(R u68 Z365 68),Z7295,(R u68 Z365 68),(R u68 Z365 68)⟩,Z1302,(R (R Z2503 u110 110) u111 111),(R (R Z4774 u14 14) u78 78)⟩,⟨⟨(R u68 Z587 68),(R Z7649 u111 111),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u32 Z1562 32),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u61 61),(R (R Z5213 u27 27) u91 91)⟩,⟨(R u65 Z840 65),(R u104 (R u68 Z1863 68) 104),Z3331,Z6454⟩⟩,⟨⟨⟨(R u1 Z186 1),Z7038,(R u1 Z186 1),(R u1 Z186 1)⟩,Z1135,(R u60 Z2245 60),Z3806⟩,⟨⟨(R u65 Z422 65),(R (R Z7395 u52 52) u111 111),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1337,(R (R Z2715 u114 114) u120 120),(R (R (R (R Z4804 u14 14) u27 27) u78 78) u91 91)⟩,⟨⟨Z707,(R Z7696 u64 64),Z707,Z707⟩,(R u32 Z1612 32),(R u121 Z2945 121),Z5982⟩,⟨Z917,(R Z1975 u110 110),Z3386,(R Z6642 u111 111)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z7173,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,Z1177,(R u46 (R u45 Z2299 45) 46),Z3866⟩,⟨⟨(R Z490 u66 66),Z7456,(R Z490 u66 66),(R Z490 u66 66)⟩,Z1475,(R u117 Z2745 117),(R (R Z4848 u14 14) u78 78)⟩,⟨⟨Z723,(R Z7747 u64 64),Z723,Z723⟩,(R Z1734 u2 2),(R (R u60 (R Z3075 u58 58) 60) u64 64),Z6150⟩,⟨(R u68 Z999 68),(R (R u104 Z2079 104) u120 120),Z3470,Z6819⟩⟩,⟨⟨⟨Z321,(R Z7235 u111 111),Z321,Z321⟩,(R (R Z1233 u96 96) u120 120),(R u45 Z2412 45),(R (R Z4741 u14 14) u78 78)⟩,⟨⟨(R u4 Z548 4),(R Z7576 u52 52),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u32 Z1511 32),(R u53 Z2819 53),(R (R Z4903 u14 14) u78 78)⟩,⟨⟨(R Z756 u111 111),(R (R (R Z7852 u52 52) u64 64) u111 111),(R Z756 u111 111),(R Z756 u111 111)⟩,(R Z1814 u67 67),(R (R Z3235 u61 61) u64 64),Z6298⟩,⟨(R u117 Z1058 117),(R u46 Z2149 46),Z3593,(R Z6914 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6923,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u117 Z1067 117),Z2176,Z3614⟩,⟨⟨(R Z330 u67 67),(R Z7246 u52 52),(R Z330 u67 67),(R Z330 u67 67)⟩,(R u57 Z1254 57),(R u45 Z2417 45),(R (R Z4750 u14 14) u78 78)⟩,⟨⟨(R u4 Z560 4),(R Z7603 u52 52),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1533,(R u117 Z2844 117),Z5012⟩,⟨(R u32 Z778 32),(R u4 Z1822 4),Z3259,(R Z6338 u111 111)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R Z6989 u111 111),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,Z1118,Z2223,Z3733⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z7306 u64 64),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,Z1316,(R (R (R (R u50 (R Z2582 u49 49) 50) u52 52) u54 54) u58 58),(R (R Z4787 u14 14) u78 78)⟩,⟨⟨(R u45 Z615 45),(R Z7658 u52 52),(R u45 Z615 45),(R u45 Z615 45)⟩,Z1595,(R u121 Z2934 121),(R (R Z5320 u27 27) u91 91)⟩,⟨(R u65 Z854 65),(R u117 Z1903 117),Z3353,(R Z6486 u52 52)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z7081 u64 64),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1157,Z2270,Z3829⟩,⟨⟨(R u65 Z431 65),Z7423,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u60 (R u32 Z1407 32) 60),(R u53 Z2729 53),(R (R Z4814 u14 14) u78 78)⟩,⟨⟨Z712,(R Z7711 u64 64),Z712,Z712⟩,(R u32 Z1623 32),(R u60 (R u57 Z3000 57) 60),Z6042⟩,⟨(R (R Z964 u67 67) u91 91),(R u104 Z2009 104),Z3418,(R (R Z6706 u64 64) u111 111)⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R Z7186 u52 52),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,Z1182,(R u46 (R u45 Z2353 45) 46),Z3876⟩,⟨⟨(R (R Z517 u3 3) u27 27),(R Z7480 u111 111),(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,Z1485,(R u117 Z2751 117),(R (R Z4858 u14 14) u78 78)⟩,⟨⟨Z734,(R Z7781 u64 64),Z734,Z734⟩,(R (R Z1762 u66 66) u114 114),Z3197,Z6206⟩,⟨(R u68 Z1010 68),(R u57 (R u45 Z2095 45) 57),Z3498,(R Z6838 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6935,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1088,(R Z2183 u110 110),Z3637⟩,⟨⟨(R u4 Z335 4),(R Z7262 u111 111),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u121 Z1279 121),(R u46 Z2458 46),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨(R u4 Z566 4),Z7634,(R u4 Z566 4),(R u4 Z566 4)⟩,(R (R Z1549 u78 78) u96 96),(R u117 Z2848 117),Z5071⟩,⟨(R (R Z805 u78 78) u96 96),(R u104 (R u68 Z1851 68) 104),Z3293,Z6362⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z7000 u64 64),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1124,Z2235,Z3776⟩,⟨⟨Z387,Z7348,Z387,Z387⟩,Z1325,Z2645,(R (R Z4794 u14 14) u78 78)⟩,⟨⟨(R Z646 u78 78),(R Z7672 u64 64),(R Z646 u78 78),(R Z646 u78 78)⟩,(R (R Z1602 u91 91) u96 96),(R u121 Z2938 121),Z5542⟩,⟨(R Z885 u2 2),Z1924,Z3373,(R Z6526 u52 52)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z7120,(R u65 Z218 65),(R u65 Z218 65)⟩,Z1163,Z2279,Z3841⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R Z7432 u52 52),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,(R (R (R Z1443 u91 91) u96 96) u124 124),(R u117 Z2738 117),(R (R Z4819 u14 14) u78 78)⟩,⟨⟨Z716,(R Z7724 u111 111),Z716,Z716⟩,(R u1 Z1666 1),(R u57 Z3011 57),Z6058⟩,⟨(R (R Z969 u67 67) u91 91),(R u104 Z2058 104),Z3425,Z6719⟩⟩,⟨⟨⟨(R Z303 u3 3),Z7192,(R Z303 u3 3),(R Z303 u3 3)⟩,(R u56 (R u32 Z1197 32) 56),(R u45 Z2402 45),Z3881⟩,⟨⟨Z532,(R (R Z7488 u52 52) u64 64),Z532,Z532⟩,Z1497,(R u117 Z2789 117),(R (R Z4867 u14 14) u78 78)⟩,⟨⟨Z742,(R (R Z7816 u64 64) u111 111),Z742,Z742⟩,Z1782,(R Z3207 u110 110),Z6234⟩,⟨(R u68 Z1016 68),(R u121 Z2123 121),Z3528,(R (R Z6883 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6944 u52 52),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,(R Z2187 u110 110),Z3647⟩,⟨⟨(R u4 Z346 4),(R (R Z7290 u52 52) u111 111),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1290,(R u104 Z2498 104),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨(R u68 Z581 68),(R Z7642 u64 64),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u32 Z1555 32),(R (R u56 (R (R (R Z2885 u40 40) u52 52) u54 54) 56) u64 64),Z5148⟩,⟨(R Z809 u96 96),(R u68 Z1859 68),(R (R (R Z3315 u96 96) u120 120) u124 124),Z6414⟩⟩,⟨⟨⟨Z175,(R (R Z7034 u52 52) u111 111),Z175,Z175⟩,Z1128,(R Z2240 u111 111),Z3786⟩,⟨⟨(R u65 Z415 65),(R Z7361 u64 64),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1331,Z2665,(R (R (R (R Z4801 u14 14) u27 27) u78 78) u91 91)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z7686 u64 64) u111 111),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R u32 Z1608 32),(R u121 Z2942 121),Z5759⟩,⟨(R (R Z913 u66 66) u114 114),(R u104 Z1962 104),Z3382,(R Z6600 u64 64)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R Z7135 u52 52),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,Z1169,(R Z2292 u124 124),Z3860⟩,⟨⟨Z482,(R Z7443 u64 64),Z482,Z482⟩,(R Z1469 u61 61),(R u117 Z2742 117),(R (R Z4839 u14 14) u78 78)⟩,⟨⟨Z720,(R (R Z7731 u64 64) u111 111),Z720,Z720⟩,Z1706,(R u121 Z3039 121),Z6110⟩,⟨(R u4 Z978 4),(R u104 Z2067 104),Z3445,(R Z6791 u52 52)⟩⟩,⟨⟨⟨Z311,(R Z7201 u64 64),Z311,Z311⟩,Z1211,Z2406,(R (R (R (R Z4736 u14 14) u27 27) u78 78) u91 91)⟩,⟨⟨(R (R Z544 u67 67) u91 91),(R Z7530 u64 64),(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,(R u32 Z1501 32),(R u56 (R u53 Z2810 53) 56),(R (R Z4875 u14 14) u78 78)⟩,⟨⟨(R Z753 u111 111),(R (R Z7832 u52 52) u64 64),(R Z753 u111 111),(R Z753 u111 111)⟩,Z1803,(R (R Z3232 u61 61) u64 64),(R Z6282 u111 111)⟩,⟨(R u53 Z1038 53),Z2138,Z3568,Z6905⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R Z6979 u111 111),(R u4 Z153 4),(R u4 Z153 4)⟩,Z1114,Z2196,Z3726⟩,⟨⟨(R u68 Z366 68),Z7296,(R u68 Z366 68),(R u68 Z366 68)⟩,Z1305,(R u121 (R u117 Z2544 117) 121),(R (R Z4777 u14 14) u78 78)⟩,⟨⟨(R u68 Z589 68),(R Z7650 u52 52),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u32 Z1563 32),(R u121 Z2930 121),(R (R Z5215 u27 27) u91 91)⟩,⟨(R u65 Z843 65),(R u68 Z1864 68),Z3339,Z6458⟩⟩,⟨⟨⟨(R u1 Z193 1),Z7042,(R u1 Z193 1),(R u1 Z193 1)⟩,Z1137,(R u60 Z2248 60),Z3823⟩,⟨⟨(R u65 Z424 65),(R (R Z7396 u64 64) u111 111),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1338,(R (R Z2716 u114 114) u124 124),(R (R (R (R Z4806 u14 14) u27 27) u78 78) u91 91)⟩,⟨⟨Z708,(R Z7703 u52 52),Z708,Z708⟩,(R u32 Z1614 32),(R u121 Z2978 121),(R Z6022 u52 52)⟩,⟨(R (R Z938 u3 3) u27 27),Z1977,Z3412,(R Z6646 u52 52)⟩⟩,⟨⟨⟨Z264,Z7176,Z264,Z264⟩,Z1178,(R (R u45 Z2321 45) u61 61),Z3868⟩,⟨⟨(R (R Z492 u66 66) u78 78),(R Z7458 u111 111),(R (R Z492 u66 66) u78 78),(R (R Z492 u66 66) u78 78)⟩,Z1476,(R u117 Z2747 117),(R (R Z4849 u14 14) u78 78)⟩,⟨⟨Z724,(R Z7753 u64 64),Z724,Z724⟩,Z1743,(R u121 (R u117 Z3136 117) 121),(R Z6162 u52 52)⟩,⟨(R u68 Z1002 68),(R (R u104 Z2080 104) u120 120),Z3471,Z6824⟩⟩,⟨⟨⟨Z322,(R Z7237 u64 64),Z322,Z322⟩,(R (R Z1234 u96 96) u120 120),(R u45 Z2413 45),(R (R Z4742 u14 14) u78 78)⟩,⟨⟨(R u4 Z551 4),(R Z7577 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u32 Z1513 32),(R u53 Z2820 53),Z4904⟩,⟨(R Z757 u111 111),(R Z1815 u67 67),Z3244,Z6302⟩,⟨(R u117 Z1059 117),(R u46 Z2154 46),Z3594,(R Z6915 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6929 u111 111),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u117 Z1069 117),Z2177,Z3619⟩,⟨⟨(R Z332 u67 67),(R Z7247 u64 64),(R Z332 u67 67),(R Z332 u67 67)⟩,(R u121 Z1268 121),Z2421,(R (R Z4751 u14 14) u78 78)⟩,⟨⟨(R u4 Z561 4),(R Z7604 u64 64),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1535,(R u117 Z2845 117),Z5014⟩,⟨(R Z780 u14 14),(R u4 Z1827 4),(R Z3260 u111 111),(R Z6342 u52 52)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z6990 u52 52),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1120,Z2224,Z3735⟩,⟨⟨(R u68 Z377 68),Z7333,(R u68 Z377 68),(R u68 Z377 68)⟩,Z1317,Z2613,(R (R Z4789 u14 14) u78 78)⟩,⟨⟨(R Z620 u14 14),(R Z7659 u64 64),(R Z620 u14 14),(R Z620 u14 14)⟩,Z1599,(R u121 Z2935 121),(R (R Z5325 u27 27) u91 91)⟩,⟨Z859,(R u117 Z1907 117),Z3355,(R Z6490 u64 64)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z7093 u52 52),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1158,Z2272,Z3830⟩,⟨⟨Z436,Z7424,Z436,Z436⟩,(R u60 (R u32 Z1412 32) 60),(R u53 Z2735 53),(R (R Z4815 u14 14) u78 78)⟩,⟨⟨Z713,Z7713,Z713,Z713⟩,(R (R u32 Z1628 32) u64 64),(R u60 (R u57 Z3001 57) 60),Z6046⟩,⟨(R Z966 u67 67),(R u104 Z2010 104),Z3420,(R (R Z6710 u52 52) u64 64)⟩⟩,⟨⟨⟨Z281,(R Z7187 u64 64),Z281,Z281⟩,(R u32 Z1184 32),(R u46 (R u45 Z2354 45) 46),Z3877⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R Z7482 u64 64),(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,Z1487,(R u117 Z2752 117),(R (R Z4859 u14 14) u78 78)⟩,⟨⟨Z736,(R Z7788 u111 111),Z736,Z736⟩,(R (R Z1763 u66 66) u114 114),Z3199,Z6214⟩,⟨(R u68 Z1012 68),(R u121 Z2112 121),Z3501,(R Z6847 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6936,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1098 u54 54),(R Z2184 u110 110),Z3641⟩,⟨⟨(R u4 Z339 4),(R Z7264 u64 64),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u121 Z1280 121),Z2461,(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R u68 Z574 68),Z7638,(R u68 Z574 68),(R u68 Z574 68)⟩,(R (R Z1550 u78 78) u96 96),(R (R u56 (R (R (R Z2880 u40 40) u52 52) u54 54) 56) u64 64),(R (R Z5073 u27 27) u91 91)⟩,⟨(R Z806 u78 78),(R u68 Z1853 68),(R (R Z3311 u120 120) u124 124),Z6366⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z7006 u111 111),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1125,(R Z2236 u111 111),Z3778⟩,⟨⟨(R u1 Z389 1),(R Z7350 u111 111),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1326,Z2660,(R (R Z4797 u14 14) u78 78)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z7679 u111 111),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R Z1603 u96 96),(R u121 Z2939 121),Z5557⟩,⟨Z892,(R u46 Z1942 46),Z3375,(R Z6532 u64 64)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z7123,(R u65 Z219 65),(R u65 Z219 65)⟩,Z1164,Z2281,Z3854⟩,⟨⟨(R (R Z462 u2 2) u14 14),(R Z7433 u64 64),(R (R Z462 u2 2) u14 14),(R (R Z462 u2 2) u14 14)⟩,(R (R (R Z1445 u91 91) u96 96) u124 124),(R u117 Z2739 117),(R (R Z4821 u14 14) u78 78)⟩,⟨⟨Z717,(R Z7725 u52 52),Z717,Z717⟩,(R u65 Z1689 65),(R u57 Z3013 57),Z6066⟩,⟨Z970,(R u104 Z2060 104),Z3427,(R Z6730 u64 64)⟩⟩,⟨⟨⟨(R Z304 u3 3),Z7193,(R Z304 u3 3),(R Z304 u3 3)⟩,(R u56 (R u32 Z1200 32) 56),(R u45 Z2403 45),Z3883⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R Z7511 u64 64),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,Z1498,(R u56 (R u53 Z2807 53) 56),(R (R Z4869 u14 14) u78 78)⟩,⟨⟨Z743,(R (R Z7817 u52 52) u64 64),Z743,Z743⟩,(R Z1787 u3 3),(R Z3208 u110 110),Z6238⟩,⟨Z1023,(R u121 Z2125 121),Z3530,Z6890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6945 u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1107,(R Z2188 u110 110),Z3680⟩,⟨⟨(R u4 Z351 4),(R (R Z7291 u64 64) u111 111),(R u4 Z351 4),(R u4 Z351 4)⟩,Z1299,Z2499,(R (R Z4767 u14 14) u78 78)⟩,⟨⟨(R u68 Z583 68),Z7644,(R u68 Z583 68),(R u68 Z583 68)⟩,(R u32 Z1556 32),(R u57 Z2921 57),(R (R Z5193 u27 27) u91 91)⟩,⟨(R (R Z810 u78 78) u96 96),(R u68 Z1860 68),(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z6442 u52 52)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z7035 u64 64) u111 111),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1129,(R Z2241 u111 111),Z3787⟩,⟨⟨(R u65 Z418 65),(R Z7367 u111 111),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1335,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R (R Z4802 u14 14) u27 27) u78 78) u91 91)⟩,⟨⟨Z705,(R (R Z7687 u52 52) u64 64),Z705,Z705⟩,(R u32 Z1609 32),(R u121 Z2943 121),Z5966⟩,⟨(R (R Z914 u66 66) u114 114),(R u104 Z1963 104),Z3384,(R Z6622 u52 52)⟩⟩,⟨⟨⟨(R Z251 u2 2),(R Z7136 u64 64),(R Z251 u2 2),(R Z251 u2 2)⟩,Z1175,(R Z2293 u124 124),Z3861⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R Z7450 u111 111),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,(R Z1471 u61 61),(R u117 Z2743 117),(R (R Z4842 u14 14) u78 78)⟩,⟨⟨Z721,(R (R Z7732 u52 52) u64 64),Z721,Z721⟩,Z1712,(R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64),Z6122⟩,⟨(R u4 Z982 4),(R u104 Z2071 104),Z3446,(R Z6792 u64 64)⟩⟩,⟨⟨⟨Z315,Z7228,Z315,Z315⟩,(R (R Z1230 u96 96) u120 120),Z2409,(R (R Z4739 u14 14) u78 78)⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R Z7537 u52 52),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,(R u32 Z1502 32),(R u53 Z2817 53),(R (R Z4887 u14 14) u78 78)⟩,⟨⟨(R Z754 u111 111),(R (R Z7847 u64 64) u111 111),(R Z754 u111 111),(R Z754 u111 111)⟩,Z1808,(R (R Z3233 u61 61) u64 64),(R Z6286 u52 52)⟩,⟨(R u117 Z1053 117),Z2140,Z3589,Z6906⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R Z6980 u52 52),(R u4 Z154 4),(R u4 Z154 4)⟩,Z1115,Z2198,Z3727⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z7298,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,(R Z1310 u58 58),(R u121 (R u117 Z2550 117) 121),(R (R Z4783 u14 14) u78 78)⟩,⟨⟨(R u68 Z590 68),(R Z7651 u64 64),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1568,(R u121 Z2931 121),Z5263⟩,⟨(R u65 Z845 65),(R u53 Z1874 53),Z3341,Z6466⟩⟩,⟨⟨⟨(R u65 Z202 65),Z7057,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1146,(R u60 Z2254 60),Z3826⟩,⟨⟨(R u65 Z427 65),(R (R Z7397 u52 52) u64 64),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1339,(R (R Z2717 u120 120) u124 124),(R (R (R (R Z4808 u14 14) u27 27) u78 78) u91 91)⟩,⟨⟨Z709,(R Z7704 u64 64),Z709,Z709⟩,(R u32 Z1617 32),(R u121 Z2979 121),Z6030⟩,⟨(R (R Z942 u3 3) u27 27),Z1995,Z3413,(R Z6678 u111 111)⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z7177,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,Z1179,(R u46 (R u45 Z2349 45) 46),Z3873⟩,⟨⟨Z493,(R Z7460 u64 64),Z493,Z493⟩,Z1478,(R u117 Z2748 117),(R (R Z4850 u14 14) u78 78)⟩,⟨⟨Z725,(R Z7762 u64 64),Z725,Z725⟩,Z1749,(R u121 (R u117 Z3142 117) 121),Z6170⟩,⟨(R u68 Z1004 68),(R (R u104 Z2081 104) u120 120),Z3488,(R Z6827 u52 52)⟩⟩,⟨⟨⟨Z327,Z7241,Z327,Z327⟩,Z1235,(R u45 Z2414 45),(R (R Z4744 u14 14) u78 78)⟩,⟨⟨(R u4 Z554 4),(R Z7587 u64 64),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u32 Z1515 32),(R u53 Z2821 53),(R (R Z4955 u27 27) u91 91)⟩,⟨Z758,(R Z1816 u67 67),Z3246,Z6306⟩,⟨(R u117 Z1062 117),Z2164,Z3596,(R Z6916 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6931 u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1070,Z2178,Z3620⟩,⟨⟨(R Z333 u67 67),(R Z7254 u111 111),(R Z333 u67 67),(R Z333 u67 67)⟩,(R u121 Z1270 121),Z2454,(R (R Z4752 u14 14) u78 78)⟩,⟨⟨(R u4 Z563 4),(R Z7624 u111 111),(R u4 Z563 4),(R u4 Z563 4)⟩,Z1544,(R u117 Z2846 117),(R (R Z5058 u27 27) u91 91)⟩,⟨Z791,(R u4 Z1833 4),(R Z3261 u111 111),(R Z6346 u64 64)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z6991 u64 64),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1122,Z2225,Z3741⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z7340 u111 111),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,Z1319,(R (R Z2634 u49 49) u52 52),(R (R Z4790 u14 14) u78 78)⟩,⟨⟨Z637,(R Z7665 u52 52),Z637,Z637⟩,(R (R Z1600 u91 91) u96 96),(R u121 Z2936 121),Z5373⟩,⟨Z864,(R u117 Z1909 117),Z3359,(R Z6492 u64 64)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z7108,(R u65 Z213 65),(R u65 Z213 65)⟩,Z1160,Z2273,Z3835⟩,⟨⟨Z440,Z7425,Z440,Z440⟩,(R (R Z1441 u91 91) u96 96),(R (R (R u53 (R Z2736 u49 49) 53) u54 54) u61 61),(R (R Z4816 u14 14) u78 78)⟩,⟨⟨Z714,(R Z7715 u111 111),Z714,Z714⟩,(R (R u32 Z1630 32) u64 64),(R u60 (R u57 Z3002 57) 60),Z6050⟩,⟨(R (R Z967 u67 67) u91 91),(R u104 Z2013 104),Z3422,(R (R Z6712 u52 52) u64 64)⟩⟩,⟨⟨⟨Z301,Z7190,Z301,Z301⟩,(R u56 Z1186 56),(R u46 (R u45 Z2356 45) 46),Z3879⟩,⟨⟨Z520,(R (R Z7486 u52 52) u111 111),Z520,Z520⟩,Z1495,(R u117 Z2787 117),(R (R Z4861 u14 14) u78 78)⟩,⟨⟨Z737,(R Z7790 u64 64),Z737,Z737⟩,(R (R Z1764 u66 66) u114 114),(R Z3205 u110 110),(R Z6222 u111 111)⟩,⟨(R u68 Z1013 68),(R u121 Z2117 121),Z3503,(R Z6854 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6937,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1100 u54 54),(R Z2185 u110 110),Z3642⟩,⟨⟨(R u4 Z340 4),(R Z7284 u111 111),(R u4 Z340 4),(R u4 Z340 4)⟩,(R Z1282 u91 91),(R u46 Z2467 46),(R (R Z4758 u14 14) u78 78)⟩,⟨⟨(R u68 Z577 68),(R Z7640 u111 111),(R u68 Z577 68),(R u68 Z577 68)⟩,(R (R Z1552 u78 78) u96 96),(R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64),(R (R Z5092 u27 27) u91 91)⟩,⟨(R (R Z807 u78 78) u96 96),(R u68 Z1854 68),(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z6394 u52 52)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7007 u52 52),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1126,(R Z2237 u111 111),Z3780⟩,⟨⟨(R u1 Z392 1),(R Z7351 u52 52),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1328,Z2661,(R (R Z4798 u14 14) u78 78)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z7681 u64 64),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,(R (R Z1604 u91 91) u96 96),(R u121 Z2940 121),Z5663⟩,⟨Z895,(R u104 Z1951 104),Z3376,(R Z6562 u52 52)⟩⟩,⟨⟨⟨Z225,(R Z7126 u52 52),Z225,Z225⟩,Z1165,(R Z2289 u124 124),Z3858⟩,⟨⟨(R (R Z466 u2 2) u14 14),(R Z7441 u111 111),(R (R Z466 u2 2) u14 14),(R (R Z466 u2 2) u14 14)⟩,(R (R Z1446 u96 96) u124 124),(R u117 Z2740 117),(R (R Z4824 u14 14) u78 78)⟩,⟨⟨Z718,(R Z7726 u64 64),Z718,Z718⟩,(R u65 Z1692 65),(R u121 Z3036 121),(R Z6090 u111 111)⟩,⟨(R u4 Z973 4),(R u104 Z2061 104),Z3428,(R Z6763 u64 64)⟩⟩,⟨⟨⟨(R Z306 u3 3),(R Z7199 u111 111),(R Z306 u3 3),(R Z306 u3 3)⟩,(R u56 (R u32 Z1202 32) 56),(R u45 Z2404 45),Z3884⟩,⟨⟨(R Z541 u67 67),(R Z7520 u52 52),(R Z541 u67 67),(R Z541 u67 67)⟩,Z1499,(R u56 (R u53 Z2808 53) 56),(R (R Z4871 u14 14) u78 78)⟩,⟨⟨Z745,(R Z7826 u64 64),Z745,Z745⟩,Z1797,(R Z3209 u110 110),Z6246⟩,⟨(R u53 Z1027 53),(R Z2131 u109 109),Z3536,Z6901⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z6970 u64 64),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,Z1110,Z2189,Z3682⟩,⟨⟨(R u68 Z361 68),(R (R Z7292 u52 52) u64 64),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1300,(R u104 Z2500 104),(R (R (R (R Z4769 u14 14) u27 27) u78 78) u91 91)⟩,⟨⟨(R u68 Z586 68),Z7647,(R u68 Z586 68),(R u68 Z586 68)⟩,(R u32 Z1557 32),(R u57 Z2922 57),(R (R Z5212 u27 27) u91 91)⟩,⟨(R u1 Z814 1),(R u104 (R u68 Z1862 68) 104),Z3317,Z6450⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z7036 u52 52) u64 64),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1134,Z2242,Z3801⟩,⟨⟨(R u65 Z421 65),(R Z7369 u64 64),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1336,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R (R Z4803 u14 14) u27 27) u78 78) u91 91)⟩,⟨⟨Z706,(R Z7695 u52 52),Z706,Z706⟩,(R u32 Z1611 32),(R u121 Z2944 121),Z5970⟩,⟨(R (R Z915 u66 66) u114 114),(R u104 Z1966 104),Z3385,Z6634⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),(R (R Z7172 u52 52) u64 64),(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,Z1176,(R Z2294 u124 124),Z3862⟩,⟨⟨(R (R Z488 u66 66) u78 78),(R Z7452 u64 64),(R (R Z488 u66 66) u78 78),(R (R Z488 u66 66) u78 78)⟩,Z1474,(R u117 Z2744 117),(R (R Z4847 u14 14) u78 78)⟩,⟨⟨Z722,(R Z7740 u64 64),Z722,Z722⟩,(R u50 Z1729 50),(R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64),Z6126⟩,⟨(R u4 Z984 4),(R (R u104 Z2077 104) u120 120),Z3469,(R Z6817 u64 64)⟩⟩,⟨⟨⟨Z316,Z7229,Z316,Z316⟩,(R (R Z1232 u96 96) u120 120),Z2410,(R (R Z4740 u14 14) u78 78)⟩,⟨⟨Z546,(R (R Z7566 u52 52) u64 64),Z546,Z546⟩,(R u32 Z1504 32),(R u53 Z2818 53),(R (R Z4888 u14 14) u78 78)⟩,⟨⟨(R Z755 u111 111),(R (R Z7848 u52 52) u64 64),(R Z755 u111 111),(R Z755 u111 111)⟩,(R Z1813 u67 67),(R (R Z3234 u61 61) u64 64),Z6294⟩,⟨(R u117 Z1056 117),(R u46 Z2147 46),Z3591,Z6907⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),(R Z6981 u64 64),(R u4 Z156 4),(R u4 Z156 4)⟩,Z1116,Z2207,Z3729⟩,⟨⟨(R u68 Z371 68),(R Z7304 u111 111),(R u68 Z371 68),(R u68 Z371 68)⟩,(R Z1311 u58 58),(R u121 (R u117 Z2551 117) 121),(R (R (R (R Z4784 u14 14) u27 27) u78 78) u91 91)⟩,⟨⟨(R u68 Z592 68),Z7655,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1593,(R u121 Z2932 121),(R (R Z5317 u27 27) u91 91)⟩,⟨(R u65 Z849 65),(R u53 (R u45 Z1885 45) 53),Z3351,Z6474⟩⟩,⟨⟨⟨(R u65 Z206 65),Z7071,(R u65 Z206 65),(R u65 Z206 65)⟩,Z1147,Z2264,Z3827⟩,⟨⟨(R u65 Z428 65),(R Z7409 u52 52),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1340,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R (R Z4811 u14 14) u27 27) u78 78) u91 91)⟩,⟨⟨Z710,Z7707,Z710,Z710⟩,(R u32 Z1618 32),(R u121 Z2982 121),Z6034⟩,⟨Z950,(R Z2001 u40 40),Z3415,(R Z6682 u52 52)⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z7179,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,Z1180,(R u46 (R u45 Z2350 45) 46),Z3874⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R Z7467 u64 64),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,Z1479,(R u117 Z2749 117),(R (R Z4852 u14 14) u78 78)⟩,⟨⟨Z732,(R (R Z7767 u64 64) u111 111),Z732,Z732⟩,(R Z1760 u66 66),(R u121 (R u117 Z3149 117) 121),Z6174⟩,⟨(R u68 Z1006 68),(R (R u104 Z2082 104) u120 120),Z3493,(R Z6828 u64 64)⟩⟩,⟨⟨⟨(R Z328 u67 67),Z7243,(R Z328 u67 67),(R Z328 u67 67)⟩,(R u57 Z1242 57),(R u45 Z2415 45),(R (R Z4746 u14 14) u78 78)⟩,⟨⟨(R u4 Z555 4),(R Z7594 u111 111),(R u4 Z555 4),(R u4 Z555 4)⟩,(R Z1525 u14 14),(R u53 Z2822 53),(R (R Z4957 u27 27) u91 91)⟩,⟨(R u32 Z766 32),(R Z1817 u67 67),Z3255,Z6322⟩,⟨(R u117 Z1064 117),Z2166,Z3602,Z6917⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18515 ok18515)
