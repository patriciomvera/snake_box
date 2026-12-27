import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s23826 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117658348290134) (lf 155653) (lf 155653)) (node (lf 103916265447589) (lf 9371909862027747311674) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622493337) (lf 1044936278015803448) (lf 123709622493337) (lf 123709622493337)) (lf 3359035)) (node (node (lf 112159850864772) (lf 14227767340) (lf 112159850864772) (lf 112159850864772)) (node (lf 69823216705591) (lf 9298122900026426048596) (lf 69823216705591) (lf 69823216705591)) (node (lf 893027) (lf 855780696558911536) (lf 893027) (lf 893027)) (lf 3375485)) (node (node (lf 102264984453258) (lf 1008923975952810030) (lf 102264984453258) (lf 102264984453258)) (node (lf 13490512069) (lf 1144039658134372452) (lf 13490512069) (lf 13490512069)) (node (lf 974899) (lf 891813887597920312) (lf 974899) (lf 974899)) (lf 8926462006)) (node (node (lf 3959791659) (lf 12482723894) (lf 3959791659) (lf 3959791659)) (node (lf 123709085556881) (lf 124807187660848) (lf 123709085556881) (lf 123709085556881)) (lf 141304224653501) (lf 139647037456496))) (node (node (node (lf 1597587) (lf 1144039660281905252) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123407855654) (lf 1135009369001164858) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17181712600) (lf 1044938477173276686) (lf 17181712600) (lf 17181712600)) (lf 3162439)) (node (node (lf 7600842271574514024582) (lf 126451354222636) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1597507) (lf 9298194957620464107604) (lf 1597507) (lf 1597507)) (node (lf 1859787) (lf 140750106165284) (lf 1859787) (lf 1859787)) (lf 10604306476)) (node (node (lf 12013854883) (lf 1026916380605972526) (lf 12013854883) (lf 12013854883)) (node (lf 13893197963) (lf 124807724236868) (lf 13893197963) (lf 13893197963)) (node (lf 1859763) (lf 17181409374) (lf 1859763) (lf 1859763)) (lf 1026932874152804428)) (node (node (lf 91277957943850287122169894) (lf 113257751363638) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972369477) (lf 140749837393976) (lf 48933972369477) (lf 48933972369477)) (lf 9445881521099734106302) (lf 138549069316140))) (node (node (node (lf 1237127) (lf 1035923578652311596) (lf 1237127) (lf 1237127)) (node (lf 1531963) (lf 1144037464345657420) (lf 1531963) (lf 1531963)) (node (lf 9003074085041039229124) (lf 936845489449074736) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391845)) (node (node (lf 12013756563) (lf 11677384750) (lf 12013756563) (lf 12013756563)) (node (lf 125908377182403) (lf 1144031961552912470) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676941) (lf 8560118009296671146032) (lf 15906676941) (lf 15906676941)) (lf 138547391594540)) (node (node (lf 88858040197222780681601030) (lf 9371783757939645825076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062962225558880396) (lf 15235252372) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16980549813) (lf 117656804786262)) (node (node (lf 1450033) (lf 15301640246) (lf 1450033) (lf 1450033)) (node (lf 52232775721043) (lf 127558583386206) (lf 52232775721043) (lf 52232775721043)) (lf 3260681) (lf 112160789856310))) (node (node (node (lf 1646745) (lf 954865381221548076) (lf 1646745) (lf 1646745)) (node (lf 9224218816401005428890) (lf 125358150811726) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1908841) (lf 7674593214670058078230) (lf 1908841) (lf 1908841)) (lf 3457393)) (node (node (lf 711652314142883974) (lf 918829989012013102) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 127008023109831) (lf 139653412798566) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911023) (lf 1153030368069730352) (lf 16040911023) (lf 16040911023)) (lf 1144009971924451374)) (node (node (lf 7046766629) (lf 139650057355316) (lf 7046766629) (lf 7046766629)) (node (lf 1071971074416656582) (lf 15235252378) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 17114783959) (lf 139653010202750)) (node (node (lf 3691405347) (lf 1144052852273938486) (lf 3691405347) (lf 3691405347)) (node (lf 1108004270019068054) (lf 12617728140) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3457325) (lf 1135009371282964538)))) (node (node (node (node (lf 286731) (lf 15302115428) (lf 286731) (lf 286731)) (node (lf 103915996881045) (lf 12483166266) (lf 103915996881045) (lf 103915996881045)) (node (lf 977398781112287384) (lf 127555966435432) (lf 977398781112287384) (lf 977398781112287384)) (lf 3522875)) (node (node (lf 9961593105863866925062) (lf 117655261069356) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 140200551866543) (lf 14227996756) (lf 140200551866543) (lf 140200551866543)) (node (lf 909355) (lf 107764757250116) (lf 909355) (lf 909355)) (lf 3473789)) (node (node (lf 105014032031887) (lf 15033810990) (lf 105014032031887) (lf 105014032031887)) (node (lf 14027399365) (lf 1135033558257041510) (lf 14027399365) (lf 14027399365)) (node (lf 2056437) (lf 1153049060304551992) (lf 2056437) (lf 2056437)) (lf 139646903238710)) (node (node (lf 12550791339) (lf 1135009369000722486) (lf 12550791339) (lf 12550791339)) (node (lf 1008921229322190992) (lf 1022431476434206768) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1153060609606910140) (lf 95668115193900))) (node (node (node (lf 303109) (lf 138549069316208) (lf 303109) (lf 303109)) (node (lf 1515577) (lf 113263388508236) (lf 1515577) (lf 1515577)) (node (lf 827491) (lf 140747018584078) (lf 827491) (lf 827491)) (lf 3457359)) (node (node (lf 11879456909) (lf 138546787516460) (lf 11879456909) (lf 11879456909)) (node (lf 14161584323) (lf 1144030862041350228) (lf 14161584323) (lf 14161584323)) (node (lf 9224444023323630321834) (lf 846777896155938854) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 1294471)) (node (node (lf 55528894341157) (lf 1035923579860729902) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436448837) (lf 127558583681128) (lf 5436448837) (lf 5436448837)) (node (lf 8389599349) (lf 1153049060707205182) (lf 8389599349) (lf 8389599349)) (lf 963883579015348302)) (node (node (lf 105015240155303) (lf 1035944469373550646) (lf 105015240155303) (lf 105015240155303)) (node (lf 117112149942421) (lf 1022431477776384068) (lf 117112149942421) (lf 117112149942421)) (lf 141304359002337) (lf 927837191353778222))) (node (node (node (lf 1187975) (lf 1144009971319816236) (lf 1187975) (lf 1187975)) (node (lf 1414197357163462698) (lf 9298185946023162839116) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 9003074083391570215076) (lf 882806691967041592) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359079)) (node (node (lf 117110136283283) (lf 95665565122606) (lf 117110136283283) (lf 117110136283283)) (node (lf 8412634141899923931268) (lf 1835120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584211047) (lf 891816092124102704) (lf 7584211047) (lf 7584211047)) (lf 95666437537838)) (node (node (lf 783718705347707014) (lf 7896161325630509187124) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535523139599) (lf 124809066479704) (lf 44535523139599) (lf 44535523139599)) (lf 2023543) (lf 917509)) (node (node (lf 7583703087) (lf 16912449590) (lf 7583703087) (lf 7583703087)) (node (lf 48934106488855) (lf 10335977612) (lf 48934106488855) (lf 48934106488855)) (lf 3244303) (lf 1294390))) (node (node (node (lf 10403029131) (lf 102262098051116) (lf 10403029131) (lf 10403029131)) (node (lf 138551150198964) (lf 138552290541646) (lf 138551150198964) (lf 138551150198964)) (node (lf 62129454243881) (lf 846777895082197014) (lf 62129454243881) (lf 62129454243881)) (lf 3391859)) (node (node (lf 963857191810515078) (lf 1008919577906233390) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8486466157489772093574) (lf 16912449656) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856913457) (lf 855787295641944120) (lf 62129856913457) (lf 62129856913457)) (lf 1026919680013271092)) (node (node (lf 11879653543) (lf 1026919679140855860) (lf 11879653543) (lf 11879653543)) (node (lf 1071971074416623758) (lf 127558583795816) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 13872496543863466164280) (lf 125353252028516)) (node (node (lf 12148170899) (lf 918836586081779770) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 828752500785348644) (lf 1777753) (lf 1777753)) (lf 3440943) (lf 112160790216780)))) (node (node (node (node (lf 1204357) (lf 17046945918) (lf 1204357) (lf 1204357)) (node (lf 9002839869819446395028) (lf 1026943872825851962) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 696397) (lf 140750642839620) (lf 696397) (lf 696397)) (lf 3440961)) (node (node (lf 96217938911371) (lf 15301640236) (lf 96217938911371) (lf 96217938911371)) (node (lf 139650796044462) (lf 1035951073825439828) (lf 139650796044462) (lf 139650796044462)) (node (lf 1941731) (lf 17181409434) (lf 1941731) (lf 1941731)) (lf 3408255)) (node (node (lf 104464276209814) (lf 11677925422) (lf 104464276209814) (lf 104464276209814)) (node (lf 15638077641) (lf 1144052852273938552) (lf 15638077641) (lf 15638077641)) (node (lf 2056439) (lf 140750643232836) (lf 2056439) (lf 2056439)) (lf 1026922978548154426)) (node (node (lf 837765199679471754) (lf 123158993141814) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5704933395) (lf 1022421581366280248) (lf 5704933395) (lf 5704933395)) (lf 14093884496544902529086) (lf 112160789856300))) (node (node (node (lf 1351813) (lf 810743593928343596) (lf 1351813) (lf 1351813)) (node (lf 8120639541) (lf 15034056780) (lf 8120639541) (lf 8120639541)) (node (lf 1859779) (lf 114359545266256) (lf 1859779) (lf 1859779)) (lf 3342673)) (node (node (lf 5570224147) (lf 1144052852273938476) (lf 5570224147) (lf 5570224147)) (node (lf 8338874188302428700867) (lf 126458199326806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584194637) (lf 7674701309857208188966) (lf 7584194637) (lf 7584194637)) (lf 8925921324)) (node (node (lf 125906229469349) (lf 1135002771931463726) (lf 125906229469349) (lf 125906229469349)) (node (lf 130306155323589) (lf 1022413881966198798) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389566565) (lf 1153049061244076102) (lf 8389566565) (lf 8389566565)) (lf 123159530479700)) (node (node (lf 105015105904783) (lf 14362001462) (lf 105015105904783) (lf 105015105904783)) (node (lf 134704470204565) (lf 124807858077766) (lf 134704470204565) (lf 134704470204565)) (lf 141304291885280) (lf 95668115734574))) (node (node (node (lf 1187973) (lf 1144013269854748716) (lf 1187973) (lf 1187973)) (node (lf 103916399648939) (lf 112158240014412) (lf 103916399648939) (lf 103916399648939)) (node (lf 108203214782563847118798886) (lf 114361826967632) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342697)) (node (node (lf 954862087049461892) (lf 7822257252446690033710) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 56630151028807) (lf 126459138850916) (lf 56630151028807) (lf 56630151028807)) (node (lf 8523735143) (lf 1044938479454978096) (lf 8523735143) (lf 8523735143)) (lf 963865983540641799)) (node (node (lf 1035923583015338118) (lf 117659824472116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232104501263) (lf 1022425977131155478) (lf 52232104501263) (lf 52232104501263)) (lf 8121147447) (lf 1089656)) (node (node (lf 11879694504) (lf 1135032458745249846) (lf 11879694504) (lf 11879694504)) (node (lf 119311441748119) (lf 104463537897534) (lf 119311441748119) (lf 119311441748119)) (lf 3178789) (lf 10604183606))) (node (node (node (lf 11476787339) (lf 123158993141804) (lf 11476787339) (lf 11476787339)) (node (lf 1564735) (lf 1135020364117442638) (lf 1564735) (lf 1564735)) (node (lf 108807456308923179341512744) (lf 828744801116946454) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375481)) (node (node (lf 12416393365) (lf 9298086850338686091310) (lf 12416393365) (lf 12416393365)) (node (lf 5973286983) (lf 125359358869604) (lf 5973286983) (lf 5973286983)) (node (lf 111225344864161882050265136) (lf 972880885953790008) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 1144013270325116980)) (node (node (lf 12416524453) (lf 98964100481076) (lf 12416524453) (lf 12416524453)) (node (lf 1513254010252525640) (lf 1044959919126413348) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 1040507) (lf 126452763590758)) (node (node (lf 1482805) (lf 9298086856935755857978) (lf 1482805) (lf 1482805)) (node (lf 1549304248486510664) (lf 882802293383659568) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3391797) (lf 123159128031310)))) (node (node (node (node (lf 1204363) (lf 138553498779772) (lf 1204363) (lf 1204363)) (node (lf 34638441930775) (lf 1026922977138868282) (lf 34638441930775) (lf 34638441930775)) (node (lf 1576329145188270158) (lf 17181016158) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3195205)) (node (node (lf 6420178585566483398790) (lf 16912449580) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 516153) (lf 1026937271326900308) (lf 516153) (lf 516153)) (node (lf 1958115) (lf 140753058873448) (lf 1958115) (lf 1958115)) (lf 113258757996549)) (node (node (lf 2617548835) (lf 123156980170798) (lf 2617548835) (lf 2617548835)) (node (lf 13893214411) (lf 124805576753188) (lf 13893214411) (lf 13893214411)) (node (lf 2056419) (lf 140750777450566) (lf 2056419) (lf 2056419)) (lf 1144016568860000314)) (node (node (lf 1351139264859291684) (lf 13825065014) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 14430134467) (lf 972878682836893752) (lf 14430134467) (lf 14430134467)) (lf 141304358953151) (lf 15033679916))) (node (node (node (lf 188423) (lf 927837185984806956) (lf 188423) (lf 188423)) (node (lf 12416614552) (lf 13691191372) (lf 12416614552) (lf 12416614552)) (node (lf 107598678076773038304280644) (lf 855774099086491684) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293529)) (node (node (lf 14161191059) (lf 9371756733043346669614) (lf 14161191059) (lf 14161191059)) (node (lf 97926681079912863791333380) (lf 139652339056726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389501005) (lf 7305739412282139934768) (lf 8389501005) (lf 8389501005)) (lf 125353251864620)) (node (node (lf 1026919682161262724) (lf 123157382348852) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1062963875027697860) (lf 15234973844) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7852564533) (lf 1144030862511161428)) (node (node (lf 8781442908838841073806) (lf 117655797940278) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9002984002601856041108) (lf 124808529166416) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3547567) (lf 123157383200820))) (node (node (node (lf 1253521) (lf 442412) (lf 1253521) (lf 1253521)) (node (lf 105015911211163) (lf 8486466157483194499150) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407143297191) (lf 1044939577087557694) (lf 131407143297191) (lf 131407143297191)) (lf 3285391)) (node (node (lf 1252047976952643590) (lf 9297996778346138517550) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 98531217821735768226848774) (lf 139653278580836) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523735087) (lf 855780692532379696) (lf 8523735087) (lf 8523735087)) (lf 95666438012974)) (node (node (lf 3825541159) (lf 126455917625396) (lf 3825541159) (lf 3825541159)) (node (lf 131405666967751) (lf 1044959918186889238) (lf 131405666967751) (lf 131405666967751)) (lf 7986798679) (lf 125359359041636)) (node (node (lf 1466419) (lf 138546787516470) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 127553282080872) (lf 118211661586583) (lf 118211661586583)) (lf 3309863) (lf 12483543098))) (node (node (node (lf 7453250302387237781643) (lf 1035941170838618156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228309039) (lf 117661971955796) (lf 4228309039) (lf 4228309039)) (node (lf 1049465172316979368) (lf 140750106050582) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473785)) (node (node (lf 102815008776331) (lf 954858786031042606) (lf 102815008776331) (lf 102815008776331)) (node (lf 7047028805) (lf 9371981942711529554020) (lf 7047028805) (lf 7047028805)) (node (lf 974965) (lf 855785090578890808) (lf 974965) (lf 974965)) (lf 117656670355510)) (node (node (lf 15637881001) (lf 1144013269855305780) (lf 15637881001) (lf 15637881001)) (node (lf 114912858316945) (lf 1022431475763118118) (lf 114912858316945) (lf 114912858316945)) (lf 2056379) (lf 1144040758115811430)) (node (node (lf 101716973740181) (lf 117660227125306) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441764505) (lf 103366442188856) (lf 119311441764505) (lf 119311441764505)) (lf 3359031) (lf 116558836727892))))) (node (node (node (node (node (lf 286725) (lf 117658348355670) (lf 286725) (lf 286725)) (node (lf 103916265447573) (lf 15033909306) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008925627905638600) (lf 140749837533240) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3391803)) (node (node (lf 1171471) (lf 123159530078252) (lf 1171471) (lf 1171471)) (node (lf 69823216705583) (lf 15034122324) (lf 69823216705583) (lf 69823216705583)) (node (lf 1007725) (lf 140749300777008) (lf 1007725) (lf 1007725)) (lf 3391869)) (node (node (lf 837756402512576650) (lf 8486466139891008454702) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14027399367) (lf 9372081021903331885156) (lf 14027399367) (lf 14027399367)) (node (lf 811059) (lf 8560226100085774745656) (lf 811059) (lf 811059)) (lf 138546787041285)) (node (node (lf 3959808043) (lf 123157785034806) (lf 3959808043) (lf 3959808043)) (node (lf 1008921229322191048) (lf 1022421580829409328) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1153060609606975724) (lf 138547391594616))) (node (node (node (lf 1597603) (lf 126454441312358) (lf 1597603) (lf 1597603)) (node (lf 93696104730989123407855638) (lf 1144016568390123578) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17181712592) (lf 140750105985038) (lf 17181712592) (lf 17181712592)) (lf 3211591)) (node (node (lf 9731956877) (lf 126451891093548) (lf 9731956877) (lf 9731956877)) (node (lf 4765294659) (lf 116556286525524) (lf 4765294659) (lf 4765294659)) (node (lf 1859755) (lf 140748494979108) (lf 1859755) (lf 1859755)) (lf 102265185673274)) (node (node (lf 12013887651) (lf 9298185929530488422446) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 124807858454598) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 140753059151976) (lf 1728691) (lf 1728691)) (lf 1026932874287022156)) (node (node (lf 91277957943850287122169870) (lf 1135020364117164086) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5973385285) (lf 124807724630084) (lf 5973385285) (lf 5973385285)) (lf 1153061709118619838) (lf 139648580960300))) (node (node (node (lf 1368199) (lf 95665028186156) (lf 1368199) (lf 1368199)) (node (lf 11585104751532957909034) (lf 8486529206778466173004) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9003074085041039229092) (lf 140749300727856) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424613)) (node (node (lf 14161240211) (lf 123156979695662) (lf 14161240211) (lf 14161240211)) (node (lf 117111747322053) (lf 1135024762164019286) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980484301) (lf 1153022671488221232) (lf 16980484301) (lf 16980484301)) (lf 139646903238700)) (node (node (lf 88859811084653856798556166) (lf 112162266251316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062963875027648652) (lf 124807724302404) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16443547861) (lf 1835141)) (node (node (lf 3288719405) (lf 15435874358) (lf 3288719405) (lf 3288719405)) (node (lf 48934106587159) (lf 140753059471464) (lf 48934106587159) (lf 48934106587159)) (lf 3293449) (lf 113260301500470))) (node (node (node (lf 1646761) (lf 963872580610506796) (lf 1646761) (lf 1646761)) (node (lf 9224227823600260169882) (lf 126457662455886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129454243941) (lf 6789194535126662774806) (lf 62129454243941) (lf 62129454243941)) (lf 3482023)) (node (node (lf 7895918115861830975622) (lf 918829989548884014) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7896134315035445444742) (lf 983152) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17114718415) (lf 1153040263674527792) (lf 17114718415) (lf 17114718415)) (lf 98964972421172)) (node (node (lf 7046832169) (lf 123157382823988) (lf 7046832169) (lf 7046832169)) (node (lf 936862535504150670) (lf 124807724351556) (lf 936862535504150670) (lf 936862535504150670)) (lf 16577781975) (lf 1035953267681312868)) (node (node (lf 3959840803) (lf 7822338323837052616762) (lf 3959840803) (lf 3959840803)) (node (lf 9076770979996205891734) (lf 114359545200720) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522861) (lf 1144016570537721914)))) (node (node (node (node (lf 548875) (lf 1294448) (lf 548875) (lf 548875)) (node (lf 6936804533563976614036) (lf 12483231802) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008925627905540248) (lf 17181409420) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3350935)) (node (node (lf 1216014783430647814) (lf 1135024762163740716) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 140200551866527) (lf 14228062292) (lf 140200551866527) (lf 140200551866527)) (node (lf 811051) (lf 114361827016784) (lf 811051) (lf 811051)) (lf 3539325)) (node (node (lf 105014031999119) (lf 125356003328046) (lf 105014031999119) (lf 105014031999119)) (node (lf 14564270277) (lf 1144040757646000230) (lf 14564270277) (lf 14564270277)) (node (lf 2007267) (lf 936853188714823742) (lf 2007267) (lf 2007267)) (lf 139647037456438)) (node (node (lf 11745452171) (lf 1144016568389681206) (lf 11745452171) (lf 11745452171)) (node (lf 1008921229322158224) (lf 1044959919931719728) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1139548161054703804) (lf 98966650126380))) (node (node (node (lf 565253) (lf 139648580960368) (lf 565253) (lf 565253)) (node (lf 3825655861) (lf 1008919579919499340) (lf 3825655861) (lf 3825655861)) (node (lf 843875) (lf 96767359221808) (lf 843875) (lf 843875)) (lf 3211601)) (node (node (lf 14026940557) (lf 139646433361964) (lf 14026940557) (lf 14026940557)) (node (lf 13624729795) (lf 9372081013107238862932) (lf 13624729795) (lf 13624729795)) (node (lf 1941613) (lf 7674674288259443916838) (lf 1941613) (lf 1941613)) (lf 10604306544)) (node (node (lf 88255274414891845003001860) (lf 9298194936729743179822) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724082885) (lf 17181728908) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121131109) (lf 140750642462788) (lf 8121131109) (lf 8121131109)) (lf 13825515598)) (node (node (lf 105015240155279) (lf 116556286296118) (lf 105015240155279) (lf 105015240155279)) (node (lf 134704738771141) (lf 1044959921273897028) (lf 134704738771141) (lf 134704738771141)) (lf 141304291885280) (lf 954858789118050350))) (node (node (node (lf 1253511) (lf 98959670804524) (lf 1253511) (lf 1253511)) (node (lf 105016045559987) (lf 1035940071998275660) (lf 105016045559987) (lf 105016045559987)) (node (lf 1892455) (lf 972878684514615352) (lf 1892455) (lf 1892455)) (lf 3408231)) (node (node (lf 117110136316053) (lf 1135002771930923054) (lf 117110136316053) (lf 117110136316053)) (node (lf 8412670170696942895236) (lf 1835128) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523751535) (lf 936852088397889584) (lf 8523751535) (lf 8523751535)) (lf 837765197128482862)) (node (node (lf 8486285992611741450374) (lf 116560312827956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 52232238784583) (lf 127558583746664) (lf 52232238784583) (lf 52232238784583)) (lf 8523817079) (lf 1089648)) (node (node (lf 3288703017) (lf 17046683702) (lf 3288703017) (lf 3288703017)) (node (lf 52232641470487) (lf 96766956503088) (lf 52232641470487) (lf 52232641470487)) (lf 3162391) (lf 15033679926))) (node (node (node (lf 11476770955) (lf 1135009369000722476) (lf 11476770955) (lf 11476770955)) (node (lf 138551150198964) (lf 1035941171509903438) (lf 138551150198964) (lf 138551150198964)) (node (lf 66527500754985) (lf 7305739397988488773654) (lf 66527500754985) (lf 66527500754985)) (lf 3424627)) (node (node (lf 10268893333) (lf 8486430111093989425198) (lf 10268893333) (lf 10268893333)) (node (lf 1646665) (lf 17046683768) (lf 1646665) (lf 1646665)) (node (lf 62129454063665) (lf 882808893406216248) (lf 62129454063665) (lf 62129454063665)) (lf 98964972896308)) (node (node (lf 12416524455) (lf 1035926877858742324) (lf 12416524455) (lf 12416524455)) (node (lf 1071970524325265550) (lf 17181925530) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 13872496543863466033208) (lf 1135032459349426276)) (node (node (lf 12550824099) (lf 113262180548666) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 828759097855115312) (lf 66526426882133) (lf 66526426882133)) (lf 3457327) (lf 1135019266887614540)))) (node (node (node (node (lf 1335429) (lf 125359359246436) (lf 1335429) (lf 1335429)) (node (lf 9002857884217955877012) (lf 123157785477178) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1024085) (lf 1044943974597197894) (lf 1024085) (lf 1024085)) (lf 3473729)) (node (node (lf 113810124955787) (lf 15435874348) (lf 113810124955787) (lf 113810124955787)) (node (lf 139650796044446) (lf 123159530307668) (lf 139650796044446) (lf 139650796044446)) (node (lf 2056429) (lf 140751448260688) (lf 2056429) (lf 2056429)) (lf 3441023)) (node (node (lf 104464276209806) (lf 138550143057966) (lf 104464276209806) (lf 104464276209806)) (node (lf 15638143177) (lf 124804100358158) (lf 15638143177) (lf 15638143177)) (node (lf 2023651) (lf 972886383780364358) (lf 2023651) (lf 2023651)) (lf 102263507779642)) (node (node (lf 1351106279510458404) (lf 1035940071326974006) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430150867) (lf 1022424879901212728) (lf 14430150867) (lf 14430150867)) (lf 14093884496544902398014) (lf 113260301500460))) (node (node (node (lf 1613957) (lf 95661135872044) (lf 1613957) (lf 1613957)) (node (lf 8120639529) (lf 125358016593996) (lf 8120639529) (lf 8120639529)) (node (lf 1859747) (lf 127553684799592) (lf 1859747) (lf 1859747)) (lf 3178841)) (node (node (lf 10134659219) (lf 98967723868206) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 14362214486) (lf 1613893) (lf 1613893)) (node (lf 7584194605) (lf 846777896827027504) (lf 7584194605) (lf 7584194605)) (lf 112159112134700)) (node (node (lf 810740302977712260) (lf 1144009971320422446) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 114912724033677) (lf 1022435872199081998) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566549) (lf 140751447769168) (lf 8389566549) (lf 8389566549)) (lf 1026937272199315540)) (node (node (lf 131404458745999) (lf 123159664312374) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098997070630109380) (lf 1044959921408114758) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 17249059040) (lf 98966650142772))) (node (node (node (lf 1253509) (lf 102258474139692) (lf 1253509) (lf 1253509)) (node (lf 103916399648923) (lf 116562057658446) (lf 103916399648923) (lf 103916399648923)) (node (lf 108203214782563297027211302) (lf 127555966500968) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359083)) (node (node (lf 954862087250813060) (lf 102266258800686) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 56630687948871) (lf 15301738596) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927759) (lf 140750106263600) (lf 7449927759) (lf 7449927759)) (lf 11678031918)) (node (node (lf 1384489) (lf 9371909858729212428340) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 1022431474689376278) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8523800679) (lf 16912523388)) (node (node (lf 11879694480) (lf 1144039658134208566) (lf 11879694480) (lf 11879694480)) (node (lf 135804250415303) (lf 108861584408646) (lf 135804250415303) (lf 135804250415303)) (lf 3162407) (lf 138549069316150))) (node (node (node (lf 13624270987) (lf 112157702848556) (lf 13624270987) (lf 13624270987)) (node (lf 4228341815) (lf 1144027563506401358) (lf 4228341815) (lf 4228341815)) (node (lf 128108608659625) (lf 891816090379272214) (lf 128108608659625) (lf 128108608659625)) (lf 3408249)) (node (node (lf 14563877013) (lf 7896161322331974303790) (lf 14563877013) (lf 14563877013)) (node (lf 7047028807) (lf 1135032465456332900) (lf 7047028807) (lf 7047028807)) (node (lf 13577312605488510795824) (lf 103366441812024) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 102263507337270)) (node (node (lf 15637749925) (lf 1135006070466281524) (lf 15637749925) (lf 15637749925)) (node (lf 1513271052884099144) (lf 1022413883576811558) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 1007675) (lf 126452897808486)) (node (node (lf 11363716797751741530148) (lf 7896161328929044070458) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1549304248486494280) (lf 936845488912203824) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3424565) (lf 113260301844558)))) (node (node (node (node (lf 1335435) (lf 139653010407550) (lf 1335435) (lf 1335435)) (node (lf 31339772698647) (lf 9298185936127558189114) (lf 31339772698647) (lf 31339772698647)) (node (lf 141302345441489) (lf 140753058758760) (lf 141302345441489) (lf 141302345441489)) (lf 3227973)) (node (node (lf 7600770206283894702214) (lf 17046683692) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 516145) (lf 9298185950421209350228) (lf 516145) (lf 516145)) (node (lf 2056431) (lf 846773497975144484) (lf 2056431) (lf 2056431)) (lf 125353386082309)) (node (node (lf 11208532131) (lf 1144037462332391470) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 124806382059568) (lf 13758980291) (lf 13758980291)) (node (lf 2056403) (lf 140751448539216) (lf 2056403) (lf 2056403)) (lf 927853682484691020)) (node (node (lf 1351139265060642852) (lf 123159127375926) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 14430134419) (lf 1044959920468590648) (lf 14430134419) (lf 14430134419)) (lf 141304358887615) (lf 126454441230380))) (node (node (node (lf 319495) (lf 963865983540641836) (lf 319495) (lf 319495)) (node (lf 101716906541208) (lf 138552156323916) (lf 101716906541208) (lf 101716906541208)) (node (lf 107598678076773038304280612) (lf 828759098391986224) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342681)) (node (node (lf 10403111059) (lf 918829986595913774) (lf 10403111059) (lf 10403111059)) (node (lf 97926681115943860034904068) (lf 9298185951520720978006) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8389500973) (lf 7674674293757002055728) (lf 8389500973) (lf 8389500973)) (lf 7516553221)) (node (node (lf 1026919682362613892) (lf 1135006070465806388) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 936861435992506508) (lf 124805576818724) (lf 936861435992506508) (lf 936861435992506508)) (lf 7852433461) (lf 14362386518)) (node (node (lf 8781505959783715651726) (lf 1135024762163740726) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098995421161226388) (lf 1044959922079203408) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3383707) (lf 98966650683444))) (node (node (node (lf 1384593) (lf 138546787041324) (lf 1384593) (lf 1384593)) (node (lf 9224227824150620029098) (lf 963883577471844430) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076870068535266394310) (lf 1044949472692207696) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375473)) (node (node (lf 118207768879251) (lf 9371783754641110941742) (lf 118207768879251) (lf 118207768879251)) (node (lf 127008023060679) (lf 15435956326) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449731119) (lf 8560145030894435418160) (lf 7449731119) (lf 7449731119)) (lf 95666438078510)) (node (node (lf 7046766631) (lf 12080513076) (lf 7046766631) (lf 7046766631)) (node (lf 114912858267791) (lf 124805576867876) (lf 114912858267791) (lf 114912858267791)) (lf 7986798647) (lf 125359359058020)) (node (node (lf 3691421747) (lf 139646433361974) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 17181081740) (lf 135804116066455) (lf 135804116066455)) (lf 3375405) (lf 123157785854010))) (node (node (node (lf 79174300680324) (lf 113257214492716) (lf 79174300680324) (lf 79174300680324)) (node (lf 8523341879) (lf 8486466160781729382484) (lf 8523341879) (lf 8523341879)) (node (lf 128108541313192) (lf 7674701301061115166742) (lf 128108541313192) (lf 128108541313192)) (lf 3539321)) (node (node (lf 86871821664394) (lf 954858786567913518) (lf 86871821664394) (lf 86871821664394)) (node (lf 5973352521) (lf 1135032458745348196) (lf 5973352521) (lf 5973352521)) (node (lf 958563) (lf 8560145035292481929272) (lf 958563) (lf 958563)) (lf 1089590)) (node (node (lf 8560118009301034123428) (lf 9372080995515052818484) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 123709085573321) (lf 1022435873809694758) (lf 123709085573321) (lf 123709085573321)) (lf 2072701) (lf 1144040758250029158)) (node (node (lf 103915996995749) (lf 963872582355566650) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709622509769) (lf 855785093665898552) (lf 123709622509769) (lf 123709622509769)) (lf 3408183) (lf 1135023664934125652))))) (node (node (node (node (node (lf 548869) (lf 1144031963700510806) (lf 548869) (lf 548869)) (node (lf 101716973625493) (lf 125356808634426) (lf 101716973625493) (lf 101716973625493)) (node (lf 8265118743802991411352) (lf 104466222252094) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3440955)) (node (node (lf 1215997189164187654) (lf 116556286296108) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 69823216672815) (lf 125358553464916) (lf 69823216672815) (lf 69823216672815)) (node (lf 892971) (lf 936849887898239032) (lf 892971) (lf 892971)) (lf 3416479)) (node (node (lf 87421577519247) (lf 963865985285799982) (lf 87421577519247) (lf 87421577519247)) (node (lf 14564270279) (lf 1135033558256975974) (lf 14564270279) (lf 14564270279)) (node (lf 111830139851395718072385586) (lf 972878680890736696) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 138547391594550)) (node (node (lf 3959775267) (lf 102262098051126) (lf 3959775267) (lf 3959775267)) (node (lf 8265082710607389065360) (lf 1022424879364341808) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 9445872513900345131196) (lf 139646903238776))) (node (node (node (lf 7158066364012550996100) (lf 126454441377894) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93696104703966975552176150) (lf 1135009369001230394) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 140752589619408) (lf 1153030365788028942) (lf 140752589619408) (lf 140752589619408)) (lf 3260743)) (node (node (lf 11879456911) (lf 1135033558256893996) (lf 11879456911) (lf 11879456911)) (node (lf 13356277955) (lf 1135023662652325972) (lf 13356277955) (lf 13356277955)) (node (lf 2056395) (lf 846773498109362214) (lf 2056395) (lf 2056395)) (lf 116558836834388)) (node (node (lf 8338730055520019054755) (lf 9371972905825460846638) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 124808529543248) (lf 1679437) (lf 1679437)) (node (lf 9224480056518695862450) (lf 8560226103384309628990) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1035940073541779532)) (node (node (lf 105015240155307) (lf 14227767350) (lf 105015240155307) (lf 105015240155307)) (node (lf 119311307530437) (lf 17181925564) (lf 119311307530437) (lf 119311307530437)) (lf 1153061709118554302) (lf 95668115259438))) (node (node (node (lf 1630343) (lf 95665565057068) (lf 1630343) (lf 1630343)) (node (lf 1414197357364863026) (lf 1026932872743518284) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 8707908163813707907236) (lf 103366442254392) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457381)) (node (node (lf 7748434236364146507923) (lf 1035923578652377134) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125908377247941) (lf 15302656100) (lf 125908377247941) (lf 125908377247941)) (node (lf 138554371768524) (lf 855787295105073200) (lf 138554371768524) (lf 138554371768524)) (lf 139647037456428)) (node (node (lf 88859811120682653817520134) (lf 918833287546896436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 124807858520134) (lf 1695823) (lf 1695823)) (lf 16443547829) (lf 1835143)) (node (node (lf 62125695688749) (lf 917558) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775721031) (lf 140754334580840) (lf 52232775721031) (lf 52232775721031)) (lf 3326217) (lf 116558836432950))) (node (node (node (lf 7379454317793767374980) (lf 12482723884) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 139100906021045) (lf 13825343566) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500755045) (lf 846773497035620374) (lf 66527500755045) (lf 66527500755045)) (lf 3539313)) (node (node (lf 963853893275631750) (lf 7896134300734210031662) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8486430125394151096454) (lf 16912449648) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718383) (lf 140749300285488) (lf 17114718383) (lf 17114718383)) (lf 954862085975212084)) (node (node (lf 7046897705) (lf 8486529193584326639668) (lf 7046897705) (lf 7046897705)) (node (lf 8781587041621250719886) (lf 124808529657936) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 66527500640313) (lf 125353386180708)) (node (node (lf 12550840499) (lf 112162668904506) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270018969750) (lf 127553684734056) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3359023) (lf 13691502668)))) (node (node (node (node (lf 286739) (lf 1294456) (lf 286739) (lf 286739)) (node (lf 9002857885867424759972) (lf 138550948364346) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008925627771322520) (lf 140750240186430) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3375425)) (node (node (lf 96217938927759) (lf 1144031961552699436) (lf 96217938927759) (lf 96217938927759)) (node (lf 140200551768223) (lf 138552693194836) (lf 140200551768223) (lf 140200551768223)) (node (lf 109412288176133264657432618) (lf 12617728094) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359103)) (node (node (lf 855771350710796430) (lf 126455514972206) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15638012101) (lf 138546787582064) (lf 15638012101) (lf 15638012101)) (node (lf 2007251) (lf 972881985733853246) (lf 2007251) (lf 2007251)) (lf 954865384510095418)) (node (node (lf 12550758563) (lf 927853678659469366) (lf 12550758563) (lf 12550758563)) (node (lf 1008921229187940496) (lf 140749300326448) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2089087) (lf 10603642924))) (node (node (node (lf 1155205) (lf 138549069316216) (lf 1155205) (lf 1155205)) (node (lf 66524279136309) (lf 116561923440716) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876195) (lf 101165405732920) (lf 1876195) (lf 1876195)) (lf 3244369)) (node (node (lf 14027202705) (lf 138546787581996) (lf 14027202705) (lf 14027202705)) (node (lf 14161600707) (lf 15034138710) (lf 14161600707) (lf 14161600707)) (node (lf 7584194661) (lf 972880884745830438) (lf 7584194661) (lf 7584194661)) (lf 95666437472300)) (node (node (lf 99517145063587) (lf 1135002771931398190) (lf 99517145063587) (lf 99517145063587)) (node (lf 114912724082829) (lf 17181925516) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121131093) (lf 1153035867104346182) (lf 8121131093) (lf 8121131093)) (lf 1026933973664432206)) (node (node (lf 131404458762415) (lf 1135023662652096566) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311307415701) (lf 1022431477910601798) (lf 119311307415701) (lf 119311307415701)) (lf 17249059068) (lf 11678236718))) (node (node (node (lf 1384583) (lf 12080021548) (lf 1384583) (lf 1384583)) (node (lf 105016045559979) (lf 1035940072535146572) (lf 105016045559979) (lf 105016045559979)) (node (lf 57731273252903) (lf 1044936278552674360) (lf 57731273252903) (lf 57731273252903)) (lf 3424615)) (node (node (lf 810731505810817156) (lf 1144009971319881774) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8412670172895966150788) (lf 16913268860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584211023) (lf 972880885416919088) (lf 7584211023) (lf 7584211023)) (lf 954858787440328750)) (node (node (lf 1035920284480454790) (lf 954862085102796852) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535523106831) (lf 17181728916) (lf 44535523106831) (lf 44535523106831)) (lf 8121147495) (lf 917511)) (node (node (lf 7583703085) (lf 15033303094) (lf 7583703085) (lf 7583703085)) (node (lf 52232641372183) (lf 101165003014200) (lf 52232641372183) (lf 52232641372183)) (lf 3227927) (lf 125354929586230))) (node (node (node (lf 13624254603) (lf 1144016568389681196) (lf 13624254603) (lf 13624254603)) (node (lf 16912982202) (lf 1035941172046774350) (lf 16912982202) (lf 16912982202)) (node (lf 66528037642341) (lf 7674674279463350894614) (lf 66528037642341) (lf 66528037642341)) (lf 3539315)) (node (node (lf 12416393367) (lf 927837188266770478) (lf 12416393367) (lf 12416393367)) (node (lf 4899528773) (lf 139654889193596) (lf 4899528773) (lf 4899528773)) (node (lf 13577312605488510992464) (lf 891816092660973624) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 98964972961844)) (node (node (lf 15637749927) (lf 1035926878395613236) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 1022408385884373028) (lf 1712209) (lf 1712209)) (lf 13872496542763149099064) (lf 1144039658604183652)) (node (node (lf 12550824083) (lf 1008919578711539770) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865737) (lf 103365905317936) (lf 66526426865737) (lf 66526426865737)) (lf 3522863) (lf 954876381304094798)))) (node (node (node (node (lf 1138823) (lf 126458870874214) (lf 1138823) (lf 1138823)) (node (lf 9002857885867424645268) (lf 1135030263882940474) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1024077) (lf 1044949472155336784) (lf 1024077) (lf 1024077)) (lf 3522881)) (node (node (lf 113811198697611) (lf 917548) (lf 113811198697611) (lf 113811198697611)) (node (lf 139650795946142) (lf 8486529211176512684116) (lf 139650795946142) (lf 139650795946142)) (node (lf 1941707) (lf 140751985131608) (lf 1941707) (lf 1941707)) (lf 3473791)) (node (node (lf 104464276177038) (lf 139649654702126) (lf 104464276177038) (lf 104464276177038)) (node (lf 1663051) (lf 15234924684) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 108864268386374) (lf 2023635) (lf 2023635)) (lf 102263507845178)) (node (node (lf 11068532859376786292772) (lf 112157702848566) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916739) (lf 1022425979412856888) (lf 14295916739) (lf 14295916739)) (lf 115457101795695841518534718) (lf 116558836432940))) (node (node (node (lf 1105927) (lf 837765192095219756) (lf 1105927) (lf 1105927)) (node (lf 101716906541208) (lf 126457528238156) (lf 101716906541208) (lf 101716906541208)) (node (lf 1876069) (lf 17181130900) (lf 1876069) (lf 1876069)) (lf 3227993)) (node (node (lf 10403094675) (lf 8412526041208705155118) (lf 10403094675) (lf 10403094675)) (node (lf 55531042086981) (lf 14362280022) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389501029) (lf 7010591507102250238000) (lf 8389501029) (lf 8389501029)) (lf 116557158711340)) (node (node (lf 1026913085091496068) (lf 9372080992216517935150) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130306155323533) (lf 124804099981326) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389566517) (lf 140753058463838) (lf 8389566517) (lf 8389566517)) (lf 116557158940756)) (node (node (lf 7010555477762724118670) (lf 1035945568885194806) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 972894631594852500) (lf 140752723689542) (lf 972894631594852500) (lf 972894631594852500)) (lf 17249042656) (lf 837768497341087796))) (node (node (node (lf 1384581) (lf 113254932594732) (lf 1384581) (lf 1384581)) (node (lf 103916399583387) (lf 954876378217087054) (lf 103916399583387) (lf 103916399583387)) (node (lf 131407277777095) (lf 17181409428) (lf 131407277777095) (lf 131407277777095)) (lf 3391851)) (node (node (lf 1237015) (lf 1008908582789791790) (lf 1237015) (lf 1237015)) (node (lf 98530627489893313900199942) (lf 15301804132) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927727) (lf 7231979457584931782704) (lf 7449927727) (lf 7449927727)) (lf 1026916381478387758)) (node (node (lf 2751782949) (lf 15033860148) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300615) (lf 1022435872735952918) (lf 114912858300615) (lf 114912858300615)) (lf 8523800663) (lf 16912539772)) (node (node (lf 97318457376912) (lf 1135033558256894006) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311441649815) (lf 114359142547536) (lf 119311441649815) (lf 119311441649815)) (lf 3227943) (lf 139648580960310))) (node (node (node (lf 11476885643) (lf 1135019264605519916) (lf 11476885643) (lf 11476885643)) (node (lf 4228341807) (lf 1135020364117508174) (lf 4228341807) (lf 4228341807)) (node (lf 128108541542600) (lf 972880883672088598) (lf 128108541542600) (lf 128108541542600)) (lf 3424633)) (node (node (lf 14564139161) (lf 116559910174766) (lf 14564139161) (lf 14564139161)) (node (lf 5436416069) (lf 126458870497382) (lf 5436416069) (lf 5436416069)) (node (lf 13577312605488242360368) (lf 140750106329144) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 116557158711350)) (node (node (lf 12416589993) (lf 1144013269855240244) (lf 12416589993) (lf 12416589993)) (node (lf 1513271052884082760) (lf 1022418281623388198) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 2072827) (lf 126451891093509)) (node (node (lf 1387172460663054386) (lf 116560715481146) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 123709622509781) (lf 1044931879969292336) (lf 123709622509781) (lf 123709622509781)) (lf 3473717) (lf 14228373588)))) (node (node (node (node (lf 1597579) (lf 1035953269224816740) (lf 1597579) (lf 1597579)) (node (lf 34638307680279) (lf 9371972912422530613306) (lf 34638307680279) (lf 34638307680279)) (node (lf 140752589619408) (lf 846777894545326094) (lf 140752589619408) (lf 140752589619408)) (lf 3260741)) (node (node (lf 7600842263877932630150) (lf 15033303084) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 466993) (lf 1035944470044786772) (lf 466993) (lf 466993)) (node (lf 1958091) (lf 846777896021721124) (lf 1958091) (lf 1958091)) (lf 126452897726469)) (node (node (lf 11476967587) (lf 8486529190285791756334) (lf 11476967587) (lf 11476967587)) (node (lf 13758980235) (lf 124806918930488) (lf 13758980235) (lf 13758980235)) (node (lf 2056371) (lf 118759873036376) (lf 2056371) (lf 2056371)) (lf 954875280114745420)) (node (node (lf 1433647) (lf 1035941170838618166) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 140749837197368) (lf 1744981) (lf 1744981)) (lf 140204310388927) (lf 10604118060))) (node (node (node (lf 581639) (lf 11677319212) (lf 581639) (lf 581639)) (node (lf 12416516248) (lf 139651667968076) (lf 12416516248) (lf 12416516248)) (node (lf 128108474179749) (lf 103365905383472) (lf 128108474179749) (lf 128108474179749)) (lf 3162463)) (node (node (lf 12013723795) (lf 927837185984872494) (lf 12013723795) (lf 12013723795)) (node (lf 117111747289283) (lf 9371972927815693402198) (lf 117111747289283) (lf 117111747289283)) (node (lf 7315497005) (lf 7969822198936891752496) (lf 7315497005) (lf 7315497005)) (lf 8926396460)) (node (node (lf 1368103) (lf 1144013269854765108) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 124806382125104) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16980549861) (lf 123159664713814)) (node (node (lf 8781505959783715618958) (lf 1144031961552699446) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098997070629994644) (lf 124809066037336) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3178761) (lf 1144013272002838580))) (node (node (node (lf 1646737) (lf 139646432886828) (lf 1646737) (lf 1646737)) (node (lf 9224227824150620029082) (lf 963883578008715342) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076870068535266394278) (lf 140751448211536) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408241)) (node (node (lf 118208171548823) (lf 112161863598126) (lf 118208171548823) (lf 118208171548823)) (node (lf 118211393151171) (lf 15436021862) (lf 118211393151171) (lf 118211393151171)) (node (lf 17114718439) (lf 1153025970023153712) (lf 17114718439) (lf 17114718439)) (lf 1135002772535476270)) (node (node (lf 3288670245) (lf 12080578612) (lf 3288670245) (lf 3288670245)) (node (lf 131405666967695) (lf 124806382174256) (lf 131405666967695) (lf 131405666967695)) (lf 7986667575) (lf 126458870685798)) (node (node (lf 3959857203) (lf 138546787582006) (lf 3959857203) (lf 3959857203)) (node (lf 1108004270019068102) (lf 96767359156272) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3391789) (lf 1026922980225876026))) (node (node (node (lf 918813498284261508) (lf 113257751363628) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8523341871) (lf 963886876006727764) (lf 8523341871) (lf 8523341871)) (node (lf 128108407095464) (lf 828759098794639408) (lf 128108407095464) (lf 128108407095464)) (lf 3187075)) (node (node (lf 102265185853586) (lf 9298113871936450363438) (lf 102265185853586) (lf 102265185853586)) (node (lf 7047094345) (lf 1144039658134306916) (lf 7047094345) (lf 7047094345)) (node (lf 958515) (lf 1153025970560024632) (lf 958515) (lf 958515)) (lf 126452763508790)) (node (node (lf 1400875) (lf 927843783054671926) (lf 1400875) (lf 1400875)) (node (lf 123709085573265) (lf 1044959919260631078) (lf 123709085573265) (lf 123709085573265)) (lf 1711436586065756268) (lf 138547391594608)) (node (node (lf 103915996995733) (lf 963872582892437562) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709622509721) (lf 882806691430170680) (lf 123709622509721) (lf 123709622509721)) (lf 3424567) (lf 14362591318))))) (node (node (node (node (node (lf 155659) (lf 1835166) (lf 155659) (lf 155659)) (node (lf 134702591025301) (lf 126456320278586) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008925627905638552) (lf 114361826902096) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3473723)) (node (node (lf 1216014781350232070) (lf 14362001452) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 105015911243935) (lf 126458065109076) (lf 105015911243935) (lf 105015911243935)) (node (lf 909411) (lf 140749837647928) (lf 909411) (lf 909411)) (lf 3441021)) (node (node (lf 105014032031895) (lf 9298122879135705120814) (lf 105014032031895) (lf 105014032031895)) (node (lf 15638012103) (lf 1144040757645934694) (lf 15638012103) (lf 15638012103)) (node (lf 2023669) (lf 140749837156408) (lf 2023669) (lf 2023669)) (lf 138546787041287)) (node (node (lf 11745452195) (lf 102262634922038) (lf 11745452195) (lf 11745452195)) (node (lf 941365585509941392) (lf 1022425978875985968) (lf 941365585509941392) (lf 941365585509941392)) (lf 1153060609606975676) (lf 1144052852743716988))) (node (node (node (lf 1089541) (lf 1135033560538775654) (lf 1089541) (lf 1089541)) (node (lf 93696104730989123407757334) (lf 1144016568390189114) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 140752589619408) (lf 1153035863346249742) (lf 140752589619408) (lf 140752589619408)) (lf 3342663)) (node (node (lf 14026940559) (lf 1144040757645852716) (lf 14026940559) (lf 14026940559)) (node (lf 13624713411) (lf 1135023662652391508) (lf 13624713411) (lf 13624713411)) (node (lf 1663147) (lf 1153018272770555942) (lf 1663147) (lf 1663147)) (lf 1294469)) (node (node (lf 1351717) (lf 1035923579323858990) (lf 1351717) (lf 1351717)) (node (lf 5436448843) (lf 124809066414168) (lf 5436448843) (lf 5436448843)) (node (lf 2007157) (lf 140750239809598) (lf 2007157) (lf 2007157)) (lf 112159246712908)) (node (node (lf 97318524510351) (lf 123159530078262) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311307530389) (lf 1044959920871243838) (lf 119311307530389) (lf 119311307530389)) (lf 1148555360443678910) (lf 918829992099020846))) (node (node (node (lf 1188989886728814596) (lf 1135002771930857516) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 1414197357364863018) (lf 1026932873280389196) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 9003056068993060733092) (lf 855785094202769464) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3539301)) (node (node (lf 117108257235091) (lf 95665028251694) (lf 117108257235091) (lf 117108257235091)) (node (lf 7822338331541218279556) (lf 15436873830) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1957999) (lf 882808892869345328) (lf 1957999) (lf 1957999)) (lf 810743599364210734)) (node (node (lf 127005338427555) (lf 113261777895476) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535523139655) (lf 124808529608784) (lf 44535523139655) (lf 44535523139655)) (lf 16443416757) (lf 15301910628)) (node (node (lf 3288719401) (lf 983094) (lf 3288719401) (lf 3288719401)) (node (lf 52232775720983) (lf 81373391061006) (lf 52232775720983) (lf 52232775720983)) (lf 3162383) (lf 117658348077110))) (node (node (node (lf 9597722763) (lf 123157785034796) (lf 9597722763) (lf 9597722763)) (node (lf 12685099188) (lf 13825409102) (lf 12685099188) (lf 12685099188)) (node (lf 66528037642343) (lf 1153018271696814102) (lf 66528037642343) (lf 66528037642343)) (lf 3359091)) (node (node (lf 963857191877664902) (lf 113261375242286) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8486466154191170060422) (lf 17046683760) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040714415) (lf 1153049059767681072) (lf 16040714415) (lf 16040714415)) (lf 12080685108)) (node (node (lf 11342766245) (lf 1026919678603984948) (lf 11342766245) (lf 11342766245)) (node (lf 1071971074416656526) (lf 124809066528856) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 13872496543863466164312) (lf 125352379449349)) (node (node (lf 12148170915) (lf 1008918479199895610) (lf 12148170915) (lf 12148170915)) (node (lf 1108003719927611542) (lf 17181130892) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3408175) (lf 123158993813580)))) (node (node (node (node (lf 1138821) (lf 16912728188) (lf 1138821) (lf 1138821)) (node (lf 9002857885867424759956) (lf 139650460008506) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389304397) (lf 1044942875085570116) (lf 8389304397) (lf 8389304397)) (lf 3408193)) (node (node (lf 113810124972175) (lf 1835052) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015844126878) (lf 139652204838996) (lf 105015844126878) (lf 105015844126878)) (node (lf 1958125) (lf 127555966550120) (lf 1958125) (lf 1958125)) (lf 3383707)) (node (node (lf 87421510402190) (lf 11677859886) (lf 87421510402190) (lf 87421510402190)) (node (lf 14564335817) (lf 139646433427568) (lf 14564335817) (lf 14564335817)) (node (lf 2007219) (lf 140750240579646) (lf 2007219) (lf 2007219)) (lf 12483338298)) (node (node (lf 12550758539) (lf 13690830902) (lf 12550758539) (lf 12550758539)) (node (lf 5839167571) (lf 124807187726392) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902529118) (lf 102265185058860))) (node (node (node (lf 1220741) (lf 139648580960376) (lf 1220741) (lf 1220741)) (node (lf 8120639543) (lf 117661435084876) (lf 8120639543) (lf 8120639543)) (node (lf 1892579) (lf 12617728148) (lf 1892579) (lf 1892579)) (lf 3260753)) (node (node (lf 936845489248256140) (lf 139646433427500) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 14161633475) (lf 125358687682646) (lf 14161633475) (lf 14161633475)) (node (lf 8389533805) (lf 140750106181670) (lf 8389533805) (lf 8389533805)) (lf 98964972404780)) (node (node (lf 125906229436579) (lf 1144009971320356910) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713566560397) (lf 124804905680910) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121131061) (lf 140750776680518) (lf 8121131061) (lf 8121131061)) (lf 14228168788)) (node (node (lf 105015105904807) (lf 1144030862041055286) (lf 105015105904807) (lf 105015105904807)) (node (lf 134704738771093) (lf 1022435875957178438) (lf 134704738771093) (lf 134704738771093)) (lf 141304291885280) (lf 123156980547630))) (node (node (node (lf 1646727) (lf 98964099989548) (lf 1646727) (lf 1646727)) (node (lf 105016045559963) (lf 9298194953222417596492) (lf 105016045559963) (lf 105016045559963)) (node (lf 108203214782563847118798918) (lf 140749837598776) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457383)) (node (node (lf 954846693886673028) (lf 7600896323561772761134) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1630279) (lf 17047486590) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 103365904941104) (lf 7584210991) (lf 7584210991)) (lf 963865983540641797)) (node (node (lf 1035923583082487942) (lf 9371900851529957670964) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 52232238784527) (lf 124804905746454) (lf 52232238784527) (lf 52232238784527)) (lf 8121147479) (lf 1106032)) (node (node (lf 7583703081) (lf 138553498501174) (lf 7583703081) (lf 7583703081)) (node (lf 119311441748167) (lf 12617678988) (lf 119311441748167) (lf 119311441748167)) (lf 3277079) (lf 126454441230390))) (node (node (node (lf 10403045515) (lf 13690830892) (lf 10403045515) (lf 10403045515)) (node (lf 16912982196) (lf 9298194954321929224270) (lf 16912982196) (lf 16912982196)) (node (lf 66527500738601) (lf 7969822184643240591382) (lf 66527500738601) (lf 66527500738601)) (lf 3252619)) (node (node (lf 14563877015) (lf 927837188803641390) (lf 14563877015) (lf 14563877015)) (node (lf 5436416071) (lf 1035953273654001764) (lf 5436416071) (lf 5436416071)) (node (lf 13577312605488510992432) (lf 936852088934760504) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 1135006071070359604)) (node (node (lf 11879653541) (lf 9298194940028278063156) (lf 11879653541) (lf 11879653541)) (node (lf 62127843434573) (lf 1022418281489170468) (lf 62127843434573) (lf 62127843434573)) (lf 1024123) (lf 1144039658738401380)) (node (node (lf 837768498751226002) (lf 927843785873408058) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1549287205854937160) (lf 855780695619387440) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3375413) (lf 13825720398)))) (node (node (node (node (lf 1204359) (lf 15033679984) (lf 1204359) (lf 1204359)) (node (lf 34638441930791) (lf 1144037463137697850) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825364418639) (lf 140751448146000) (lf 69825364418639) (lf 69825364418639)) (lf 3547567)) (node (node (lf 113811198828687) (lf 983084) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228325425) (lf 1026937270790029396) (lf 4228325425) (lf 4228325425)) (node (lf 1941675) (lf 17181130846) (lf 1941675) (lf 1941675)) (lf 3539327)) (node (node (lf 855771350710796430) (lf 1035951071275302958) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5302231115) (lf 15234973836) (lf 5302231115) (lf 5302231115)) (node (lf 2023603) (lf 1044943977818423366) (lf 2023603) (lf 2023603)) (lf 1135009369605242938)) (node (node (lf 1351139265060642858) (lf 963883575726948406) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 14295916691) (lf 972878681226281016) (lf 14295916691) (lf 14295916691)) (lf 141304358953199) (lf 1294380))) (node (node (node (lf 122887) (lf 918829986595848236) (lf 122887) (lf 122887)) (node (lf 12416614568) (lf 13691125836) (lf 12416614568) (lf 12416614568)) (node (lf 57731139018789) (lf 103365100077092) (lf 57731139018789) (lf 57731139018789)) (lf 3277145)) (node (node (lf 12013707411) (lf 810743598491795502) (lf 12013707411) (lf 12013707411)) (node (lf 97926090784102505085681668) (lf 138552827412566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693613) (lf 7231952435987167510576) (lf 7315693613) (lf 7315693613)) (lf 1089580)) (node (node (lf 8412526037914533249156) (lf 12080037940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130305886822541) (lf 1044959917650018318) (lf 130305886822541) (lf 130305886822541)) (lf 7852564565) (lf 116557159006292)) (node (node (lf 8781505959783715651750) (lf 117655261069366) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098997070630109332) (lf 1022435876628267088) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3416479) (lf 918833290633904180))) (node (node (node (lf 1646725) (lf 116553870131244) (lf 1646725) (lf 1646725)) (node (lf 105015911276699) (lf 117661569302606) (lf 105015911276699) (lf 105015911276699)) (node (lf 135805324288167) (lf 936853186030469182) (lf 135805324288167) (lf 135805324288167)) (lf 3457387)) (node (node (lf 1252030384766599174) (lf 837765195719196718) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 98531217785703672605851654) (lf 138553766936676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735119) (lf 7674701315354766327856) (lf 8523735119) (lf 8523735119)) (lf 1035923580733145134)) (node (node (lf 3288670247) (lf 125356405981236) (lf 3288670247) (lf 3288670247)) (node (lf 114912858300559) (lf 124804636852246) (lf 114912858300559) (lf 114912858300559)) (lf 8523800631) (lf 17046741118)) (node (node (lf 11879645328) (lf 1144040757645852726) (lf 11879645328) (lf 11879645328)) (node (lf 135804250415255) (lf 9933258846) (lf 135804250415255) (lf 135804250415255)) (lf 3260711) (lf 918836589168787514))) (node (node (node (lf 13624369291) (lf 13825065004) (lf 13624369291) (lf 13624369291)) (node (lf 8523341883) (lf 1144027563506466894) (lf 8523341883) (lf 8523341883)) (node (lf 128108541542568) (lf 103364160110614) (lf 128108541542568) (lf 128108541542568)) (lf 3449251)) (node (node (lf 102815008776339) (lf 1008922876441165870) (lf 102815008776339) (lf 102815008776339)) (node (lf 5973286981) (lf 9298194966416557129828) (lf 5973286981) (lf 5973286981)) (node (lf 13577312604388730732592) (lf 7674701319752812838968) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 117653515976709)) (node (node (lf 15637815465) (lf 1135006070466347060) (lf 15637815465) (lf 15637815465)) (node (lf 123709085573325) (lf 1022421580158320678) (lf 123709085573325) (lf 123709085573325)) (lf 2089211) (lf 126452897874022)) (node (node (lf 1387172460663054372) (lf 9298113878533520130106) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 119311441764553) (lf 140749300662320) (lf 119311441764553) (lf 119311441764553)) (lf 3522869) (lf 116558836662356)))) (node (node (node (node (lf 1335443) (lf 125354929750116) (lf 1335443) (lf 1335443)) (node (lf 34638307581975) (lf 9298194943326812946490) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101264080) (lf 972880883135217678) (lf 15101264080) (lf 15101264080)) (lf 3342661)) (node (node (lf 7600842271574581174406) (lf 1144039658134208556) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 175926021652528) (lf 1035944470581657684) (lf 175926021652528) (lf 175926021652528)) (node (lf 1958059) (lf 1153022670682914852) (lf 1958059) (lf 1958059)) (lf 9060614149)) (node (node (lf 12013838499) (lf 1026916380069101614) (lf 12013838499) (lf 12013838499)) (node (lf 13893198019) (lf 15235252364) (lf 13893198019) (lf 13893198019)) (node (lf 1859795) (lf 140751985410136) (lf 1859795) (lf 1859795)) (lf 13691297868)) (node (node (lf 26941189316623) (lf 113257214492726) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973385299) (lf 140752723574840) (lf 5973385299) (lf 5973385299)) (lf 1153061709118619886) (lf 10604183596))) (node (node (node (lf 1171591) (lf 123156979630124) (lf 1171591) (lf 1171591)) (node (lf 101716906541208) (lf 123158993436748) (lf 101716906541208) (lf 101716906541208)) (node (lf 130307497435301) (lf 855780696156258352) (lf 130307497435301) (lf 130307497435301)) (lf 3318163)) (node (node (lf 14161207443) (lf 954858784151748654) (lf 14161207443) (lf 14161207443)) (node (lf 125907840311491) (lf 1135024762163953750) (lf 125907840311491) (lf 125907840311491)) (node (lf 16980484325) (lf 828759094768107568) (lf 16980484325) (lf 16980484325)) (lf 8926461996)) (node (node (lf 56628540203047) (lf 8412553066105004310580) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062963875027697804) (lf 124806918996024) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16980549845) (lf 1026938371710943318)) (node (node (lf 8781505959233624260750) (lf 1835062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 1044959922616074328) (lf 1761367) (lf 1761367)) (lf 3227913) (lf 102265185058870))) (node (node (node (lf 1384601) (lf 927843783054671916) (lf 1384601) (lf 1384601)) (node (lf 9224227824150619963546) (lf 15034073166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076870067985174806694) (lf 140753058824296) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441009)) (node (node (lf 118208171532435) (lf 1008918478394589230) (lf 118208171532435) (lf 118208171532435)) (node (lf 127008023044291) (lf 138553901154406) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911055) (lf 1153029268558086192) (lf 16040911055) (lf 16040911055)) (lf 1144009971790233646)) (node (node (lf 3825541157) (lf 138550545711156) (lf 3825541157) (lf 3825541157)) (node (lf 113813078204559) (lf 124806919045176) (lf 113813078204559) (lf 113813078204559)) (lf 17114783975) (lf 15033475192)) (node (node (lf 3959873587) (lf 139646433427510) (lf 3959873587) (lf 3959873587)) (node (lf 972895731106496662) (lf 101165405667384) (lf 972895731106496662) (lf 972895731106496662)) (lf 3440941) (lf 102265185501242))) (node (node (node (lf 112159649513604) (lf 1135020364117164076) (lf 112159649513604) (lf 112159649513604)) (node (lf 34638576148527) (lf 963886876543598676) (lf 34638576148527) (lf 34638576148527)) (node (lf 909421) (lf 103365905432624) (lf 909421) (lf 909421)) (lf 3219847)) (node (node (lf 102265185853578) (lf 117659421818926) (lf 102265185853578) (lf 102265185853578)) (node (lf 7047159881) (lf 1135032458745413732) (lf 7047159881) (lf 7047159881)) (node (lf 974947) (lf 7969885253729721565240) (lf 974947) (lf 974947)) (lf 8926396470)) (node (node (lf 3154485291) (lf 963872580610506806) (lf 3154485291) (lf 3154485291)) (node (lf 123709085556937) (lf 1022418282294476848) (lf 123709085556937) (lf 123709085556937)) (lf 141304224719037) (lf 139646903238768)) (node (node (lf 99517816152213) (lf 9298122885732774887482) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622493385) (lf 936849886958714936) (lf 123709622493385) (lf 123709622493385)) (lf 3473719) (lf 123159664902230))))))
set_option maxRecDepth 524288 in
private def p23826 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15dc3414d7d808635f271cc0a900f534de2ba8d369b6710b46d94215808a08526c7c4e71b1d03a602080e89b3f15d46cf4da189ae36826bcc5791af135ce0b38d729abf00bc6af4d63805e358a71bc06900f505260218148829b010c0a6415180860542173c04505cd0b9602282e485c7011417142e9808a0ba22d1c5770b4516962bb85a48b3f15dc2cf45a78aee169a0a7c043029d04d6018813484c715e413145878aea161a03fc02d00fd04962198124856310c415840d1805e0342067c02f019d033601780cc813b00fc04e40a1807e028222fc42f08bd038e02080e281cb010407240e78082039a04fc03f013d026601f8098813700fc04d407d805a01f2040c02d0101038602080e081a700bc0694443885a110a223c42d088d1176217845c88b710bc22d4133806204ca09dc031027504de0188136827300c409c42c980660b22163c033058d0b3601982cc859700cc165425b8af2096a12ec57904b9097e2bc825e84c315e41304d498ade3522222c42d0889112621684488b1315d42c445858aea16122c1c5750b0538962b78e248297010c0a54d6f806635ba71ac09900e201ce03984a89c6738cc0e481cd108d38ce49681c3115138c6251818f031a1494717c39907360092716c4a3094201e46d14ca5994a32cc10d8c649c5733d414e8cd286ab0d5415582e49c5300fc02181b89c4f12dc09481949c4b15c45764e1f808a0f7a6fbc01d064237da51dce1f1475388e18c83669c43005400b80fa9c3f1044546468d885613542ad813f08a118062b7868c8b7716ec3004e1d8a6212d42bec56f0af9178633185e09c37060c1244d7f827e383a6a2c1831a891a362be8d7f0d1918a633186289c331a2c30a829e9b7315bc6dc857c9c2f0f3c2924e118252384270ac1ef0a4919160f986450cc617d2709c1810491384629c8429096e070c0bf843b032a190c33b85de9c1f076c11582209c1b068c705c5eb0c0d38260aa8b7c9c0f0e243064e058cc619122dfc66f0b7e011a701c6430cee1a1a700c0ed00c937fe1ea81149bfb18cc2e5c67d0b9519a634286690a0937ee52f8417155937e607780e09bef0b9c1b545fd8cee17f2335c6770cd614122f8c6850be1171e33e85c69beb2adc20b8a689be7193c303475b8eb21d6c0324df187e6170602385c10c6d18d631a866f0c5934ee01f81be8edf1db43b78064877b34ec14f40ff81ea019207ec0ff003203f21dac3b50a1a0ef26f7c2ad054a0eca6f6c061071537ae0f681eb1b6136d62bb84e51b6916862bb855f09ba16826c1c5730502164a695c5751b05328e69584371945182630b86089bd317fc327c6630c9d361e2b982811b0d379e0e181a28d1b1a3430085918ae2164428082429bcb0e2434042498ae609226f1c06303ad114e21584529bc30b4c2274ddf88ee37760ba823e9bb70c6419c4dd98b82011a6ebc17308f5371e1fa8dc69bab15e414485a48b7716ec2ed46578996163a246c65709191a0e2b0859e8b6f16dc3414dd386de13ca6e8c1890951373e0f581ed1b6212a26e6c57903120a2427285a70a2e098a6e5c09706cd372616283389b8f0e4c1f04dc58a1e148c1db4dc38af2062414484e504b6145c2d34dc18d061a1430745938aae164a074c0bb01d1101e29f83b68807100c03084069b7f0e541cb802483a715e414585a683a3074c02d81d087cb020c1b343df87ca14541ef4dbd89b215c42ab82850b2136ee190831f004936e62f685538ae2154c26885909b6f10bc26f82e10ac6117a6dac2890b4136ce0b681670885052e21784330295194e2dd86530919195624681a10caa1a142f34db1863a0c6c0124daf804203ea6d6c525055f01dc15780c3004936ae0d481d49b5307342774da788c611426d2c64d0d25368e2188433004936862aa84170b1d367e26185889b3b0db41b34d9b8d061a1432e4d999a72196a2f2c4b31b1613bc2f2868f0cb5365e2658d958ae216426c9c4c109513646216853d097e110a6c7c09703120a1c0dd4d8d831206ea2f6cd7f0d1916e62dc85ec8bd317a4326c6770c99362e0bf81c5034108e611c848c88a70b4c2294d89815207526c3c1df0485163e2b8858e9b0b0db42764d838a7e160a6c0c183039206826bfc68f0d0117ae33185ea9afb0524270814c8b8319642e04215854a0b92105c20b0a1e08526bdc0b9016e14926bcc1e504b535de28b852307b935d601780f100c911662178459095135ce08d81349ae30114155831905c535be2168431059135b61808303067135ae07a83131ac935a626f8d67863212a26b2c04302d601926b1c0b50199358614784e50525357e05a80f10199357621785770abe14926adc31108f501ee016807a9aaf010c6ab4d5982ce010c08d814c9aaf053400980648c4319f43104d5586fe01926a9c31100c9354634085bb0c02199c121848b0a09120624084850a0a090c33586770c09353e273836a87131a3c3004383870601741c4421383ca084a220c42d088118562dc86149a9b0afc0124d4b885a0b142244d498a6a12ec2be4d478d22180e34286029a8b0774121458b8aea162a6a1c30d08f508e63428654846f08e402f82369a8314a425c857c8493077c1244d3f8a5e08c42b54d3d8386136413e829f0b2234ee3068d398d1e1a3269bc53f0b1511de02c805f03ad11d623a806308ed) (q (ReplayFast.packedGroup 6 0x16dc2be4f9788da159a6b4c42f1ad13e5630486971b29352e2a18d4a9f2709ec6ca4f918ace39842274f8f8be219ca7c6cd950912090a7c5c5f303e93e266d48f878ad23e16321865e9f0707340ca4da9896636a27c0c17302753dfe11782731c26381e703829e9efb073414f4f7b8302090a7bcc4611b153dde2d48d2a9ebb132c2a5846d1eba36527bac3771bb5397634a86931c0a190c21d8569024e39727b9c51704193d867b086949ee308241da4f6f895e15f429489109edb0794109820d01e2033a320c6410cb93bfe77f86929ed711b421d8f650ad13da61c9840a9ecf11b421c4f658c8219ca73dce7b0cf13d8e2f186649ec319442774f5f858a0eea759c5791d653d766cc84ec9daf0e0c1c680a706d5036e00f801901b63ba26b8c2e705c635c476b4f5b817e02f42924f5980ce028c03d4f5789c206da1a1c48f093a0cf219dc343092a0cea7aac1eb031a09826b3c2cb058e13046b34f53892e129c19f4f518a8a11221b4c2a3056d0d8e1b183689e4f13742d3498b84fa09d413c898a8ba33c9c2e84f499e9211ea7a7c0ad07193d36055838a9e97018c7a4c05f08153b2602f8ec8801b035c00681409e8f05d423b823c9c47138c7114f458a0e14541db4f438392073441e4f4189ca0a342d24f3f891e127419f4f3d9bc220f279dc31308f53ce607a823c9e6f018c02d838a9e6b02ec6fc42f385e616fa799c4af0a6a15f2798c5410b150cd6196833509513cbe19a838687570e941d585249e5b016c23d4f2b818201a4794c25302013c9e2e981429e4b03042924f2383fe0332790c16702913c7e21e847c9e3b0d6c1744f1b875a033a78cc3d501c93c5e02d84789e2b02d40674f1380d201f2788c07501f53c3e170847a9e1b0e2c785c05908153c2603380a30135164669c83890b2113fe27f85031e0f3654782cd4704853c0e0b881349e03076c11581f29dff190c2b4494d8a6e14e4295894c9dfb0e3c5464efb8a8e36fc1dc4ef98b8a19c2701ce0308713bde0788203047d3bd617d8bba9de706ac14a4b7b975e2dec2268bbe9de30184031823c9dcb016c7724eef80b6016411f4eed871e2a3a775c54d0a5215a433c86730c9e16dc227847f0af9253e4a789790a762aa24a7c52d0a5e253a774ce2f07c13b9e06280249dcb016411e4ee38306068a770c061047919be180866e9dbf190c3494edd803a01ea76dc38f0cd13b6607980d29daf137c2544ed580d203ea769c06f01f53b4605180809d9f14ec1158ecd83b607d2765c1611bb109160ee82449d9301640ea4ec78312098a762ce3104b53b0e11581db04453b0624f82629d7f151c2924ebd89be158c170845a9d770c4c23e4eb9825214e421d45858a82161275bc12903e53ad627282890b4d3ace0f28e311af13ac6117856a9d5f094c2924ead8a8a1102755c4bb0329038607580e09d5304fc0d04de98ab604fc3468de904413a9e0f2825c9d4b063c12f4ea388c21172750c6430ad53a7e031805f08193a760ef824481cf03bc073414f82d6053a74dc46108853a661db83b50a860b2274bc1c3053d3a561c983b69d2701641c64e9183ca083a747c24f01f93a362b085a69d1701642064e898302091a743c6430c093a160f285249d0706340c78dbe9d0301ac03d4e7f8abe13742cf4e7d897615f273dce05087107be00d81ee9cf30fa42b34e778bda15f208fc11f026539d626284a89ce70a941714e718afa37941224e6f89ba157c182831308b539b626e855f08be116c735c16d08f939a61c983b29ccf05b40a44e65856e182c0234e638cc2159c730c62f0ce1397e0c481be9cbb08a41064e43897e390a72dc06f013139662db86729caf14ac23285689cab05e423d4e53837606f40c3814c9ca303c40664e4f8312096a726c42d058a0ee4725cd7b019939261bb84229c8f0b141d94e458a861102721c53d08813906162839307ea150c1d94e3f86ee38f618c8dc98982372271dc06f013538d61bb831906c137de0b681b69bc313943414d8b8982150c16284409a8b12fc6954d3d89861612347c4e30d051a1626185828cff130c19f467d8a7a12fc2c1467782ee11ea33ac4e30b3d0d8e24e83628cdf0a94173466d87d6159a333c03f1c69179600a8df6890707142f2448189061202331c5711a7919862ac8de08cb315cc6a24649899e362a2c9c5710b25091e2b98246887310a421c444f8856113a095c02902550ae601582b8856f00ac15b40d98072036206bc03901ad021601b8084811300dc0444087806e021a045c0370115050e01d8142828b00ec0a241418076050215dc02b05750b5e01e82d685ab00f416a42d9807a0b62228c42b08a1177634285dc8c831a1432045c58d1e1712317c68f0c9117e634785f88c3b196430e45d78cb2175a312c6590c5d186e32c86248c2f19bc30d45d58cde17522e6c66f0b9917de30b85f68bc7185c2f1448d8cc61232328c6630cc1190e33b86748be719dc2f9461f8cee190a305c60b0c3d18fe30586508c77182c31d46318c1618c2313c60b0c4d176631f85d88c3319fc30c463d8cfa18f22e9c67d0ba5141633685048b8b199c28240478b8a011a2e1c5c3008d16f62de80469b4f13242158da6848715cc12142458ae609126a0c56f1a8116562b88594887710a421d4355808a0d526fcc0411bf137562728dd48d07) (ReplayFast.packedGroup 6 0x922852c46d21013d262678f48a103154484050a3806201540178053047a082a6aac3811aa942862368eff1f8d427e7f8817908f93d8626584ad1f8e11b47b0509d899607346f64e27838605fc7134ce9845609cc674509b8afa1a041c482770aae09242448e76a1330c1c171509789aa118c7a450958036007c07d4f879f0e13ba849c4b70a7211b48418f651d71424676f8fc6a11f178c3454e779cee36527bdc1dd1ef52a562368a94a10708b42a885689d8b15e47624e4d8a863932832c4af210541460bb90648c3b0bdc30e4e6585da39925d4c04d1751001601e80049e1f0c1c7874e318af238c27cac5571f29413625790509e9312bc82640db80a6036a070c0b301c13cee0bc8f3a89ff0c4c7a44487890e13fa241c4cf090542160ef90849ccf13747334fab89963eaa835c2ff20d53cbe0558f2e9caf153472b507981de41e2824c26520913bee0648efa9e3703cc78d4f1f82e63c7a7dac30d1f6942362b08eb49ecf12b47b3466189a61982845c16f026941c605190709fdf02947f74fbd86023ef27f9c0a31fe53c9e2af8f26a113130c69b4e73860239ca1aac30306a9085618082149ae700c46b9508789ce025c0df4f9585023e546c3508583020a041214e678abe399a32cc1c90cb141660e48e191e6507a60f49058a10739dc7d55081845e15a232cc2751c0e196283fc47f090a3c1a83ec313081903fe0ba80fea0f705bc0eb507987ae0392103c0f101a6081c80f503b858e40ec16550778156020283ac543088d41ce18784088763130c2c543a987520ec4292507180ce3c2427380989d5b007c072408982663ab409a400b80160222837c49506cd41b681a80cea0d715941f95069815238da833c49f094e0daa832cf4f1a9611f2634c29d18d1048e0918190a0c703cc2065061814e02726a9c1771aa5417e03b80750951417603b8322a06f02ac81b505b9b66053282cc1e700493c8605683868237046c7905057814e0e1230ec61d056d3a162bc8e84a0ab08c470e8e591cad414e0f381e91b7541460e68e7d209f366c279504d839213ba825c431085e147c28983dd1e170c0c17241bd80ba3c2a0dac1bd093e06d20d1c4cf03453f2625f8fc8a09335e42a09047892e162a822c431085a0b2a821ca832083104c5664e638ab20fac731503f80f60cea80bcd391b41326e0948c9a9e4b0b8c80b82e68187030c792503d88ea352e2608d4aa07713042215039860a019281bc33300f908d607a82349df7006400b8011003e3bea81ac01900f5187630e83eea0670a9418082c6a0630c2c202502f8ac2401a816c49506d540ae18282e2a05302ec072502781660392812c4e30b490bce01e82f2a047004400b8064a043003c00a8064a03f35ec067501d85de0d2c1b8501b80b2017420583930819406615382c89ccb00f41518e64a02f137c22e501584063942809c0c3020140461018d5ea01f01ac03684a89f6b10f41644087869e021a0b3c1671f693c6e05a8f1aa01b14fc2c3500b87260f9a804c30f08360e32311c2ed05460b5415b86190c45401e27185a69ff70d8c18c83611e7e139c7fd465984ea1962802c28d0291400e294857c8b2309dc0c085909bdb155c13d822b077a365251dca3b08261054516419b80b237b20c9c193090a066a78fc30d1e3d3b2e014803905fe3b2a800c01d01393ffe0bc81710885186e02c805d0811001630d8dd9000a0b527f7c071034e02726a9c0ad1aa52fe65fc8299180938261e48b5897570a1c07d4ba9807e01240df81d4952b119c54a4a51885e2ea47f782b514a229362318a4c975311b42328a4b056a2a724b2c42d085e25944b4846712cd2dc65d48bab05ea2eea5b6cb6d1c122dc27fec0a31ff7019c04c4b81971e0a745c0497181d602cc067496d92e225b2770c42f085a05e4770847896db05840ad8b6c97530bf417c8ba89ff30054024807c9fef08147e84ff582ea08f27f9c06701392df67f98b8b02ae2df27f9c16302b62dca7f8c0611fe13d762568f5c9fe3018c11f4fef885a10bc5518a999532118c54f4dfd81b237f41f74fed816a03424b8c46312e13fae31b83f29fd3358c0258f0c9fcf2d2c0178fda9f8303ac7e04939845e24e27e8c42d08663f42578caf11fce2bba578c46508ce2bc27f3c46d15e93f9601e803916a13f8e289851f07c13f8604783669fbf10bc219814c9fbb10b42178474930f08ac4c34fcd92ba08ac4e34f0d805e3f32305c30f1e190aee023860b05753f6e7e78b691696012c6b14fd997360a745c54fd796de10dc5c94fd5962e3eb458a4fd3829a06da2e9c5d30b793f460b8813696af2ec45de83c916ad08d60bc82349f9f2da45a58b291f9b02d40348da29f9702b41c54fc98a7a162a7e3c4cb0a9636527e2c5c107dd3f0e247849703753c660778f189f8302cc0664fbf872e03927dec2a50595187630e86369f7703941ecc3d907b614927dcc16b02993ede05980eb01c93ed608d81329f6714fc3424fb183d6063412d4e6788be399c22d4faf889205cc2204fad81e6358a7b3c52b1ecd3a8675086929f57155c6ca4fa982e204ea798c2651e613e9e21785631d7d161613285849d7f0e4c75f4fa59cee163a330c42b0cc13e8e27181d29f4339f46cd8da89cc7133421584671cc53e7e31786809f3b1a2432884ec9f370b842b183dc9f33))) (q (ReplayFast.packedGroup 6 0x62456082609163130c7ba45f58bea2176308885d0a822af242ec39d1fda08dc22b8c448beb18442fa81e50a82214682382608beb17d42618b988c23160413288510382115c14f86110be60e744a788b090a30e742fa824f1fda214442e897515fa2c3c094823118723ea4623485d873a3fb40e68c3e90a3227c4558851115e11b41188c59213e311a2fac5f5105634143d14781899e13ba2fac39d129e15e45cc885d1a0a25d457e87810efe2c3c094823103ee17d42fb85e10cf6389c72b892f160e062485b842f09c2373a42ec39d129e227c4558851115e217411890a503b619cc2f881f49a0b073411b845718f924d649a8fc90b5931be26084411a9a110a61bc01d1b5d2e5e14390ac926b24d413285ac926b087449a4b038886111c18082a509820b1a4a9c54f07d615aa49ec461024e110a49acae708ae226c1ce894f039a0a7c30885f31163258476689ca85530aa486f88aa88af24f44bc822b13bd087610e84570b52434222bc271043a3ec422b839d12a62c0c4588935031242b412f897b027204a47f68c36926b24d413c89e092a709c44a98e4f1583143c55ec3b1173126f6031840892a70e741388f6d2126438210ec457043a26f44a94a6f815638da4dec26f04e2433c40785378312139455d81e504c60e7407b8f271d6a141c2a485130ac23eec5378e6315be430c09e8ae509a626f429b84631b4e1934327865f0cf236a485288ac957735cc0db81bf14e705bc7c449bd95fe29c455d4953843a16b2446c36d067518be317865a900b06dc0da84e71c750fee0bb81d6855307340e1892e843b09942d485810afe115c575821d083620445759093031209c41ce894f100a098c81980f9111a0fec5cc895321260624138826301f203dc2bc839d00660b2c6d182a91f7614942b18a72911b03e41ce8189173222344a9c33b06723d6471c849d0375223618582cb08120c6c02c8e37067d20168498271102207b41298521073a044c0888f5901de03941fd8b9906763cfc86c421d84ca08dc2d4839d129e16042bf845704e215e449e909303122af486d888d04c6388410e8b99100a3bb407d8021002202ec1ef8ee91f7a158c7ba8ac100ba0b92402c377127a08748258e21137a424a10ec0e9100a0fac5cb8c6f043a1f52446c82b212606242bc839d0a4222340228fbd11362e644a98f751bd612a42708a72957b115c2d48265046e0e744a785810afe2af267fcd0518de0f3467f488d927a07646bb8b9711192b065cc833b067201b403d4abda12606241388579073a107c8198b9906ee2af413180f701a22b0482589bd937a29ca57cc46715f126f627085630952149444d8f81137a0aba7c0c4e1028e04947c0845c92a71db44a986f0a127438c4e582791092249484988b8958324f444683eb18952af6819893d073a07640f5825303da2e5c0898f59111a35dc7de8341113636c44dec76d0de21dfc4a9d0930e1122365608abd12a6223484989bc9ddb01dc034833e9733104451e4b97873a3bb42a783eb0ad62e645cb8ef888af431c22b8fc8927b08c4117893ca067010401f81149b5b40cc220830721a9115e86e85a904ca43940c48271073a253c25f853d085a15e486990b71f76115c5398aea95c302b40eb4a7395c2439c26484d314e5115e21684e1095243a487581d700a2012404681bf08ae051c6d650eb88e605bc22150e9885a13842548e29036e059c22b81470892149401982aea1a70e744a784bf0a7a10b40f590bb21a6436426384e115c22bac873cae708ce272c84086790ca236a444d50e58b52272c13c8914a1c724bc13c89daa1c324cc13c89dea1bf0724424445782ce115c22150dd8b5220426fccd771bf20f9a86dc1eb212a098a86cc033031215e425482a7058e37ac86bc0431a7543567d7847b0881434e85d8063061a04cc22150c7a18e43462d68dc3219d39862a684c908ce11447308568a18f431c2d68271105a14b441487a11e4e209c26484671b52197c32190810fa543362308da8a19312cc0cb4f859b523e14840493b8992119c85e90810ad208c449d50c78b5a09bc1388f2703ca434413190b7093e38cc86390c903a643342a4856114de432c13c893114e2241a868c27101ee09547a890cf939209e448950cd899209c48178fa30a92432c13c8847126212cc296822f08ce3e1a865c4c913ba216c4dd852d08ce12cc1f584ef1f0a159a864c92d04f22762863c92b04f22752537c9a314ea15445374f5183ca1514793839d09ca4304861839d1ea1430e0db81bf08ee029406781d702ea08427a8c545218605340118f511a8640ec03080cf218b08f41084f519ea2130451d50c380be05ac0678210a18304c46ac81b7217f06fc7c4c0a503ad398e4ec89dd13aa26ec538c52d1cc529be43f89a314e229d4537822f0a5a13242338f88a17b3e146d44d4d825e35327ddd0b701ee06242bc8d8f012e421c23b816903ae02b408a8fbb06c542ee2248faf0265372e2738dcaa17309ec7d550b783120a1c1314f03a12a3c0a85ac06900fd42ce25690b18bc2065a781c1e51e053db62a08fb103ca0974781cf6d016a084c781820e9edb07947b6813500be05c4067820e8bff08840d085eb0bfd3dce2838f72a15f118427750ad831235e2855c1c91ec142a6047836281c702cc07150a78aae34e41c48d950912) (q (ReplayFast.packedGroup 6 0x19627c6c4d91b293ba626c90e28e87132c2578e7683bb07744aa81e30b661416261874283bb09dc2a5823103ba3ba4245c6050915121e24385050cd61824245c6931f19121e2458486a1cf09f446a50e5822a0444037809ca1c7135c47450e1897639da86fc30b081943661f083df07320b926f5cff3021d246e13a891a9ba315dc2728dd0943719cc4a941e39bd62b242c681e3073a2554118888f039a08dc6278a1b198537ae209858d03c643645668a03098616124e8cee90d0d1d0e2a085828cd3095425446598a0619a2308c56103a5078e30881450b6a274426185770a5a0e743a187451592255432c8a03111e1404562842d03c613940c484a9063a37ac5608fed1592223c0e68955046208dc61d8e391799078e564839d12aa08c444781cd03a208dc0f150dd839a072441f50db851a401a85ec265217918460a2861121b32b24869c9bf1d9a223a323d05f0c8d18460a285b5073a184450145f98bf21832867c22f130527460a290ce8cb314b45648955046219644e889090bee19ec4a98aad21a3432c40350cf882228c2308c2651f921504132904903ca162c14584970c21140611885009df315cc0ef85511df23ac222dc4dd08b519b62a78ef90cd91e060e48780a197158484950c7897e1122861c1c9099e13ca860c0330062112285ec2892159427e2b083dc927308c449c509389ca0a342d34eb18aa23ac274bc2791d2d411e0bf81c3066d3546807807e85970cfc1658340890315bc13981df0aba12046a8857c8c570ddc20f45038916140c12146198c3218aa7ddc26304be07941374fa989820cf2497c377125d3df60c4828704bd3d8e18b848c9db713942d34e158ace0e847b345d78086011422f45cf8282175c2e74da78992369a6a6c23112a533a63ce81c30f612ffe0ed8ee88ba7151474244518992119c2a68450844f39f46e08f7c83c3088c11381e10076174c0a141458826051215cc62d0c2e0ae25fec4670a9a15a2586c4671e91087626684ee828b051410e8aea960735ec0684abf8042008c70a421d828a0874573424784ea060c1234439896e10e24e8c23113a1287e1398e9c857f008c15f90ba8cdb14b43364a1b88ee034a4a9c52d12a527460ee81f4856b0ad47b345e388da178a4bbc019019d19b62a7866c92df3d8c279494f97fe0ca45fe4647818604022f1c4b30876191c30f85e30cbe0654322c48909dd1406259812908da253c21d85010c8924ee1b784ec8c833d9c32084ec843b051410e89ca905b06047448707839a181c2f090c8843b051410e87039d9a226a10ec145043a283a0f1cc7d1fda30ea0a2c21d0b5220b40a2826903c628945868977046e30e44ee865919d20a3449841e38e0614b4134823718721c1c45284e5051a3c9c2d385490ac2078c4b78ce913a922960e88e3319651c1e134886b131207342a88cb31276074450f8649851a3c9a0a2c145161a22b40e68a25030212cc4ee82731c26181c1c485e10c1a065414f81270452192449884e5051a169c1368f728c9317ac324813f161213742af8f6c828b0514381ca2113b222a4296822f0aa23dfc7098e330c0a139414686430b4e15ac2b083eb157d0516296839d14360514272828d1e4e169c2a4856103c622940e68fba83c7078c42d81cd2195078e23384c9085615cc29681df1f0a42044458edb0ce50516296839d1c663dac7d481831a9a3eec26e855f208e216c38387031eda181c309867904860a7c28081e3046627442418567028a0fb42e949d188c211b422e845b160627427b6c4cf0bd619443248f6d1b51411e0ef822f1c0d3eee4528f7f13a93ea64658f7f108d353623384c90a5a3ea46a6865d9b5219743018e889f53153423384c91b5e15a485e885a943721ac4c48a1b051a3c9c50f8f8b8992119c7c24a1b931208bc46c84cf1b5e287c26e855f1f0a1184236845d08b6286c581c11b0a8a2c0a7c0c5eb0ca206842778f6d827a3a8a703c1830392381c1214f6b84e609d44654f5189ba157c22e4f0389c62c12774c52d1f1535de7038248960b0c646bb482d8b5208743f0882d160a1f4a766c1cd1efd2c165828f7f0f413b1e1b3831509190dfe32190808207007408142cb86fe0b2a731c3771cc30c6419f41038042040a2facf5902250cde25e8196843b087419b85f4854f0a9c1914c4b98920e8c6254dd3899a374a6e7c22f1b5f04fc7304da788ce13ba6a6c8ad045e216a19bc5a9066e35346e18e329a9b16a46a6828b101d35de1bb83669a9b0cdc6e1833703a23312637c54518dd34161188cb29873257c1188ae8973307446154b0f8a2e169a582c829039a1e8257dcb0d15f61194582453788da2c2219bc33704aa093c2d4826f03ca2c3c2728b99038206ec0db806f1e4e3ad42838d590a6e425407d814d016a05ac108453781ee3d4429b4b99961e139419b8255049e16a413781e5073a3c9c75a8507173211dc78a8ff50422430455d4b9983763d645f74b0f866e093c2d4839d03a238cc4078bef187e3d644b88114866f16a413781e5158238cc0e88b0e865f0cbc19b84a8961f0e742d48c2b12e2203c145811095830a247634abd86da1944279494f895a3daa49ac4ad08da3d9c32084ee8beb17d42d6492f8632372a054c0a901012176247849d0671184678182608beb087449a885d126a08742fa861103a2) (ReplayFast.packedGroup 6 0x34e42778569052e3f1a820c27b208139ae05d90f6927711b449d47c58f8a445247cce6b08bd1f1688285410a8e2a3447c85470f8a44642658a888f8b151c13d87c491f3151c88b88f9223209f447a5119954612d486c854b0a4e39da88bc547125e269413d8a53154612d486c854b0a4e135c73b51158a8e2a0a889c003139144462a389a4a21f08bc5ff510d84f61f22882c5410a8e28ea47cc4cb09b223e276fc54b0cae3b7c1f6459384f6164a87cc4a706be06fa87ac1c10375436686c854708262a2a875c463104943662a08ae8a157118c330509b9c3a1a041c48246a10b155c84d5017828a16d25ffcbff1cf937961238de520052a8e2a3854515462a1277fc30702e611f2551c4130a82151456b4a9d8516168a49ac4ad08da24d2338d0170ce12a662a58eff0cad24d627789350cbe0e8c32183ec952f2a5c551846515392a5654a8a9895372a94553846d15353e4e2c6814495ff119c2318afe9e03138c1b04e7b86c2395e18282e6974308c4297856890f7073443d493d8a96163a342c543088517562ab8f9287370e6c08045cd8b521a12006c5cd0baa003233dce5708ca39ea2fbc52f0be6190c780893d0915171614d8cfc8a5b01fc04090b50152006402c80cd185507d60fa8960873f05140ee41f58a5a08dc11781db03ea076c296822f0aa217bc2fb867b1d6207740a28ba1173a0e7c2e2508380fe42d40c78260a0ff006402c80cc9f374414343497792ee38e27b8cd4b058a3dc27cbc46109153e561e18222890b14a4758867302ab180c2db8249090a15f208cc15502313d9e21690f49ec7148487542bf89820afa77ec27d2155036e02580da8ba710b42e94ef98ac2168a75cc4b71d7139762958e5c9d3b016c1c64e8b80b611f273cc46515f937f687280a5022937ce70d8df321f1374e2478682870b0c3c1c2445b8abe116a6c3c30b0811360e25f90c094d701747454a5b812e353a32cc65903b923b60c1824290f712c46e9466d88262bb232cc1df0aa208bc1398003028a1c0c32c866d0a5a21ec6f088ed0c06384c887824291db39fc11785510bf619cc1118eb101aa0fa4476842490f709cc0ef8ab31c0e21ea476c56107be0c0c86c470380061c0c573466d83ba19b42098003028a14b41ce8aed0d1e39fc55b8adf1dfa0fac2158ef88cdb19b40ee46598a5a1962336c003028a09cc117852d0aa2077c2b9867d0cda3b34703889b0d1e196443dc8ff1e821ff2336cae715a61a3c73f842915662b6c232866c90eb158c88946bb85fe3f1231cc2a5059118262588874871f150c6c582c508c239e41d942c38a8e0ecc1db82c3071d17461db83bb07fe0b222dec4b91ec5134624e8340891714bc84144879ece0fb415983e907650fb62958f9687230c2c1dd438f81960192110c2b30775072e0ee8a9282b708bc111412b87c2158c10a40b187ea1082001c00302560a0411790a70c1a0a7c0e081df0aa2122c2fe8221027a0a040ad86910c06361c888817d09ce02c43cb415b9f8e2252095c2810aa2000c095815a8333119c330415b9f8e365426b887a82571a443018e9c8007421430385e103023e5426880030a5e14ac14081df0aa2122c2fe907f1e0e08bc7bf82210396066408cc1190ba204aa0a1c393072102c604b81b88007154414081df090e122c32185fd1e0e0e3c058822f1d624204111822105fe056c01c83c307de3f1431c80030d7617645fe814287230fd47cd40b1a10a182434b8d830aa20a040ef84870916190c2fe838f045e3ac4840822305fe0f040588dfc871f14b4140855103be23b411790a7090e122c306867107220e3c2fe829f1d624204111822102ae0fb423085bd1d9a2ff44438ebd112516f601c87490b7a172c06c48ed8a5a0a042a881df045e429c2438f07091619c41c785fd21020884230813d11da225441e888717fa443444948ed845e0a040ef8551091617f4110813d1e0e3b340c08f9509a2135c5358a5b221a23b2889c2e107cd44468428d87221f060c41e509b83be0a0484d510d8ac6138422e510b884241cc211510982fe071419b448388ce04fc241510788ce2052320c46d0c8141962659064a20b17cc0f9510381ba1032880c48f1e7e0d04184838aa1ff128c24f85790c2215840618f109c2b38547e350fd83023e52329c1830ca543ee6ac81b6a1f304fc22846578a96195a759c54104ca3aca87bd05f020119b6296838f0cd943d6217847517853c1e14184d903063c1a879c4b3096221c270ac46d0852152c2b8852d0d2a1a4c70286431c2a19aa878c09709ce372c25381ba8ca7136c18b8652a1df025c08a4aef88da2bba876c5b50b4143ae285842d1ae60832874cd1f1a46159467a50e38ac214922edc5910bb5410626b90e09dd308c42a58662989700cc0178c4a9d5307ec2924e978b6a168a6e0c17f03863aa25ffcdc11d2d038e07580e2973f09f47c641dd88220772587cb0f04c5195621584d5027e195250dc5410b0d131e04b81b483bb077451841e3a1ba22740e1891883bb4104261857521c624e411b81dd1436152c4df827b21d225540f18b9f19fa2ffc12686931b2a131c2548319100e0a1c77441e383c616ca874d0e3127208dc0f185b319e9438e0ee904109863cc20eeca031436077482044878ae2121a84dd07f2135286e0f18ace8cb30e3c50d85730c06)))) (q (q (ReplayFast.packedGroup 6 0x249414a890704ca281c50e82790fc6236c36183fb224e02421fdc4a3085e1b1445783fb210e2e6c5ca82151fad1b1624c84a3114e06ea361c8cd124a0a54132870b045e289a14ac6c30e160a4413c82948d87233455485210d861bc44a0889f0f791b0e219842d0272233443684a30a420a4413882630e162aa44bc86e10d8a1e8c361897492f310b43b6889f104121b63858aa9085a2874370886c924b1c2c14882711552128c290842d0866096c50e886d04f2236c49281390dc22502492c499094614842858f63041a449c0db48cd852209cc385c97907f624944bc829104e2126425188af0e16233477a81be924b10bc4eb842d124a274a4bcc42f13ae10b44e98291155225e44928b9b052e2e2a4bcc29104e212642518b73036e2334385c7090e160a4413884a30a42262c13189750fa9249623289de8523272c14888b9885a10bc23a8e78915f10bc21988ab82d2053244fc89f0086126425182871a76227a148c2910b59229e7ac8b1c913f14844d746f1920e1bc2048c4a3093238a428f8521085e10cc2188d59041206e40db82930122042c0848ee6909300bc219843100de02d401244f1849e09aa14ac849085a2494554843302721b8445c4291914e0a5444f826505221264250842d085e11d4583822f174e24cc5808a27115e2c2c57184b71c26156c26481cd0c0e2e2c32786510356113c2788b37059e0d341b6836514ed229e5548fdd160e2e6a44fc97915f210b444f842f114e2aa4219813916de22ac231847517352be64bc842d155210cc09c8b6f115607345bf83fb15522be45cd43fb9e2e0fea4bcc22b12f12dce217843302da053214acaa9171e142c5548521052a115a4bcc22f12f11de60268134852b08348938b80852310bc219819d02a20a541488b7715522e441178ee08dc308ac0948b6e852b0a540ce81d0852b0674554842f16e61b8409f877916ea25d414a8b8296eb2d74217813f0386229a5b9c42f086606740a88b73085e10cc0ce815115522dd411781c3115d3b8658589df027e24ca554caa91dc212642518f47160e2e2c15481b91deb3d645944b7996f22eb273ccbc3160f2be4216842f15c639e458342fd9dea0bfc17e8bb69deb3bd45df4b79977611345bc4afd84023f42554c42f08663ee24d7c975216d1dee4d7870315511b86385877b027e1b824bac0f701f2368a455cafd115625d20bbc1770c0111e6216842f02f20c3423c50558a9a41525cacb75089a2e52897c333059144b61d691289e2f10b4217805d1e2d44ae2648fa0a23f10bc218911e95f310bc57c51298616411257ccaf908da118c5854af9885a10bc57c8b00a24f10b4219908a915704a44554b8397220a745c1512594d6448e187838aa2430774565511b8976400a2eec5dd0bcd41be137825ca05b123c837473183ba1cc2699c1c3039a1b62697c48f205934b61bb8362984f309c1a88d2c985334cc697834d18514446271831906d544167d9840c927b135c49e50d98096013c20550c589ba157c2eb5059860a0c3c1b05039895e14a488290029fc30c1478c83d500420b8a6f3c17f1bcd3e362ab827b1c1d2a8e25d827d1f1a070c0bf8aa29f23010402283e68aa709ec2a94df98a2e37e27bdc3770675189e02290388b7f04fc229864b0c06386a16bc2771ef5002e02385bf0c4e172400582d684ff135413f496f89b213e2258c4b1099e07144b783368ab30c0c17344538ab2114a782c32101260daa300c42f085a11e227cc60109f213f478244f99b2a13e43004f3d895e15f277fc45f08ba0aac84c427f84fe386c09f8e0b03413a6e0f5818d04c536d68078e38954742c434a465582fe070c32a44d385820eea229c4d308a52a6e2c08e9b09dd27fe13c9058936f01a4012459589b209f42ca493b822201bc08a49078a8200c401782108f8b0de47f047898a820154018802f00a64312336c12f1ae6117c77f845c8cb707343c44545828a39fa2a0c5450826196c2a0880e8cb7151420985070a8243643e2866d0a8a077449d865b1546149c0a28a9d1cfe241c32c89c89277405c33a490787d6281c55589f08cb7241c336865b0a8a1f1486c85410a4e405c73f8adf15ca373c4e449078826151232dc9070cb6151433690d90a0e24ec48289b71b6a19644fd493b8cda378448749078a8a1f140a290d903ba151232dc65b21b2151433687c50a82141c80b89071bc2244a483c907137636d432c89fe8cb7149c86c8aa308da19b42a285410f8a405c32d84cd1f42141c79e88ff136236d432c89f88cb7141c33a88e71bc2295a2a3c4650cc1151686c8545154612d42a390031512436455186870c86149c85291108ca710a4329865b127515162a08547135a151c2a08f9111fa436455185450a4e15445528a9b045e12b40e484cf1f0d3e462a085470a0e19b484987fa9557153c16984d31f2119b633685470f8a1504555911b21b22a8c2938e1d0d0e190c84089ae9277133449d511f860e0b92329c5730ca519b63e285410cd944762538338a2374364551846d0f8a2b9a88cc50d0a0e0ff406e83e090eb137c1708875020a0daa848c54b212136166c28dcaa12342441f64f9188ca3e423e2c7c50a8243642a58aa30a4e272413d822f21422b9288bc8ff082e239a3e2c4130f89445625a846d1c3a4416265854b0d121a1c34086510c86) (q (ReplayFast.packedGroup 6 0x14c11e839f0e5a1d4400885291cfa1a0469c857b0b1a014426581cd217216b40eb859119861bcc38c86e080231cb43a88529073e00c401980110d7a445481c86b908c21114260840f0d65004635a800f8d6e1c1400787170a86122c3b581290a82014c016803100aa08ec31d8be8801f003c1cf87050a82149c38886b7097a15f434083890e1e0b5c373400f8e0a1504287848b04de0624008800f1c9e2eac13047058ea21cb429486b70e0a39f2396c48b0ea51c16382839f0ea2152c01780330d0e190c2b3856907d208a41dc8523120e1a6a382c48b0ea21c141cf472b805e00cc1c983f507711c16019803108c241d438247298dd211b437547058e0a1d2c81c875289171adc23c8751073e1d1c382848a8e231c441cf87290e3e173e2c6805300a200bc01680310066015402b8d4b076a0cec2b2841b06ee1cfc2e78c188e531c441cf802f005a00c4019805500ae10d438f83b50676159420d837708fa17046518d348e232b2c38884350e0a1ca20f9c22d03b607ca394c711086a0e7c2c6805500ae11f42d986f889171bec001870f0e321b9c75c8f6509151c660f287888e2f150429f86ee8e231d642a186a68e1309ec117829e8e0b1d2c23687468df300bc62f46a780a600bc01980570d4d1a8e1188f86873f0e7c35187568d4f0ed47b483ba8c7318e41a046a38d4e1a8c84946f184da428a370c22f04621b8a361c52307751a8e01780330d3b141c28a83ba8c730c641c5439f8d3a0e7c31c469f812e419c843439f8d3a0e7c008800f02010e7e34e839f0e5e1d4402980571bc210247a086a30cb21be41f58c94873f1d4434e839f0d3d1a9638884790e2d1a7e34f828d0d491a7e38686f50e6e014c0168055045e09cc11e8bfa8d3b18c427282890312014c028805500ae3c9c6ab81b700a201540eb469b8df61b9c11687508c771c14377822d0f0518c639c87090f0a18c40fa46398e121ce43c286590e3118c63c287090f121c0c0f287188adb39642b645cf8ede105c39645c18e76105c3954565805e00cc1fa83b488f314f46c1446f860218e2219c0f703da42da20ec0a706060d6c80082e487e73b642a0901e85fb15d42bc826a85e70e9c1d7852485d70fa41b6841c859b1284248834082ef0d6c0b0c42f08623c2a09cc31102ed04de15182d481af173c06b40c7967a3c345ae4035818e200c01a912d167a04dc23c8138826f200c01a9129085e04dc33783f5225a2b2c3788b4a826f031c4018035225a2cf44368325168a04dc5a382ef02c20dd43168b41053a2cfc23c8b4b02c60bcc57e898a82c3031c4018035225a2cf4216842f09d611d45a54139853a2cfa09bc803006a44b44578b14818f200c01a912d162a41a44018035225a2ce201ec42d08662df48458b6c806b147c2858803007a0c2482283b7073a00d458b8b1f0dc240445898b1d006e031c0bb829d1635031e58e8b27085a10bc59482ff0aca05946f88775052a1d9a01ec035164e200c2168431092200d4250833f05920c0418682eb00c20b341ce886d018e2c8c58b8b1f007a358c10489d6818f200c2168431092200d4250833f05920c0418682eb00c6018402782cd073a21b40198fcf018e05940b08b191fee2c72063c3bf027210b421980c7135e04dc1048b1e8273409c7f240c79bb218dc1f980c716c23bdc4b240c78dc22c8c1e284a109320d9420f8b35114e297a01ac8030a3e142c01a83b7208a017471b8b38806b031c7ee8803115e126425081390dc23c543618f0d073a01144128ff906ca0c9401a8b3712d623343944035808a1b0c17e85c10d3200d4318863b06ea2edc5d68b5307920fba01ac035085a11bc232846b0d36011a237c035085a10bc3b1869d08de011a34cc42d085e11b423387628b83011417e85c10c6218ec1f98bb716662ebc1a683708b83128424c804506ca010c01a82fd085e41a45be80470d321a7c34e89b716f104e609c82370272080c5b0413982723f7440188af05fa2da45b38b6516be25940b28ae316c213ac1048b5d16b638e4014801900ce2124597839d006e170483541399fba031c40188af05fa10b421980d31f820e7409c87f2818f200c4578fdd05fa00cc28f842d086610c4285806100be012c02c904505920b0c1ce83b7018e3f047288fe9026e1fce40180331fb625945b38b5b0fe62d3a4efc2fb06e218d41f74601809a18024ebc9af16522c9c58c81611f89274e1e48fc4936f13ac598834d170d19ee295867a935f00a458c414b82a6052c5b6498b80522cea4b5cbbf1c122eca4b2cb6716d215945af4925885e2594492829508da25aa4bcc413156d25b60bc8d7492830d6c10a4925885e25b44b248db8de22b2a320c4ad0c8123365dd834d176521b628f842d0862142c166886d059122e6514841514d122be2168431061244ba453cbb9069a2ec244fcb57113e0f141e38b50913f2ebc1e68b548d87010405d86c290db0c2c1db4849a08a0184067480390062d8a412c5130a3e010402283e290072d0c5d18b2120d240445c2829d17251fce7658fea8fc703cc187840a8e17209440182d30fe51bc6216842f15e11b8601f88488ab310bc21885588d8b0fbc0ee83f08d8710cc218802d136d0fee0d581d0852b11942318ae2812302442d688b8852313bc6cd8f3c81231c2c148827115521484216842f119a) (ReplayFast.packedGroup 6 0x214003800901ad1bf607983ad20611bee181835b20ad176e0c084cb039a176c86446f98306133c0e484af1f02181c34488ed09fa3cf237ac53f07710c6e18d82b08de7033400f81328de313042bc84a9031e0afc01246ef81560e1a376c309070d1bae13a8e068cc319846d28da0801f003c4ba4627801e189a161c00f05851ba60078eb28dcf003c63746e5801e3552371c00f20a507a600781e881ff003c07f46e1801e354a36fc00f1f9d1b760078e828db7003c76246d9801e38ba36bc00f1c611b560078e2c855f003c15746d3801e36ea366c00f1b611b2e0078dbe8d93003c6d146c7801e3592360c00f1ad50096007802480cb003c03246bf97e60ca45f846bd8d7a10540e189128d7b105444c42218a3e088401a46b98aee438a35bc1bd20110fce07983f28d6b148c6fc46b38a562aaa0adc55102b508fe28d823e8d63127477f46af86321f122a2c58d0a891ab627390f88c6314ac318413785da04da028c32100a100b6182802c8d4f150474846a58a823a12106c5410419083e2a0820e8d37150472e4653893a44022f1c52b0bc518fe8228d668b7b15bc2de45018a5e140231dc4b31f0518c62a590a08bdf14ac85245cf84f6429a2e2c31120a117060158e648b77010c5d4459194a200d22b8c29919e915961328fc889b30ddc71a836320e23cfa245c26d04de094c108c54104210bce07982f307e511e65748445882a28e21dec3ad01e6437a1d0c57903ca3e9a19ec05d1e590cde04b84e7050e397a16bc4170ff908fe07983a707e5084e20b8ede83ab01bc2f24095870e0c241da4079872e03ea02bc1db045a122a02ac01d00420402029c29d0b8901460c5809500f100ce1b789ec8063003c0208e00805b0f5478c802105cd003e018800f005a1bc2018c719001d00be0bf83370b76386a009c4a70679003e00982130efe00b43c3800f0dbe015c79986890ca23d242308031006600bc3b690750c6100be109800f0dbe00b43c38f330d1219447a4846d0f09004e007802f00261b6a017c02f03920142009c0570a5e0144017802d001e004c02a81c904621b7479986870c862ff436b81490d923e5c7a84051805e003c69986bc805f0154029823f001e01440ea802f0d3630ea02bc02d001e1bbc36386eb0dc609e41de869b044e1aba016c02d08f215ec007805300a2015402b90a308fa075411f82d70d7e0e8435686af0d7a08c40e4846d19810b5e23c802d214600c4007805100aa075469982d70ed2326c37642d7805a015402b847908fa003c02881d5214634cc2228053047e3414394402d85ae00b42a086a70e621d7a25ec48f0b0511c6256865284ff060c13f402d80aa014c11f847105ae11e4007801300ae00b42bf847d0d4e10340a48f510d3612f46258a950e6900b602a8053047e1a6c0168c02897b00bc01983b5001e1a6c62586cd0e661b9470886b4891714e475b447184260b5c3b04343827e114a16bc2d708f21d1a16bc00f0da61d44007805100aa075416b81c903861af216bc2d708f2084c02a805708fa0d0c3bf844508ca39fc3b84445805a2fd21a1c46d19cd0b5e23c8213001e0144016805500ae16a436f876d0f0a1dfc0ea847d039211b45fa4213842611142a5848b0d22180c13e82d706861c4c74486bc86870b5c222834304261af477484710dd50b5e222834308f2084c16b8efd097a1a9435c8ee908e21ba225ec213088a3bf413e854b09161a44301834308f23a2435c448b973e084a222c213088a36f43804445868611e43b482130d2a178422287150d7e389c376847184ca428a222c2130d22180c13e8e890d7d0d0e16b877d0426072416b87830d82152c16b877d0426136477e8ee9173e1dac37786950a82194401880332182111c25590ae84270d0c00782d70dba1b6426586ad042609942224213801e0d0c35686d90996150401780310426111636490fd0d950d0e00786d9001e1b1c00782d70dba1ab400784790daa14e428086da85af111423882d70e96122c1a186b1039212f216bc5270a6614c416b873286871d2c24581c502fe11c425784cb005a00cc25e827d1cfa41348708db90d120db42a486fd06863e0225ec4710e9612bc265802d006636f434a8651111a13ca245c74b088a132c00786cd0d921ab4299855704f64382238c413088a105438e4429850610a2222c4450e9615ec2c6805300a2015402b85ab0d4e150c23e86f9159611b43ad4445805e00b40198415088a1cac1da847109160cec20d8c188917105438f44458a86150420a874b005e00cc1da856507d21114238848b0dda352435f448b8a863b7c2e7872088e300b4019871f1ef61702222c74b0d0e190c3a8854b07da1d1a214c18312dd0ef629485350dd90e8636084790d710e7e13d81cd077a42e216bc031006613042244047899613ba013cd390bdd00462658da8801f0e7c007872d0ea214a40088027008e1bd4001870d0e321b946a48129045a076c7cd40478df61d441178751004e1cb41cf8e1d0d0e190c2b8854b002210a402385290ad60b5c33581d90742241c37343a180a6015411e42d780a600bc0198055074208f462440479a9208b40ed89d0804f0e7c3968751002214a473e868b0c2a1a1c32185fd0976152c0ce802705ae1bfc117827b21023ac43848db905fe058c23881e10c7e00e402342d780aa))) (q (ReplayFast.packedGroup 6 0x3fc42054aff95fe314a5a0c21116812c2e19d8b4316163102583cb0718552d0e61584eb17b12d06837826a80530e0c36f802916492cfe061824f21ed2cf60668fc1003202740874b3b81e635ec79182f2967301a4409c0b502011ffe40a88130ffe1fc43598aca966b043c599c21f1865261e81f807c8ebf11d46158c3309d63142396c69d0b4d091623a8c53048a13ac3af424780d2127c2cb859b0f6e40a408a872d01f909162d382710a6e12bc79e86810d160e2430a829f043e074c1238231048a261a598c023200a30da597c28b02292c6e29b8479082a290e236846714850aae73782aa842f13ac10b8b1b0fa12c9e18282e896470eac19d4b2181e6392a238c5a909fe36442384b1d81de102c7df83909637119c3e74b199e4e139487d4b17843e3f6253bca7711d500a601a832900512c561d5833888b31e4458942ab8aee3d4422d82ab08b12c4e14e829b19ed2c2e3c88b07853a3212580c4eb17c90b8e5808c5b18560a741714b018fe630aa57fc4eb18552bf681481148d5b025c3564aab853a0a6466c46ad89ce0d8c1b38045063e1b4c356814705cd0a9e82e82a7155522360e6888c95ef320414c8c7c89a7150c269484f89ca06ea425c01b00e23f4a320c1cd109e08bc42544e989d219022b6c56d1c892aae1ca83ba8fd70e943f582c8935f009436582b093172aac677496981de102c0318ead026524fe0779028916b26bc4c54247916a25a434486810ca20e241238a07212e24fa4b4ce1d200625a2420c4eb10823312304c4af0966182245bc4af1f3a3cca29bcaff0a6e2bda45ac8b508da22da57cc16f217e0742578c3131bad2bbe721831313ad2afe20d86b695570a646854aa9821e087a53bc29b053a33ea50ec4771439228e23688a294a30acc01a90191ce928a61738f00805300a458c4a27861e0eec80d8638943b06f46f1840a942f0cec35f87e693cf0c3c31c49d386c60c144e9470d80de0d9a134c70d053609a4420c29919651c36134870d1989207e40f8c3e90633c9c2a19075089213fc2478e8c903f31642758c56903b24e4565470d839a07244188841108a20d42a6870c843f279c40f8467103908662858220842f085c67b8c7b043632c210bc21918da085c63042198432087c65549e788da43aa361c50f0d8511c656587e70fb61ebc3f8847110251b2624b911c818b031436447eb88622afa3f4c1cd0f311ede05180670f0a3c223d4c0a300ce3c2404e890721251e9e02d833d08fa157c26e845f0a860ab23c8c1c90f520dbc3d342bb857633ba32dc1c90cb5067e3c887e90fd61edc259819e93af11ec23a8173218d274e271836706c60c7c17349d1895e11b445349b79e4e139472949af853a0a6c623498b987e0a6461d44378aee1664125852485c730ec2758c4c85770a7466542ab85560b8a014c029086e0be415d497588de0a946b84089892e061c04448af915e2b2a4b7c0f512cb05ac11e4735807e1cd2096c12d0421246e65d829919ad241e2d68599022123e636583bb018a1d6a475ccc10532336a470c28d022904d609a821091bf00fc0518064915f119c577476d8d721db2401c10f1006044a0bac16f02ea084227bc313081513d627b847f09e90a462578529052118e631c838c914f38742988e02911b07244224837891e43523cfc1cd039220e2336c5410e02357423d45d7839220da186c1cd0f3d06e678f8211061a11d40dc8d42861b13840c542c18a2a431433686ca8373013416081e88317145c18685d703d20a9416088f880e7062c03981b88e431c8446f486d88f64314032485180320392424c6b90932169a401c57701ca16647ad47f389d62f523e2c0f520511e261e98ebe88c711b423188a28f0f06bc14742ad9ce60b8c15683ba8f0b424c04e47838072274a3bfc1cd112119060e6889108c61904451477d874a1d423bbc0ab07191dd607780e48ee30c141ea80ef08151dbe2bb876d8aea16ba3b5c981050a234a177c54103fe1492005c037069a0bbc00547699d4a00923b3d121150515b61608024833f14a4118856d200500260cf80088ec7305c1948c108ec330a41a7834b18491d7e14e8cee873f08bc1cf475b857a00923acc475060e085486a41919cce064400e82e28eaf0b04223475383f2357a27cc18109f11d462a08ea88e970e4c1fb83b88e8f02d476a411d823a04ca39fc50f0a460eca17ac4a109320d9215cc2f505720dc221ec43d1ae5084e08d816d04251cee09280248e7312442c14737838a09fa39ac0a500c907be06181ee8e67010c0b680648e63030c29281ef83de0402397c4cf099a1324475472d84b607b407d472b86fa0dec0324729892a123c01f804506d51c8648c836f11d100ce01989e68e3f320c64984eb19311c7604b8fc28507125c24790d685030a0448d8a168503439c141828111851c66810902302011c5e6fd8ace8e2b15040f2826510a102860f38134813f028404f801b00b60522389c22f0afa39645fe4711842a427a387c52507660acc01a470d9a7e3a1c122425d83da03dc12e4569816a03ea21dc52b0c3e190c21d8569024e08a4106422d845a15442b544b182fe12c2382c0611d251c060b9817904211bfe2eb877687230e441db45c987ea2b2a109c20d03ce052206bca31082a2b32042c3eb042500360e681c311c100260ab800d0b92) (q (ReplayFast.packedGroup 6 0x3c9c26e855f1cde2afc2a082ad08b639b422f8473028e10042d4886d04da02bc144809e828f04842af84dd1cde026c2a082ad08be116c08c8abf1e4e43142bb85b50b020994217828f028e06bc254818b055e06420c5c42f0a820eec292818b20be064610d8b0682432f3c090840103223fd409085a904da07fc28a8eb503e2191c36e8bd083ff2afc0c88f3b024216a4136809b0a82086421b881f03e30a6c5e54191824216a413681910d3a3ad40e888b50dba191a0c8c09b024216a413681e50422150410c8577074a0eac21b85971ab222d40e8818915f104860908f4b01361b0c0c88f39041d06467a58f390232048404d86c309fe06f455f821120f616d413280fd05c50486185840b01ea3d2c04d85b502423f240504121943a16d4185840b01ea026c08c80e709fe2afc13281210592040c17141218b6a0c2c6b78577047636442cc8d59054d046608c812102970eb44b4833a824304640908e6f0646052c20d833a829704640908e6f064606f4891833a8243046404d81210802106c2d48bcf164e3d4c13681e505163eec81980f701f240a43ad8b2f029608044b781248297084453988b48243046404d84ff1b1606f48918f4b0a8215dc2da84c30676194c7a9833f06160af418e840b1e72012c07781e90ef208442cc8abb21c9046604d854103e215dc12583a702960ffc2d4812103fe10bc225855f09ba2d3c6ae90931676074c0fc81e70426064435884a9098a10d40e88bed053a07246548119193907fe090814b0b52026c12583a701e6409c1ff80c9075a2afc2a08b271e7611ec57884750cee01340a9816d21aa125424b82b103fe3dcc8498c07073a0aac14e879f19e60d2c67642ab8d7e331c2e08cc883ff07f41368125051624ec01241218136092c1d3814b01e6409c2d480c90a8215dc09081ff040607e477282ab0b322c7c29242aba1ca42b439d412187fe0e9c2a08577085e157c7a88d5d0d4a424c2698121098a064415541ff8f8a026c12580f3204e0eb455f8b2703fe3dcc106909303ce07440a888318576302427586bf1992333c652834b13191cee49d8101022107fe12587c5013603cc1d39027157e15042bb81ff1062166439d8b810a4920c608a8a73181221044c547c5829616a404d824b074e0eb455f854107d208245a7826d088e0a2c3be81c116363054359c8b908f213341b78291145e293c3598a488efb2c6c53b475188f210542338a348297092c0a5843e8e77449c59d44d3875a10b459d9074887f03cc0de8f4b0c4e13dc22d809b075a15042da8aef115e30220a5c09b0a82092c07984f7041206f40fe840b009e3d2c31380c9074e0e742bb843f0b320a34072852502963f94014443f943a026c2a0824b01e613dc1d68209088e080c0de8f4b0c4e116c4578a768417082c1078f1f0d85092e5e7824b0b520ffc04d85410aee09b40f2828b1e4e40cc21f82011e76128c26985970d3a3b94528825510a1134e12585a904da0a2c21f81d3093e3eec3e28ee516b9128e14584430eae125c7dd896f01ee03e439d443f849616a4136828b013615041ff8577087e128c28a85970d3a1744528802104aa41e408844a384da0a2c84981d1116910fe12585a904da0a2c793809b03ca084457890330a820ffc10c84010aee04c409784a30a2a165c34e84d3087e2d9c4018dcd0e6a191e7a18c2a894709b40f2821109461d4407c86ca8497191c04d8f4b0b6a3f2412546479e963ce47a5809b0a82191c18984ff055a157c26e8f2708be424c802811b16b5191e2da8219013609942c08a1d157e15042bb88310b36166432382e284973ce4050423b8a822bbc3be8d908137026c2d4824b04de03cc6b18be08137092c0798f4b0476092c7e083a7075e03cc06680b71aba13dc1d68969067623ac00c81bd01363d2c37990751ac615dc4f38599164228744578fd893cf2aa410d8d250532340a4b4c41b0fc523ae12583af01e63f046b1857711d616a4088826f120e0a3459081d1046e2e02475c24b1f8203cc6b181bd02220a3459e484b82ce1ac21cac84b01350c8e73982c51cd9092e12583230a7e16a484484c3037a28745a1821904ce279c1d284371169092e12585a9064709bc5e7424b84962f3a153c21b18b6085c620424b84323d2c55f85770b6a28745a182670a7e160415388310b361664126824b049e10dc14484a907560e541918b0b003642ec75d4831943a22d2153c1bd143a16d42c0853f04ce2d0c10c857705163c9c27f885104aa094c07c82a71ba212a4872859712d20eac41888af21ba23aa428c28b1b9a044c088809d01de21425b3c25520ba12a25b1c49109420ce25a8c93f165d0286050820e968330ac2758c328eb71b343ad89ae8ef3088459147699f6209743b440a18142082a36ec24f04d9128e13686dd09463eea36ec26d04de079474d8fbb0d4a0eac5a084970dba39143bc40c58a42147c06249b583d2083a3f8cb5108051f9e2a785510a9a26d210dc7e706de1fc2004c21b00112d860798f1496ab018c5aa4b5f809e012c2044b5d89ca166c27190e496b7079c1084b57862611ec5aac05f08112d4e0a28a94937b03d44de8f3896a316a451d49e793ce0cea5a5cb4b05e528a621884a114512d3e2bb842f0abe35745a5c1fd16412d1e61e829d18892d16337869c95ff2bfc15d4b4381ea) (ReplayFast.packedGroup 6 0x2f48138111051602fe1368be0817b002c04f841b0b52100408c80e5004202fc05e8bcf09c609bc136854105162c3c6ae84a71cf5046604f85a902220a2c0a3409f8016138c2bb85b50a7e027c07990270816044482c8599092a12845a5858a813f16d429f800b09c615dc04f86b721120c642618221163a289c254810f02220e9412681b10b3201ca04fc5b50a7e2c7404f40e7863219fa04fc5b50a7e08847a5800b09c615dc08781110126166414580a1062613fc23e8fc9097e099c04f80c587760b0422440a19e963ce450e82e2813f043c04b803f074a0eac3718073821e00fc04980c50a4a048c254400b8016027c5af8b550c36028407980651cde0c4c18580731e2a41b42d4858d01a615040a48b5317c208242234073814203cc005809f0c3616a478a80cf12e2241c00c8072814302840d48f590232028607380a08353002c30d8119011338dc03d80190111046605080ef2052027c005861b0b5221440a340a18142002c04f861b16aa075c2d48e37023201bc71d809d021226f45e7819f84da122c0c48b188317052c793411983160284005809f0c3638dc5aa81d70b1a04645e5418b8142002c04f861b1c6e16a40b6c11502971b745e74149828a1fb43ca87fb0ff213342948fa0828f09b45e740a18142002c04f861b16aa075c2c68c2b023305140e687948143002c04f861b0b522144087826d0f522f3a04fc00b0805004e24b8012813744a45b140738f0a043a014cb131235002e0148f59013603cc813800b00d202d407d8b2f0201002e04d83a7075e00a403985770142027c2178e6f0abe357459d8b2103f2002c6a58e6d2056007403d8e3900b63aec64782bb09d631fa005c09b01e60ebc1d3809f1aba409c0148f59021e3c9c2bb842f0abe2c840f2828f033a07e422580a1075a01cc03f80a9003a40ac15d8c8918fe00ac14e81cf19da002c60e409f813603cc81380291eb2043c050809f0296362c10f8c8e813f2c9c050809b01e6409c0148f5900e60204054833d021e0464645821f18fe027c0e6879282330cf408783ad075e15dc26990751dca16646ac8a77042e31fa050c09b01e60e9c81383ad075e00a47ac80730aee0fa45a780a10d922d8c0a58b4b1b16145c2cc8263022e1ffc2d4826c8143026c1d383af169e03cc81383ad00523d64040807f015206f419e801900d6043c2d49015019a09b41048fbb20ea2c5c21b409f98420d3468b409b805201cc04d83ff013e04640a48e3700b602842af8f27028e064475d8e6d1ea22cc481540a1813e04640a58d8b02da04640a58d8b0292026c2008029013e091c8148e3700b601a410c85a91eb201cc2bb8b51022a238408085991dca030c05085270489052608c809f01360ffc01480730292157c0a3818b03223aec736805b1dba40aa0c8cd4b109637220c5c149013e00a4039845b2056007403d8e391dca2bfa0a4c1490232027c0a58d8b02db087c629414b95e240f20a4c09f0136086420080291eb201cc04481131006008400f8019051a150c8158e391cce1d7a08cc09f013616a40148f5900e60fa485a807f0152007400c902b0112052422d814708c208d408c819e8293020405490b5067a314c61581cd061a119c3cd412183ca420a08cc7ef06de0aea04fc09b043216a401480730aee09b413781e5013e046436e825502420cbc39641218aee123c24e85971629046604f809b07fe16a41378541055a09b40f28219080200a47ac88031b9a04642af84dd08be39b408d8d4a82330464380847a8233362c599409f81360ffc2d4826f0a820ab41368029216a020403f80a91b9a016c00d81491cce1e9c6158c330ea238ca04dc02900e606f403d801d205606f4040807b063a006471b8f5901123d2c6e48ebb08b63d2c75d80e7166902263ba810e805300a4039c41b0c1500a60148f53029601cc2cc85170136157c2cb8bd101123d1c0f840898422356457c88b480e700a408c809b179e15042bb8073083616a43bc81e504d901ce10c85410aee06f47a586532246169c19d8f530ef20c2c15e81e703ca16d450e8323029a0a3c2618e2900e607a2014c0290232027c04d83ad074e1504044820503f2357479d84470241022604f80290232026c1d38089085e157c35281908113027c014843f07fe0eb408c809b0316074433b84e502da16647b98d5902de022457c416d87fe19dc0b6418b813e00a408c809b074e062c57884751ee6174c0c8c0fd17c1062e593809f0052046407183ad157e026c0c58f731ab220c20c5c09f0052046404d816d8a8215dc2698121843e3022014c09f074e026c2a08b4f164e0eb4104820302322afc1ce802907fe04842cb859902da19dc223821f182a303c6098c0106521c2c11985c082db062c23d847502da3ebc24b81b708b21afc3f2418b888e087c53b4121805216a4136809f074e026c2a08b4f02322afc2bb83e916963ad42e98b25043e1e443594029813e0e9c04d8541169e2c9c104811901c603cc1ce8577037a3d2c27f840b0b6a2874027826508e213940148b4b0b320e544db40299fca3f7c5b68028813f027c090809b028f13742af8e6f0a820ab422d845f028e082a04fc12109ba157c737809b0a82027c156845b08be051e77286c0813f048426e855f1cde026c2a08f27055a027c22f81a903a1027e090809b0232))))) (q (q (q (ReplayFast.packedGroup 6 0x6e458d8c1a829f002c73f842309fe028205fc00b022e123c2d2828b029e130c05f414f80f2002c7db810f0362108c06b8e7f0cfa11d438f411780f2053c24c800b075e0e9c2bb8117033e0a2c2ce823b0a4a1d4c715419f80f20eb40058fb71e8204548728245033d045e0a7849900f20e9c1d78577022e1674125852503f22c8208bc079075a002c73f83af048e3edc7a08117048a1c7a0a7c00b1e8201e41d68e7f0b3e145c12682371dca3ce40a780c9040a018c0268f4b04a20d0425381250d99094600581fa849b002c2d2824b851608ec0058e2a848f0c4c86a8474847701e4005823a848b029c0d8809d063a0d020d8c30f036108ee1d7858304d908d619986ec84670c4c33b42219eb2179403e4079801601e41098e371869086e3b08c271851082e7a0828b04162cba10bcf59021d084e0de80ab0845082e8128ff283ff12641d580f483f70e1c21141f1861e3c820f7c42307fe3c820e7c4631121027e187809e8317062c2d141b99e8239fc36e90e50b4a017441b41b1814e0e1a0d7c42301ad067e21181bc8317169428b8ec0830f12bc8278f3c82f7382c771417184ae15dc0f7416d81f207ac01240338e4200cc0e48bee806700cc13a872082970eb46c341499b1602e20a3c31316ae11ec0b9903c8233046467341358532330a091cd290532342208ccca7089a338207ac48f09a10316026875a8183441c56540bd8fca105440740b9843e326205bc3af169502865fb8c1b09d6305a044c0891885027e382840a8113317c2758c5c80f3002c5ed4071861e0e32011c1c9034500867dd826c803f0864591401d83f6047a005c02301e60074091801d004603cc78a800b003a008c07981490c36007c06980cf20da150400c80b9016e35744e980991b9a02fa00ec02312d2008c00583a7075e022403c83ff003a166403885770a422d2c0d48be0803b008c04480790b520ffc00583af075a03cc00f84e31e4e169c514801d013e11d472a8af104da43547b98495019a0d840108e56803b002c011808900f206a42d480bf0016138c011808900f20ffc7938a290b520eb40d4833b0c12007c1d783e91b9a2c3c0e8801d092e11040d78af68113002c1d383af01e6007c27180b51ac603f47109095186e03ec0f286d300de357472b836480f3008c1d6801f001606a450e87e9142d01463528b208047007c01180fd00a2106c20180510836008c00584e30aee086403c86b706324224261866880f305b4028c023003e03f4028861b003e008c5aa81d7029226f403c8e5b0512067c6e14079801601440a48e231475014600f8023001606a402885a90296008c005801f00a2022403780fb018201e427180fd212a30dc2d483ff1e4e169c72b85071c6a0d842e88495094e416c12d826f0cda110c57c8201116902260058023003e01442d481a90316274a028c5b5143a06f429f80510abe166409a40718aee14946ae8a2880a3138c2bb82190186425471080fb0da61c32011c05100e2106c011407180a2002c271857700e201443f84071835202f2028c01f0016138c2bb81190b5214fc0de8f4b00a20c3c35b840b06324224261804b01de08642548e8106820b1415e8ebb0112099c03891111cae3c9c3c38f5080e308643338071030e07a447c408984a2063c0c688f880a304642d48a1d1e96007c005814701420c4c27f84f708fa03d425f81a90a7e138c7e4808904ce0a3c02881b90189028600581a9023216a40504147801604642d48a1d003e06f4793813593a613fc27185a70a261454793853f0aee1a741c8866f06c23fec24a84a72032199c58c8d908233002c08c816d03a2373413681a9179d046600585b5083606a40448146813f373427185771e4e2c3c4e9833d092e199a044cdcd0c8d007627185771dca25bc7a889d30cce026424a801d1cf5008e0a485b4803f002c044801f0292138c2bb85b50836046200fc02312d2008c20d830f0016022404f84e30aee08640b886b708163d2c18c90890986012c07a83410952417c15e82c504aa099c08081e9003e04d20b8c02302db106c2da40238016027c49f816d01e602d46b180291276008c82481008053138c084828b06ce0c8408040238016027c49f808909c605b407983ad075e0cec2da83ff036201146b180b51e4e169c08a893b0d5a395c28b808f0202008c150862702a200a40b8901112da128c58d8c088053074419d834502f611d421a80291e861afc15c8cd5053232da0bdc17b02621df20d8c33b1ac602d427190a91e0a0d8c1b08101007e042404b8495094e35e40328f2703a240447d784750ef905b604f800b02da0c640d8416d8016138c04f893f0aee08640d88495063e05b469b853f039e0d7c72b81150abe2cfa0e7c00b013e06c40b685a91e963ce450e8363021222d20d8c4e306c20d9c0848f27168a169a0b6c00b013e16d420083ff011224fc1f481b106be05b20d8c31f094e125427190a906c600fc084809700ca3c9c2d385070a2e14542e88fff036204c410841b183a209bc12d8268813f027c044800a835f2234719877f0fce0fb42958e590af902267ac81a9015602220d4cf5909c60d9c711832100fd048e187841b0809027e04f81490246106c20141498b52100a091c5770016138c04f8119947602f619d8f5306320c2c31f82a506c1027e04f84010b52) (q (ReplayFast.packedGroup 6 0x284019801d00ce01cc7ac80a280e7022405083af075a01cc0cf80d7015f15d408c8b4a81470f5c087406787ee02ac3bb832d1e9a028c033807a81470ebc08783d707aa3f0410580af06d6126475f4089806602845358088814301cc00e8c3480e716d4019801d0aea15fc039839307ee16cc2b0909301420eb45a58b4f13ae3d0c46d8b8a814315fc2c085751eb208642d9856107260eec1d58f910226166c145900f04ce354415e81e880e700cc00e8073011225c4051810e80e702842bf85810aea00cc00e85b30ac2424c0618ed10f6e0c647808fa309c60f541e7807281870074050810f01ba41f408b40a1806600741878f4d0eee028418791030066007410b408981e641b2019c0c501ae00740448033026a030c1d683af07ee15d408c8b4b0ac6275c38f40c38b6a15d41d683af07ee030c5a5842f13ae06c209ac08901e641f4019801d036104662858738818b00cc04480f306760c2c1d6840c8067022400e803300e20e0c02480a7021e0f5c05983d50daa25c41d78b4b015f126c252836a8067022406283ad015e16d41ce8325077e0464019835b068a025c7a18cdf0c46338208cc0c5003a022405783ad059a0e4c08783d704263f02062c089061e418a057c30f0aea418c1d783ad1f660b340618b4a814302841ad85b30ac2401c085900a8143043c1ea91110b6502265e4801d81123d64044801d00de00fc08c80f3016a3c6c6b18b61075e0544080820907260fdc12a82650742003c1e98247014e00cc1ae83571dae025c6a580c51e8622bc6734089815e007405080891f6642d2044c0a100d23cac05783f9026a022405a8d63020229bc2bc836304a21e22044c135014202bc1fb801d01121ddc0d74089803a02bc1c981ef063221d423a8a6f011104d605783f701423d3400e813507aa053e10d8a5e814302bc00e814f0aea14fc7d9867d0b06123c248849504d20dac050426987260f4c2378b4b0775028600e814f015e14fc2c184910cfa3ecc2ba838304d22d2c2b18475014109a605783f7003a053c33e8fb30a7e0e4c1dd82c90b06123c5fb8055049e36347a14077875e3c6c03b80f507a60daa126c5291e79091e19d80d6829f02bc08c83af072604d402083d7001e01dc06b41358dba045208cc01d17b502be5358e37003a2d845ed402980a604d466e401d803a0424082806f00520fdc2d985770ac2401c8498f270b4e1edc8058033013a1264172833d00aa094c17981188067029c8914029803a01bc08485b30ac2401c8498a6b0139007600e80f31ac62d842a081fd072600a40798d6316c21b7412783f70a823c6c05a81ff020210bc4eb801511b61b7a014c24b109216ca00ec01d005208640ff8dff06c6091c014821903fe092c1c983bb00663cac3b683aa806700a41c9821903fe092c122801d015e16cc84985a70ca600cc5ea40298052030e2b085b28053053c123801d0ede093412880c3005216ca128c4a109320d9a126c14f0ede041c12785b30b6a166c2c08055167e10bc28f83e7060a0b920a7c14f04970f5c08a414f829e091e2bf85b4829f007408a804101ba02ec1e8800f20fa04040348118803b007410c81ff029e40bc2d941ff8b6616d42bb85610b3615fc2c08b3e829f0e0c1878f4d003a04541eb82470a12143c0ff85a7029d091e79b801d07260e0c0f78ebb061e3d341b683bb056616cc7938bcb09d22f62122c5791d5d0076187801d2249003e2bc800e803b103453585b30b6a017c382857f0b02444416e83cf1e1e00745378638803b411481d801d0d71003e129800f0a4908ee18c885d06c10886807807a84271a94136420b8a3a14845a5420594d207ee2098a52818b352c3998ebb024a03120f7c5431ebd01de05a83ad059a04045a5807709260d020eacaab197e0a6c67c41479486051a023cd971b32011a0d8c1b117c5073e7db810e837307240e6883a83632c045ee419f96c62d2c24984a50671054605a8fad03ca04020a7c57f0b55052610c906901863bb4794877882332f2c3f98bd8822f2d0461840bf895a12cc4484079814e396a005c119017e01e400584e31cfe045c18787e306ee0df41108be703aa15a208cc00b017e4094145807909c63edc73f8117061e1f8c1bb811902123b445f34147949a291a08cc5e51026043a08bc0bf00f2002c33a850709c603cc211840b20b2125418c8583035d02fe0058079017e100c079910a817f01e408c800b1f6e02fc08b81470e8e39fc1198148828f002c05f81ef1439045e1058b39022d046603c83ad001602fc079814703de03d42cf85a50232108c7fa8be71ac63a3c7108f7302de1b920a3ca1d017d04667a081d0822f3d046f540bf80f203cc05f84030016442a05fc117017e01e43a38119001639fc0a381170291046600580bf0426020208bc0bf00f2002c7a08ff31f6e043c5978b38817f01e405f83ad001639fc08b814701ea16946c58be701fa3a3c6ea814e822f01e405f83af001639fc08c81170cfa40342c1848f0b4a02e674780b882330c4c27f833d03f5045e05e80bf8016045c24785a51e8239fc05f8119028e130c6c586dd029f30245f6888d08da1dfa08cc00b1e8239fc08b848f0b4a0a2c05f8079016a040400d8151164e09c41d783ad029e0c3c1c3833d1dca067c33e8c1b039e07344168119140d067e7158e7f1f6e) (ReplayFast.packedGroup 6 0x2b2c271830b0aee0c345098a07130608ec14690db012e144c4338f8b0a5628448778113097e39aa11dc4671306433c11d88d5062f37a427e8dae861b2b248698aca85930c2c5658ac9158e0b2426484670c9a197c6d4888e861705a4186828d06162b2a186cf2702d10c2e5018ac9137e0b0448443059592297c4478955099a12cc0e6852f0d450b060ef822f0dd50aae139848103be0a6624283c302b50a1616089ec84d32b2456682ab159605a4142828b04d20a6217ccacb08c2119c457875d0ad90bb62339080855705a4142828b21d9069626081a4854f08ac4ff4285959a05a4142828d159209a456590ed053312bc294857d0d12193c164428594062b245658529095e15f4340838905090a4e30384dd00e5089609e8224850b242470d89be83cf133c264891682d305a456741a5858a150c85d4169826a05a40d282650a82079c2d98d3c83cf04d40d2816904ca2e5c0f181d102422fb20d2cac912aa0a644474169a0862ab45648555026a069404f84cb03ce0a1c85680d702d2163c34986431ee20a4c57989cf0bde2b2a0b4c28703121c5c6c78319210e372c0b48ae083cf2b342aa82a6834b04d41428ac901ae069456684cb095e079c2c785ed0555079e265871712aa223c0f383191b1e1a246e581c115790a165648acd12aa242414289be85c7347c63c83c71a410b8682385dd1b81009e85c80271d9d0b760e1802e80670c5c01942c9955a2b1c0cc8a5e8467144c11942c191d2386c4cd42bb9c3a15f425d889085730724147c467052109fe0898fb71eb22f2204fc09f00162b22134c5b5204908ee4c1827911a906f621980cc813f027c201823b037a16cc7d9808117cd027e11d81bd080616cc7d98f13013e0a3a11dc1bd0b563d2c134827f0e2e2f9c61a87e30dfa03cc313823b06c509a60de85ab1e9609a40eb8e3717ed08ee11d8ed0802719bc00940518af20142157c26b185d0ab60e48dec85271a442db8292850b0a1429a906485573ccc4aa42a792122a8c4474299a13a26fa149ce1d15890a3e5188bdb1e361d8a140c5711a1d09fe2d88c9684d3223c0e68ac884bf2bf4089424b893215641b542478502343a122ccf3053a333a11fc23104561f42119c50b0a42147c387421f80c6017c10f41038d4e040c4da421f8d8e3c9210dc3b506123a62109cf5504be063c3ad420b9a1a0a6467841ff9f6e30ba0f3cd49159906be34986430d2a3814236869b0a46121a0d6c46d0d3504d609a8aca835714541d941a781563c4a02ec05d1d1506962aa8557136505be2ed8886829314cc79e4139814e0e12036cf5900fe41dc0368366826b280c38189be825b272c3818a0e81ff2b8c511870313b5030e0f3812c818300d41948b24817300d417c82ed176502de01f804506c5029608a824f021d01c613d8980804309d4476401f9b7a243a00ec01d003e10bc01a82b3004208cc5b180a9085a10bc09a4021803e00d4159842d092210bc00e830f015a04e401081d10c72432c834821f16d1008600e830f1e9e007c01084770b664412010c139085a10bc2d888af1785007e0528561003a074476d8071003a02a400f8575004202942b080b70a7e02e40ff8bc88173374c2c14071803e15d401080a50ac202dc29f801d00e2130c0d581491b6a2f22052c01d003e008403885b31f6602a42e48bdb075a1d8c4c88871073e2902010c1a50039007e00e904307f20fdc00f873502de00fc05280ff00e2082c00e801f017207440d38020803f007c82185b5003a030c038836307a60b8411980c1178a326405b906917b503061b182e1018102e600f85b50d1e00740618ef3003e410c2da801d018601c40d7836305c208cc05c816d81522f9a061c01f00e200740d680c302d906be1278d610d060a4a00fc807003a410c1fc83f700e2007c01f80a50e6a03fc0b781af041741a424583ad048d06be00e801f1fde0fec010401f80e2410c2da801d035e41a400f820b0a822f6c59683ad16961d8c1e9821b1455082e1fc8d6317b5007e8348393003e150436e824b048a09b200fc3f905fa09ac6b184f104a6092c00f41af822606b600e826d050e07420d5c4e503a1069623b8a6b1bc61032038c01d061e3f2c7a7831900e2130c0d2902f08ee16cc1879104834b15d40e88077834a06b42544071900e00741878fcb00ee01c408a80c3812e074203bc01d00ee16c42cc81d11d6a09b203bc01d061e3f2c05680c31b6e3d3c03b90430466362c74781ae8173362c05c4077803a0c3c7e580711e9e410c1fd801d0632043c834824f00ee2f6a038c01d061e3d3c7e583d107ae03bc1ea80710aea06ac2928f5b0d6a0c641ea820a835714fc2064071803a03bc02086e1061e3f2c0d5902f0b62084c20680711e6a2f9a109c01d061e3f2c1ea8f4f0632082e52d81d083570f5400e830f1e9e3f2c18c81d10356353a0d8c3191e0105b66ff8362815f072413f40718ee20fdc1ce83bf00e23d343bb83451d7a0c946c58809043e34c431180a3101d01c61c9867d1f6614fc038846f07a602bc1dd40719f6614fc1c1816d00e106be4578c98833f29bc5ed416d8b06029c6974135915e2ca208bc11705e5007600e8806822f143c10540c581ee05b2061c1691b55028e25a88a68143150c3ab40898a2a08fa039c4cf1f01019e29e8a9a806709e432a401d8112))) (q (ReplayFast.packedGroup 6 0x2acc1558ada83ff089c0ff8a54844f16a473f8f41044e097415c865906462ad215cc9c7138629c44d8425d91ea29e44d285bf150d089e52981ff94ce19644cc40338b5239fc7a085731eee3ecc2558421001600cc532415b8302060c4214033921e225451b8adb00662712042c95d010a255a07fc15b01fe2b8c0e7c0031389056e0ad82c882df258444d850115b1056e0b7815b1b421a4430182771d12225c001885882b71554265887704ee36546a38e88815f152c2ab89b880ab43346c5403b86de12c2011c03b0046283201dc0230076027c0ad858d015e3d0402a8145151901567a0828d1e4e24bc04b81cf06fa0dec20d8054839f424c28a8507051a3c9c04b836313a619bc1d940af813e056c01181cf04ba0ae405789c8839f056c011803b013e0af47b58ae5001607fc113837d06f60154768826d180a04245f0405589c6179403e81cf00aa404c08080b50435089e0ad8023059e027a0ffc2bd218a0b3c0ff835b1da2116c1138e3304da2fb20ffc26d065e07fc087432f834e38cc0e88bec859f2b94005841e815f19644988ae3015e2c2215ccaa711fa26b45508df3154909762a28aa711fa26b41608aa4839f073c5e442279d921b820adc02302b5061629b8afa805b0d8c016810e82b72ba48898aec8047027c01d815b0046061415e82ec830b008c1978023030a0a348498f270a92281c505822705323e7c1674185804611144c08185044f10544f44185845e14a479e86870d16190c30a8bfd140e3c9c138829f044e072441a402384ba0ae449783771e06061455a85291566008c32c82c111e5061615c8f0301060ddc497825d030a14a40ab89c50047020c2c6800b1e7a1a242f58023117e405c2124023830609d4011418595c60614209827311f6060c26781c91c1a386a15cca3b04bb0af412e8339212615241468f27088a055c20a85291326265415c8f3c857b138c2bb83771e061abc71a80b7012640fc15982bd0cde00d42af8f270212107c1d583ad03d20aba12ec25d06731054517425d888a10540ab825d1175055e139815684bb09d40ab898e82b70974507825d0076027c0ad84130ef5056e0ad892f04d3105451e415b82b6245212ec03b013e09745048269125e0c7e20a8a3684d32acc2aa826909fa3c1c4874269a10a271212ec03b013e0974134831f082627ca18fc55506721dac6cb86910b6e3cf429988d115462182134c25d063e09a419cc92f14750cbe20a841313c5097612e89f9065a1a442db82ce865b15540388d9684bb0c7c2aa827704b90c7e18f86810b9e26c218fc4af08523dbc20a892f145d0bb620989f4859f387420a8a051c7e279215cc6890c9e0a66264846708a2113c09e82cf0d3d09a625784291ede1a0469c84cb0aaa09dc6ca415ba136105456c8e3f1479055e294815a8283400c4ae403b84d200ec5068ae502820a347938157158626ec766888a82af055c5748adf0332192c3018a1f1391055e53a89a31d9a21fa0a0c91315d20b044e4403b84d2055c4fc8ab3095e05041468f27156a14a480186890d0e193c32182b9099a2ac42338451210200ec1764141863e1cbc14c8ab5065a1b3c368814112050cb625790030d1219440e48da715610c7e26e855f02d223fa176c6f702810ae652c82ed132d0a663978a5d11ca0ae452c415784d2055c504831f051a3c9c503829905a6282c4c08467045e3baa18fc4af1416234c4c0900304f207241178e18853312bc4f7897d0a521c4a0abc09f04d20a647a08e7f05a229944e2815715b50a6614c8ae30a9e14a44e28155045e121424081df04e617ec7ca42ab8b7e271214cc00b063e14a479e86890d0e193c2fe8299051a3c9c19681990556270a196c5291e7a1a1c321832194c60bb44cc42998a523cf43448651095e0a6419085291e7a1a2432784af03323794486432191ce298c2338780853314a479e868107121a1c2fe854f0ade13742af8f2704e2140c19081df053219aa190c16911810c7e2c68321051a424c79385070a2a271c5338add063e405c56a8a8b1c8e11e2190c32114ce0c8e56e89110b7e271a190c4dd0abe05a448842d1801610820adc1df02b5061620989aa82b7056c24241578b7e243a0a0c42b0ade12bc29484670a9a3cf414886890d0e193c328864308a2113c276856702ae0b441a385c3091a3f142ec8183030a19640a0431f8a6242ac0aa864a861b345468983c718e509a61348ab913f22ad400189b084d309a4164c12d15d509a61348a0d22262ba2134c269141212bc16486910b6e400c50542c99b4227aa134c2770aaa09745718a650a52135c870889484bb12bc2658e7709f214a444b423b88c211b46c58ad883cf135c20b8fa482b712040aa83c30bf6056a0b4c2750df1027e0b4826904760a2c04f82c91f463c9c28a81e71b1e373423b902921dd079e56581dd03c6074418f82651af209747d88497031e079c5498a9111ee220c4d382f984f2120a0f3c1e321120c340f382f921e613bc32f864d158e26fc3468908863f2b2c0ee8237127232fc65a8321063e23dc13c89a6864326cc13c8900863f32f41e383c518c632e47db866f0de90c162978f8a85930b24565816904d208ec1459049155a2b24563854f08ce0c12186c91915ea28fc4e6889d04f20c2e26a82e0859305a411d828b1e4d08ee0b482690592) (q (ReplayFast.packedGroup 6 0x7c145902503f63c9c2c68145007501561178224807700ec4608911121e24340d4883c8077028c02a852902821a2479e803a828317ac3288b0d138a08ec44a405589aa271c5718897151609e411d82e10bce16e451c85b70cca0152051cadd11260b3c4e140138022008c11b8013187209bc0fd88a48027027c00f801100463e8c28b828b0a923c9c13781fb04b6004c0518140835314a47c5414183a208dc0c5890f1e8632ca051c18b05561a1c2fe8643014605042948bfd138a079c4ad4141938e2b8c0ed895c81472b6c4e189ff12b1004e1bb81b10352004a00fc0230022050400f81fb1c66028c12688cb125a211c1cf8930849b02bc5cf86970c2a2ba438489c8814738cc0e885ad13c22c441178cc319a6080c621401f8146008c00881fb003e02bc5cf8aa30d2216dc134824d112d028e008802303f6097c48a401f8146007a0fdc287012e07ec6c7401f921e23fc7b785ed003d09a655988950aaa2a8a00fc5551b2e007a12fcaeb13960b3c44d41fb88ee097a0a0c14100460a442d6823718722b944af89c9099609a40fd4291828208dc588897b046216b41378cf483b708ac0e48279027e0a7c2fc8e0e8283076c04f802302820042134c27b050e33f20c5c31f126e08bc4ae414184d205044ad40af8aaa02ba0a0c4af03161a442db814084d314d413480af05ba1d0c5594269852209a415d801e8523155429a84af09963ccc3a1868904e2194405181890866363c27381c10b7613cc1b68dcb0da609bc7d841db8b5a00440ed8022844b09e414f41db95ce25847998687046e115c5ce8d071572115c2fe85350ade272c2ae81db052219ac19b83cb04490a4632185fd0aba076c33583c1079634fc7618279126509a619b892f027a0aac4e286870bfa3e320c5d0b9126d028e13e827b1181028609f827903b608ac2ff403b8a5215f425d8894803f155400f8b9f118d0046011801105163c9c01d8ab715d22b7c5348ae51132132423381990c5e36a201dc011013e008c145803b21263d040c484331b86373428385170a2a03e41488f2701422ad4558818b110d02862728f270b1a028c532874f15b62b8c4e28895028a0b4c117911b15123bac344846108ca193c5698453027a06dc57c812501420092051c58d0016028c2948f3d0d121a1c32786510c86051419084cd0332224c4e18a871f4221ec2f78461055a09a2051cadd028a2a2c2228f7107662b54159829501450a460118011007609bc6e1403b813e008c008828b1e4e00ec47f8ab5156214a44d88dcf1565062e2948ab308ce44aa01dc28b1e4e00ec0c580f703a20a444878ae3112a2714167c529221d0a460058f4319c633941e383c518ce3384072806105d100ee167828b1e4e163401d890f15b62b8c44a81450386446c26d842b02fe2a2434485bd0bc2193c51b8eab0a8e049c6a58ad280770a2c1678f270b1a13347a1803b06160a44230846d08ce2b446c58145150d0c2e1458f2712222b7444b89c7068617a411d403b9e86133401d85291e7a0a4434484670bc228d44499109121900ee4888a390076225a167c28b1e4e239c5338a630a5226646e78a64855b362c56842699472066451a423b84f213546e041e784f235fa008c5ad0046079c5348ab7047607941348433050e42dc07c8899055a2bb43aa8ae51b421a54328801108c21b9c56b846d15d10ab6576807f139209ec606426995da2adc2aa8df514d2244c2ca869515da244c13e84d71c4a244c57281c90ca217ac44c81d102fe379c2598b8d091a0d24861423b95da37d455b8a6904760a1c0c4895f13922bb413d82cf15c908ee4af8aed14d2135c0fdc91313922bb41568ae483cf079c13481fb08262a3a0fdc89b03f61a1c32189cb15d614a4840823b15cd07ee88d8aea83cf008c2d6832d03ce07ec2098a791102155420b8aa311ea0a1c693827b1349079e197830b0d2216dc0f3888722362ad20f3c32f06161a442db86950ca2135c0f380559c3a12bc801889700aa2b52185c4d706150cbe43b8999065e1a442db911b14cd0cbe13d8fab14c90cb645c832d082a21bc88d8478865b135c3408d390617368418543239b4224f455a431f84623f32185c5d513610b7613d89b0857714d434986910c8616dc73e82bb082a104c443889710de22042aa8f7917410b3e6d086930bfa1a54314855509ae37b470781c1027a3d5c0da8adf0106198416984eb06a50aae18f8f33082a250a0f3cae3112a2b945738a650a9e14a425d81e6825b3f046b1805921c900be02c825e8047027c0118033005e03fc2d48f4109c6167c28385cd1cfe281c2d28271025a27a443488d706162612096c4c910ca234c4f282e1130103fe017812d1402218c4fd80ff13f904b60178a0f005e282c5048865039a0cb434b86150e122602017c09f0066008c09685a91e8239fc271859f0a0e173403685a504e200bc16782ab121e271416e8894859f28dc437898f11ba120c51a402f94722b8c4e38911112e223401742bd84ce367a096c12d15c60ae638189c485573d0c0e88bf684bb2f6c7d68be6825b0974381812d04ee3f1c34886031d12216212ecaeb044f176c44b40338046027c01982271412002c2d48420844f00cc5048033141e282c0ffc865073e260207fc39f12fd00ce011809f01fe16a47a08033044e07fc2d48e7f121e) (ReplayFast.packedGroup 6 0x8dc76c81e681370f4c70b40778026107c1fa8ed9001e04348348c2f015238e42d681d105fa026c2618f59063a01dc089410d8026107c1fa8ed9021a05bc11b8c2c82df004c20f83f51db2043414e8c2a821b08dc0868013083e0fd476c8b46821b036c009841f07ea3b6445a40db849e099a049cdc701b5023e17d83710c6a0752004cccd19e231d460f8009195900b62d9800f801e00b4086400f802615840078fa3205e432c08685a9011e036c096810704ce158406d8237179e01a40f88e9f1b122d1a047c10d0b52004c2b0800f1f4640bc2bb83930a7e3e4404781070e620f8410c8f0d1fa9023e29f8013072615842bb816f1f82402c1f0810f16420ef4047809306b6261c7ea416f872608dc2038c2f185a00741188ae2821b004c2b0800f1f46138c817826b0b6a043406d8c2f02122c1451d410d8026003c2b08fa304d640bc0948fc1020e30ba06fc46708da2472007c0df001e00b62d48954801f003c06f858d02dd003e06f80130ac215dc1c9802d0a7e003c7e0900b07c22c84492911f1fcd003e016853f0b52004c1c980df0ac215dc007828b076e0e441dd81cf003a258a007c02d0a7e004c2b083930b4e043424c800e805b004c1c9856102523f042da83f5213e00b420f83b51e4e0b7c10d810706662f2206fc1a5002615840b880db01be16a4865823703162f3483481e318750696009856102e2036c096417181be004c2b08577072614fc0b88fc107c23eb4590810f0f6e3f520b8c0df0a7e004c1c9856104321ae40968171001f15847c885770b4e123c398800f0b1504b611b818b1859043600985610349037e13780130ac204b40fa81070b4e127c0828fc1008216d42c680df04b60314150820b03b6106c11b898b202e04346798c1d069e08120edc20b179e0efc20f81a70666076a105c3f51b89076e1928237202e082c086861d19d5037e09681f51f82004c06f81da83eb04b47e081f505160aba0fac0130ac2044c3db8bc8825b16d400985610b1a04a4096828b04d6036c0a28237021a31120f8c56107360f8206dc0d301a23b6406d412d846e004c8658561022204b408a8dfd0f6e079e5e58bd1052e2f320edc26b020201a45e741d585f60fc20e7c53f21123f243f5416fa02e252a094cdc70b6900b61c987110769004e009816f005a04a401141bd9a3a0f2463b41a582261edc0f3416f805a027c2d4801282530a2c54e85a50a0e12f2086c22b046226aa050c55b09aa0282057ca25115a2b8c49889dd0e6e2c2204ac52f0459004604f802300220a2c2d49024810b073c504405780fe30d2017c3c5079a31d2016c023002200bc016867d00ae3ecc695848f092e0214057809515c62b4c4ad82311dd204a40d88287157608dc64f4095821a0734296816f06de2fdc60b81bd015a07c404a416f9472250c2808a32821b298453389470a022992057c84d112e21dc4438891112a08c429c846d082e2a62042caeb02de2b9a02bc011005e00b40fa867d021a015c0d280af03aa02144a841d5815e073426b81d5156a2abc2a5893483ab07346d086950d2617843218d4d15aa04a40c941a580ae2984533894714ae04a44a6823112a63e3c0fb4057929629e45298a8b150a105c19186930be6015c4d2410d909a225c43b8881110e14ec2a583eb0462105c7508322815f2b8c4ad8ab30a960fac3388d3e805f008c008802d005e04340d28237015e0a1c727850f076242d45fc41a5802200bc04f802d0046051408681db050e393c28785230762162c85a8a8f092a0a0c5e780c51ac63eb46f782b100b21bb420f410d9efa07441488c8d046e0aac0c59117039232ca017c023005a0694143802f021a075483482ac83ab008c01681a5005e04340ea9011037a062c5f541d59796377c0dac18b179904361438433036a3d640868fc101ca11dc61541b5979206f45ee402f804600b40d28287036a07547ac802f1c6d0756011802d053606940da8287055240440e082bb0556075215dc1cd10b209ec5fd822b0c810aa6112829705510aae5328417156506d60e082870866062474d823705563d640dd81b5021a35f402f80e485570a745ef41a58046074412f81a5049e0aac156ce3700b23bbc15642ab8046093c0e8812d1795069612f81d100462f746158f591f82029203fc07f20fe020200cc01b0032069406841bd83a211dc0de429b80460aac1278237053641a471b8059055b358c45a429b88ae08dc5e68d6308ee2fec14d8bea855308dc5e641db88ae08dc0e882a903b638dc02c8d6318750aae14882870bea079a148c457046e07441548c7c805b00b4011801104ca2e5c0e881e50a820ec4841826997da097e05181c903862252126c00d10e507ee0e18888805b027c011802d002107d657589cb03ea2a3a0f3c1111f822f220d8c83d121e22cc48885011215028e7a1890e805b07ec05181b103ce3d6483b90b5005a107a11dcfed179d028e0fd84df0af2028c03681e783b602be11d80af03cd08ee41e88c1121e427445942259792093c5e841e7973e1a5c30a827d0316198c14f8f431129076e0e882370552115c5f541b189860ddc4588e610cde3d6469640a389be130c1bb8b051ad23d647a940118046004400f828b1e4e07ec0518141122506a6233822f04f20c5a0a0cae515d2272456f82f91131028e0118011013e)))) (q (q (ReplayFast.packedGroup 6 0xfd401180ff1f66351407e81b120ee02a4040805d0e3e202a0d8c3f5004603f407f8be680cf18ec093806681ff16a429f83f50496003c07f81b104ca07d45cb81d104d1092e2d488111016203414d87968363003c38a80fe8087010c72440e78022007a021c04307ea18aa021c2ad0362039c4968e3f124624c4021852b08da0acc21c82951195039e15788d309860ddc0738f311eb2003c12541b1855a06c42d4884683630abc71f85ad2112234c13281b0855b15ec2d6801105590a5670286790bdd092e71f8377063213641b3902d1ada126c24f824b10b9037e06f8295124e11b449442af907a243c4888ecd1181037e49080df123d0ab671f890b06ee3c0c4888ffd06760acc4e8890e85570cc4195817485530f241e38d0082d705ac402428385062042038c27700e1093651288d9049a2622151c8bf02ae23ea14ec17d093e129c1f281a2849b06a4503400d801a175c126429b873e1f2214bc54b151506f60379060805f0c3401781bc85230e4c84f428385ae1fba069c5291b7100ae01580d2813700ac04d40518056014212dc02b1c95094601582ee822f00ac08b424b805625d211fc02b167d08ce0158b20844300ac378421f80561ae2044c02b0111086e01582f2843300ac1f9421780562c0a105c02b0751081e015820683cf00ac35241918056403a0c2c02b07b105e60158ebe82ef00ac19a4175805612a20b0c02b0a49051e05c89c4810b021457140d18a820794068411d82ea3e22012cfb1004902160428ae6823327c447882c1134504367788e5481d7072402a40c7828a1fea060d017135502e61178ae28123356457c8b1880ef405c3fc404386ee01da01ec179043d00d62678034806f38f40c8403584ea3602015c0350056096a01ac10d11b600ae289851f006e010c02281e7012200ac20d8f9116be0e7401a8325007a058201ac091006e12640248045094200fc1b5804f070d00ae28c823303ce01140218041006a144c24c823f007a00ac10d869907462dec37f402b817200d40158bbf16b208645d94091806e00d41598b630122031c7fc80c0818f10b421787270e4a11943914091807e011417a803505662d8c0f38bbb166e0ca4466871a806f00d41598519085a12442178037023216a423a809101d6106c11986df0442086c1d18217177a04740a38f75059a0e0482582ab20da073423b80c6823b14641198411043503ae01b81190b52024401a82b316c603ac0868147044203041948ed117720474128821b07ea0aac05481cd1711047601a82b316c610440a3410d885e10b423a86de81d710bc21684750dbe1464119803505662d8c10d8147074603aa01bc037021a00d415984a1092210bc21881771eea04740bb8325083606141ce84010dca054c0b041858a26147c5a680f320e625c41f3417788361284187817707ea2cac3778ed10495058601a85c11769043601b842f0862043472b83f502c1051e217842d028d04367ee803505662d8c28f842d0862142c0b085d1073a00d408680c106523c345b2410d806a0acc5b88b63085a10bc0868bbb028f051c51b410d806a10b4217810d028e2ecc5e082a3203a186415b4177830a3d9a086c035085a10bc194810d148a292c31682950c2e0da45d94161806a0acc105410d86520dd2075c329176d00de28c8233006a144c28f842d085e11d41488283021a15640b08177077e0f841bb80eb030a1cac5df815305ee0e8c01b410d8522144c28f83dd085e10b423a8519046625c444f89791502043436f4185885a10bc0c2821b0b22103c5194283806a0acc5b18282852310bc21684750a3208cc10b821b0dbd0a0e28c82331475096e02280410a26147c7c890d9113e1cf211fc82503ce0114020842d085e1d043b28773052a25aa116c0631d390886216842f11220a5445188a0843710b42178a95085a10bc54b4037806a00ac5df8b37006e3f1210cc3a30f05085e01a83a31691082e5b18a3a840b013c024838c83eb036c2c541f1802e012c06741e7809e18020edc65b19d107565ef81cf847e1ecc11787ba836b06d42a88557105d06d63e8854b0fa906ce0eb8028834b3fb45ed413b80c21bca08ecd6d05c9034e08e8d930275034636b8262804b1da407c802480a30ebc028400f846e003a009c4c31cc5003e068800f0026034c0588fed17b605c6537842281a703440698fed02e1034e06880d3001e3ecc85a881d180505c60078170831701fc61a41718316313a069c26f001e062c67a40d1801e062c643407f80fe3ecc06980d100b240d20b7c39307c5031606286da825b22345714093959e09dc5014077867621747ac8b04805b141c28683e0801f00b40b7800f17c230bc7e08216801f01dc20d801302de003c0968fc101263f8c088810f07be14442b180a706060d6c2d6894106aa10741c38581068206cc110412d825a05be00785b300ee003c009841b02de05c47e08fed1ac60f7c1c991190b5a0ecc7e483b108dd05c603b816f14de2f3a0b7c0770836004c00782fd02de3f047f68d63016a024c7f183df0726018488c85631bde16b41d9894105ca1604052835921ed05be0b78237036905be5378076821b104c54a8a8881b7130c85a4077805a004c20f83f51db20ff403b80db1bba06d206dc013083e01dc1fa8ed9021a2f2406d8bce821b004c20f83f500ee) (q (ReplayFast.packedGroup 6 0x13c11e8719001e00fc02080a50d4d005600b8015007e010404b81010181025e04b803f00822cbc0e240978b6601f4022803f06c601f4022803f029d01f604b903300960124026804f01be01f41c580af0e32093c05b85b1009238dc60540b78092013403e804f0716037c04b804b0e321ca4057800f0b66161204bce2101bd01f606f8e2101be012c024804d009e003c2a08719016e093c03e83870762007c009809703e2315203ec0150092011401f8d2d00fa1ca400785410096005c2c58bcf003e004c06740df807e0104060c10f0d56012400a804d00f61a840eb81cd17b902e610d820e816f012c0248017002a00fc020804d009e03ec59787188153027c0e240978836092a041c1c9030d004e1fa824a8023004c01a80b900260084571808300220c6426184e30d5e15dc0ba8e8106820b14159889515a6025c25b867a812f07dc0098ae3006a282456d8f7f1e4e0a3412f40838022008404184e31c6a16a414d88b08107004c0e58ae2802300440418013006a40bc865827115c608bc04b815b1aed025e00984e30c222822041c0831e82097a041c021038216a412f828d012e26dc11690f080db07ec48240138042004434785a9219607442718561205e004c2bb81e315960774541853f00da2fb45ee8581047d010e2b2800e8027008400985610a0e173404f4013806a004c2718021098615dc18c817503a619d480390db0b5209c404180431d9a2352041d00704e2008433a85a921b6138c0e980130aee00d4261831902ea20fc021c1a90392133c117817d05820a7c50386130bd6194414e81a106da04f475184f48027008427186af098615dc18c81751d02004c5654035840a00842d489be80430a6401081f7006a28844ec8ae3115238cc7bf403583ee008401a88d7130a2b8c294822f17fe21a201ac021006a27143a6874901522b8a01ac90f0043010c14c84e3049a00d401080e680870a64271824d006a00840a482990182138c12680350042020c257804300220fd41c98143213e107c237836d1cd2149c79e86890d0219441c480df09da122426480b68183138c1268035004216340868f41051a030480b8273027e2a2a086c4e3049a00d40c1802183920082041c24d006a020c0e4810d038205ec0c1c18304e216340d182058d1e00420d1d017117e04fc47d41838b1a40bc8129017054623ca0bdc4e31e820a3486d80970e3a3c9c2da81bb0a0e3c0c6d69066821b020c0e08543021a0a3404b871d136e36cc2634149918604fc565410d810607340e48035049a039c0868845027f077c25785291ce1043604181c9039a20ca073c2731181020e0418271205e0042060c58d204a405c8038549006a12bc126857309c6030409f8231117d020e271824d006a00842c68083202e3d0412e89088107093401a80830d16185414f868107121a2432884e3004212bc0868da7045e04fc2a18149118a39fc07385b48293436c865809711c214540058fb7076d04fe45f8649135104362718021021a0a64464410d9c26225a041c4e3004212bc80181490afa13f404184890992090c3038651021a13d4230813f1b1611e209fc8fb0c922a7a086c36d1596107c00590cb07ea23ea041c4af0afa13f427d90030292138c01080830302225a041c5730486181c328848d09e60c54193836d1b962b2c47d804311c500862578573099e060c13a810d0afa13ec27e817b0042020c3038651091a430c18a8d9c821b060c26785730d121a042f586510712068c861850301060db476340b78492231201ac035002102be01f8045016e4444102403589c61a0c865824d03ee38cc0e8902f04e2163413685b5202e00d422584c9015e119c668810d196608bc32e885a806b04fc01a892b028623f209fc9d5028626b201ace1b058204fc30385eb0069039e0a180e680e701cc503424d853207dc1268a0b11a6281c0d48980849b07dc1268e7f0b6a039c0a182ec849b07dc50a8299049a15144fb814300210a66865801084630a64326865f012e08c46d3817d21e908e626090d4846310ac26484670532192c32682390cbe0c546c241f789c61844008412b87be00b41c9812b1cd1065e417882b0f461ef429782bb104212fc29e81cd096607dc0938d9108c208c40cb84891f0a1f52118c5df0bee1f520fbc52f046207340c985df0be607da15dc7bd0a0220ba158c2730fbd0abe0e88294838b1e6440b81c50fb61f2c156cecd159507160e2881b1596205c1cf87ca838b205c1568819038a1ebc14490bd15963c9c3e587b9060a20520e2c8170966073415782710f960ac440a84dd0abe071415bcacb0c260152158c81709062b2a157c8171e4e205456581a90f950ab640b81cd0af60ab40e885b505290ab62da8dd48357141c0d542a99eb22f820fec1fd02c10a6e33e8fbc852b310c6418cd320222fdc014824f167109a61548cfe838b05fc0e28072827f04f409f8db71611097634782d08153055c0544195897639f484781948497010470f417b84ea05ec010422b8516003c04f85610dd107d6132800e80cf17843288066838f132414741b1839a21ba07fc2310c81036e11585351bda0a7c23f8f990c1d02a60c1824907121834302864300aa14a424286592102071c35d408188ce22da02ec27b0f19015e29f80ff0b0e017413285831f66097406d805680bb) (ReplayFast.packedGroup 6 0x24e2c6808b14360994042408b8126022c3cb40938116286c1328505039a024a045ca1b04ca008c2a08583091e1a0c164808b0cfa026c05982770bb6224484882eb1eb902ce04d8a1b04ca07fa04dca1b04ca089c505409381fa05b414a408f802a0712045ca1b04ca04d42a08583091e1a0c05440898aae4102036c1b900d9021e06a826880fb08945e740658a5e07ca01ac0350f91018e13d80da80a30224028403d80b600f200ac015013d00e62bc813c8063012403e402d858a37242608faf009d004e03183f700c9001e1fa812a800b03cc0a5400198aa34845d28001000a0714003839d075a0ebc1d3900d1a22324404f8c0b016a01a41df802d1a32035c08083250636004c3118109016500b60a8809a800f1d9c002cc9102e2302a000c421000a0b8c69081c5013e0f7c0168d1f000a31e401c8c0b192201a401890370602346c17d86c50c6618dc2e385cb01b200040038dd9010e054c0ac8c2301e2237a018cd1f1a2239a41d18a82800b00140188c5501c6108404f4031800a24fc6484005816e448407780b7150600140ba83b4800b03bc68f80b7077e024c0028325011600c468d408b93be07740474005800a3464152830101de347c05b83bf08de0b1c2a180c11a360bec362863301163b4460540c1800a346418082a5058e11bc2a180ef016e1bec045863302ca302a045c0b71a42071461180051a320f6c1df80930b8e18f40458419192206742c681070182091a002c0ef1a3e02dc1df809305e21b143198621026e34440858d1b0062001456540318666302a002c10b1a360efc0778d1f05e2024c05b86c50c66188416a82a1026e344416c8637000a054c23581590062348c14a8fb502ba3282085c3bf012603bc68f82f1016e348436286330c420b6422581371a2218dc312814106e6054c2348d431a4503be1eb80b7174a0714648800f18aa086c083817c816f108407783f5029e3152059c3511845024e62a83451a4202cc070897102f6060c04f83d502be3464611834b0216041468d8d0f1df204e405b8092830725c40bd83f51f6d05ee7e08fb701c234845d2854102f6346c1a5834f1a32308c0c2810b02fb07e4140417b88423edc4b8854107262e940bd8d1907b6061412881f9159643a42e28e2a82f7038469083511846041415441759f821504734415f9a420d141a88fe11a31056667a815f02b232820b2cd1f077e31544b88c91073a39a403483ef206e0bec68d415b80923ea20acccf502b20594657843d1a45053e78a8c9082930c441bc803280330164065801900f503a62608543058a3ebc6c58d5b1bb502b62b08dc6807f04140744031861202b401840178ac23a5a00ad0cb1212005c00a8a13139a432c44e81e31efe2b8a00bc9bf007e00540a4886709ba09e40e485611eda0ada00ac00f0ac2005c00a81e68293281c0d48aca807f00fc4df41438c86187c2a084870a4610ea0a0c34b000904f61cb81ed02c1046623681cd095a178c093820d04520a7c30986510c8a42ca086c26503ca10ea068c0d121a202a2068c10d01a2043e2d48a0c821b3d043ec40df88ca119c50c40d18af6105450640cf80ae3b62050c49f0b3635e2001c8570006221201dc88115162a2401d80df13e900ee06888f5151600ec547854b01422a34551888081432a2c01d8a8f0a96034447a8b9f0d2a178408685410142220482383b1145900ee06888f50fea0a2c79380cf00760502050c0a1021b003c3fa40a181422a3c06888f504ca2a344408297154502860508a8281cf097c15740a19516028414587f48143034447a80e701422a32073c0e714f240bc5298a891e4e136c0e4828f150d028606888f504ca16a44a588810b42070c0bf8a8701422692068c0d10fe9040e0818a8f217a2a34846810c81a3040c54780d121962a34086ca7901ce2a2a081ca89110226941cf8a8a81cf1fd407383bf0af6007a073c3bf0fea15ec53c8a890042294c0738a8709ba157c79381d304e2269409f89f481cf14a40cc864b0b6e3cf2068d0bd001d033e54488f5151603444fa828b134a3c9c06740df9d9a2692068ca8911ea2a2c06889a5151200fc47a40d18b52269473f80cf83522a1a012c541035d004e0098024818b004c06840c18026031205bc013042502be0098102814b004c4d7409780261d6a03ec0130441019600982c2809f004c372404d802607a2025c0130db1012600986cc808b004c3654041802635d2019c01300c900561c99042802300540088021006629a40108a67095e119c294900322561a1c1bf885480670084531401580220084793827105160a3401984dd0abe005402040338f3e13742af885f12fa233c7b6861300aa27ba00ac0330029010608c8a74806705a409f88ee802b22f40b489a2802316a400a8f2704e20a2c14684dd0abe004402080330c0e0a12020c855107200fc42f40339eda22f415688ce802b16a402085a90066005401a80170992268445e897d10aa119c13a865c802b005c0208011002a0ab446782f913dd010686580a8807f0b0456540338b52005c503801110f229b40e68f7f1339005e009822a802b215441c81a910f9004e3a2807d083e0054009804b009e015c20440158026005400f86a8802b1aa4009803f008a01f41b18041165e00ca009c6a9007e0054020810f002607c40258049009a))) (q (q (ReplayFast.packedGroup 6 0x12cc0e6800f004615042b090cb0522030473488cb03b2085413a829311d9002607e80050b5215dc008800d005e282c004886b13120734117826d001e008c2a0856121963a5473481d1013632ca004c4af20061a2c30a800910a6008c86580eb11a500260e681c7140e13742af8f27212609c400488d2805f001450580fd0b520014008804b001a00fc056802f01c2150c1da87dd0566274201fc529007e3cf434386430f7e42042f784610fba362c020403f895e14a41368f3d0d0e01343ee89810a523cf43438643045e42042308d8b0f1e1f5c5ff803e809b190c2f7846d12fe153c0a1401195c628844c28869045e14a45ff911b11a61a1c068864313d242042308d8b01be281c2af90930fbd001e01183f5004215dc00780230a8215841c98291043e3a5473482151bde0b6c02680ef1e4e13740038be10022107a025c005021d01063f087b50fae0a9c01fc0d111a500f6139813e805f02dc05640119e5e0642006c3f50015002625781c9223605fc0e380730d11001600280090b5200bc010800d01f2004400781e5007e2cbc7ac8041219615840948611037a00f2020c0050082107c005814680830024002802f001a003c2d480f9004200440f2803f165e06f40c480a709ca106c75a805501f900fe7938021020a00fc8148fb700c20164174807b17ae2f1c1a88bd2807f003c2a082290aee158406e8179043e3c541e8804b083e030c0278a3a801b16a4004802f0222373401081131fe600345e4402f800a203411787c8802300bc1178011133d00be0088ae2801b3edc7e08561018900160048005005e01040068fc102290036002800d007e01040048f271f823eb47f68d63186e02b403082e700ca1ff2020c03f001200345e69069116900fe0068c2d001200142d48577007e41bc28785170466096c10b9007083e016411a873e807f00bc0048113001a00140ea402f807e003401780411ffa2f7a020c005001d00be006803f000a003c03780991ffa0164017403fa11a373401f80090312139479380411d6a3734037908d001a00142d48f9300a2107c1b680f1014e01540328a7b14fa2a0453f894909920202032c08719fe31c41e28c6a80ab15dc7a281ab016a0aac376802101f5014675a854900123c9c84685a907d2002c7d68ae300761a7402a89c500a2003c411405592e614a42b586730b6e350470e8945058a259a028c0950ce616dc2f88065024e2b9429790550afa12ac3428ad28083010433b8df708f501061898311083d00be6b18bcc801b08dc002c009005e0014793800d00820154028404183b607440208bed04062f2a020cee51c6d003600280091e4e003401781e5041a084412a80b51da61d1c84a804100da139445581be80db2fac42781da80ab3d1c7728e5b031213940db909501660532028c18909ca3d1c0dd404183a2076c5e5901117d50036004802f000a0034020825500ea3c4405a80af1dca38dc5e740419af2080410481d103b630ea006c0090312139455d812f02623c9c2728b19029a2be2002c0091e4e00340c484e5012200346e1908d09ca06242d48009005e0794020841f127e002c4708f59000a122c08e896f036d001680880050676253c51b4041801a3ad484684e5031216a401081e50aee106c02882111f6e2384046804103560aac376404180820032028c41b1b863ad41018f45008316340a28102801b00bc07c85a9001207942a0800d022a010430880c1043e43fc06e848f093a02844b8839900960f4420f8a6f00a2122c4b2812480a304bc1658a3a808300240068115005e03dc49f841f14de03947db80ed179900362d48021005e06f420f80f9013a3d64772800d0c220fd401ecf3f1475003620f8f5903a216a45e68005067600345f5402f83ca0024131849f005e3a3413f8110805f002475381e5158207440ed8c2b040631f2004c57704e20a2c028859b0b32020c144825700f230dc127825903a202ec0048ee51de238dc03e8bed0436081c020865b015a00f40178800801307442bb80b9048a036c106841f02360db402a800900ee2fb41e380ad00d902ee0e88237039e076c659408381c202ec76a807c80f33ff403c807d0436107a02ac177034d0146028841f05160a242cc859b04e216a43d6836d101620340e484cf01061f4c0d4882700aa184c7b687a0810714a40c340778b1a05142d480c700ee1fdc3d58529099e020a028c28b051216642bb858d028a014410c87f70f5607245cc405185160a2402883f5001607443d88c2b03861e7207ec58d028a00ea006c6bd0019033e067842081e30c0c78e40ef8a8207f2071c0930292372206dcc6918c90296253818f031a029206cc26d000103364e2846d0f9903061c9821e816f038474a40b380b605aa04dc1f90415024e6c582c5098237241a083111e9900666c584611a960b14265854b0cae14a434a86930ca2190c2768567071e0db41f483971b920cec1da8049003204bc066407f82ce01fa003c107000d01fe22f909908b900a60148be70052022c0c5402989861624045824f00fe41a471b8eef005101fe04581a480bf0c94045809317b62f9c0458d6300b2017c6af832500fe003c74781b280ff022c806807f04762f8203fc08b216a01fc6174093a16a062a045c08b0a82160c2478a1b04ca024c04d80230d062b9a04dc08b1015) (ReplayFast.packedGroup 6 0x1d9c565809f0af2094c12780f71d2a3e9c001901504122b1c01a8d4b08ce11d40914021802e001c00e809e8037001c00d800917cd006e00685f48033023c09a40178012302a009c111000d0036006800903a23d0c14a400d800e00241438020800f009400987d9001a00140048017005e071401e80071c92006200bc797039a0a5423b801717ce25dc61a4017a0d23c545ed4013848200fa006c009001900160098a09138a00145598ae302ae00a2009c749000a2acc0148ae30a52271400480130d0e1a0434585fd0c8634e430a804315ce005c54e880a800b202c4e2802315ce09ec0148005003600ec44a84bb004e00ac4ad83a115b6034c571402b80462b9c00289c5005214d403180890382363c5324027912a2714573855700522a8c4874023800a006c01d83930ac2079c0074005803600ec04280051591004e00d803b005238742be8ad30972004c51b401b882600a2009c01b005a004c6a58d8b02e60b14011869d076a1004578804f006d008e6c580231a96006c1628af10769008e0138013005a006c011849d0125008e162869d0045009e71f8319005a352c6c5817301d2137c013401b8036362c6a58173006211ec26f8e3f063200b4013c02b0af215dc01340318036362c1888e3c80372b246a58d8b02e600b4009813b1a96362c0b982c508f6006c0d580f30de5006e6a58d8b02e604cc00d82c5004600dc07a838100f500b66a5812f1b1605cc16284c1005a07bc1da851b072e011418980491b920d04055806b00662bc42008d69033500b66a5812f1b1605cc2a180c90196012401680e28027352c6c58173058a13042a180130062079409783a101d211ec57887590e960c4477d80a5012e08240ad806904c100c600983931a96362c0b982c50a8601041dc8fc10062158c23d830707bd00c616283930a8601041dc8fc10af2362c726803902c205bc03081eb0472115401840418af20e4c6a58d8b02e6150c5788563023e0582009c0131c820104013c027002101066c58d4b0a860b140098e6915e2158c2bb80408027011c1c98d4b1b1605cc23d833d0025011e0238d4b0726158c12881ee808f39042bb813480830e4c162854303de08cc734401990221fbc00c80470d0234e46d08040808f387440440199022011c257828300322032023c4150fc9001e2a081e50182001a021c54f173e14a42a9827b21023ac411785930e120bfc0b183c703c1010685c87c6804b00240124005800a02c2012c025000100fe0048020802f005c0028dd5002e001407340178ac202a2001c003002d007e001801e807b000c05e40358006035a017c003101d00a60018ae4804f000c1354025800609ba004c0030011008e2a1802280430364001c02100060094001808e8043003c01040258b66022a00bc0170b5d008e6a582bf00fd008600181c4802316cc000400d9baa039a001c003011600840068023002200ea011c00300ae109a008c0030002099c1ce802900060042010c0210006015c21040218006008404580cf005241dc5ed40218006022c006801100060af2008c05f0fc90036007808b0007000c006800505910036001800d04ca0082006c003000a226c0028003001a3f240088023209209c456c81e50231008e0018021801e00140cb401180060014573400d800a2bac001c0030022003440681f5141500460018ae30bb6000c44b400d80062b8c00683b1211200ec2a0895d004e271a006c003101a000c5718227001e282c0908b9703a204b45f64003801a22540088fc9001a009413b8fc7112211b405f86930a96000c0a18020800709dc7e38891017e152c01181ad03b23854001402580223f240068891017e0094017803d006a214a01ec22f04f618c201ac46d1dfa152c0868b970d2642e4419402f801e00960088fc9001a2244012805d004100960088fc9001a224423680bf0a9615041d8805d1f8e3d8434a8693004a06c4702810d056a2182008c011001a16047988865000a1c0c00688588023003c2c0857f001a2254008805d00472244010cf6101fe18c2008c79d0f1a42e434985f70f150036008800d004609940104023801a004401185410762202c5cb81d102422fb40e180a280470044010c00f101500360068a0900230e7c0108271005e00444e0850100450046017802104fa00440c480430f4900be03880208047412400787b28023004433c802104fa09c42a580710aca003c0e787a50f6614bc5d08bfd08c21f3c6c881670045004625981cd0996178432884ef08c211b400889c08047138457c8f56804312cc0e6854b1f8e3d840238695138211842f080119b22049c0c9400d800a1c0c13b81810022132c0e68fc71ec21a544e0800d1f91004600282b8801b12cc03340098b5a00142da4007902206d440684cb0a5244348708796800b16a400280fd001200345718007138a0ac40ef822f0aa220a4294815702aa17ec111880101aa02b2006c00901fa00142d4800d002227744568e1303021c1a008c0090b5203f4002800d138e225c2578e13030207348588606801b003401e801110b200340e681c7138613742af816921262302008c03d0a523cf43448651095e00440c081cd032a049c01a87c310f608743e08d4b0199004601e8858801b00343d08ecd0fa5003600680210022216c16080232196211a008cecd0302)) (q (ReplayFast.packedGroup 2 0x1c00184210002002c00f400180061084058800d001e30d40008b6b022d0036001842101620f5c008800d002500460018421001f2d840cf4003800e000c04f8015003a0042001c003000e003c2a0801b0ece027c00a8e950b6638dc834800d0196016c14a823d00a5000e003800f0a82006c00b80210032) (ReplayFast.packedGroup 0 0x50012000421180028003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23826 : (runProg 6 (evenMask 217) (s23826,get4 s23826 0) p23826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h45 h46 h64 h78 h80 h86 h91 h96 h109 h111 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u46 (R u16 (R u14 Z656 14) 16) 46)
  have u10 := (R u46 (R u16 (R u14 Z665 14) 16) 46)
  have u6 := (R u46 (R u16 (R u14 Z667 14) 16) 46)
  have u30 := (R u46 (R u16 (R u14 Z668 14) 16) 46)
  have u15 := (R u32 (R u16 (R u14 Z761 14) 16) 32)
  have u12 := (R u32 (R u16 (R u14 Z770 14) 16) 32)
  have u8 := (R u32 (R u16 (R u14 Z772 14) 16) 32)
  have u48 := (R u32 (R u16 (R u14 Z774 14) 16) 32)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23826 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5025 u15 15) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1325,Z5558,Z1325,Z1325⟩,⟨Z2281,(R Z6837 u6 6),Z2281,Z2281⟩,Z3589⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R (R Z5149 u45 45) u86 86) u109 109),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1566,Z5759,Z1566,Z1566⟩,⟨(R u53 Z2722 53),(R Z7334 u13 13),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3873⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5278 u48 48),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u68 Z1848 68),(R Z5861 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2922 57),(R Z7715 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z5423 u45 45) u91 91) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2071,(R Z6454 u30 30),Z2071,Z2071⟩,Z3199,(R Z4720 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5046 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1363,(R Z5582 u120 120),Z1363,Z1363⟩,⟨(R (R (R Z2503 u80 80) u110 110) u111 111),(R Z6999 u30 30),(R (R (R Z2503 u80 80) u110 110) u111 111),(R (R (R Z2503 u80 80) u110 110) u111 111)⟩,Z3642⟩,⟨⟨Z333,(R (R Z5183 u86 86) u120 120),Z333,Z333⟩,⟨Z1659,Z5781,Z1659,Z1659⟩,⟨(R u117 Z2747 117),(R (R Z7530 u30 30) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R (R Z4052 u15 15) u86 86)⟩,⟨⟨(R u65 Z851 65),(R Z5300 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1913 117),(R Z5998 u6 6),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2943 121),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4490⟩,⟨⟨Z1151,(R (R Z5461 u91 91) u124 124),Z1151,Z1151⟩,⟨Z2138,(R Z6531 u64 64),Z2138,Z2138⟩,Z3259,(R (R Z4919 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5068 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1447,(R Z5692 u48 48),Z1447,Z1447⟩,⟨Z2607,(R Z7112 u10 10),Z2607,Z2607⟩,Z3776⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5214 u45 45) u91 91) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1746,(R Z5813 u120 120),Z1746,Z1746⟩,⟨(R u117 Z2785 117),Z7641,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4182 u86 86)⟩,⟨⟨Z938,Z5339,Z938,Z938⟩,⟨(R Z1975 u110 110),(R (R Z6130 u10 10) u30 30),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2979 121),(R Z4608 u120 120)⟩,⟨⟨Z1182,(R (R (R Z5482 u45 45) u91 91) u109 109),Z1182,Z1182⟩,⟨Z2190,(R Z6702 u111 111),Z2190,Z2190⟩,Z3355,(R (R Z4954 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5105 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1498,(R (R Z5726 u45 45) u109 109),Z1498,Z1498⟩,⟨Z2666,Z7221,Z2666,Z2666⟩,Z3829⟩,⟨⟨(R Z540 u91 91),(R Z5254 u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1808,(R (R Z5831 u45 45) u109 109),Z1808,Z1808⟩,⟨(R u117 Z2845 117),(R Z7672 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4252⟩,⟨⟨(R u4 Z986 4),(R (R Z5396 u45 45) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2024 u111 111),(R (R Z6254 u13 13) u30 30),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 Z3037 121),(R Z4670 u48 48)⟩,⟨⟨(R u57 Z1250 57),(R Z5508 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2238 u111 111),(R (R (R Z6769 u6 6) u13 13) u30 30),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3531,(R Z4977 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5030 u15 15) u45 45) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1331,(R (R (R Z5562 u45 45) u109 109) u120 120),Z1331,Z1331⟩,⟨(R Z2292 u124 124),(R (R Z6846 u6 6) u30 30),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3596⟩,⟨⟨(R Z304 u8 8),(R (R Z5161 u86 86) u120 120),(R Z304 u8 8),(R Z304 u8 8)⟩,⟨Z1594,(R (R (R Z5764 u45 45) u109 109) u120 120),Z1594,Z1594⟩,⟨(R u53 Z2729 53),(R (R Z7354 u13 13) u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3877⟩,⟨⟨Z745,(R (R (R Z5285 u45 45) u48 48) u109 109),Z745,Z745⟩,⟨(R u68 Z1857 68),(R Z5866 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2931 121),(R Z7732 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4366 u91 91)⟩,⟨⟨(R u117 Z1064 117),(R Z5429 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2080 u120 120),Z6470,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R Z3208 u110 110),(R (R Z4904 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5052 u15 15) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1394,(R (R Z5655 u45 45) u109 109),Z1394,Z1394⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7035 u64 64) u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3684⟩,⟨⟨(R u68 Z372 68),(R (R Z5188 u86 86) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u65 Z1694 65),(R Z5787 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2752 117),(R Z7578 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R (R (R Z4092 u15 15) u45 45) u109 109)⟩,⟨⟨Z882,(R Z5304 u124 124),Z882,Z882⟩,⟨(R u46 Z1935 46),(R Z6022 u6 6),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z2947 57),(R Z7796 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4520⟩,⟨⟨Z1160,(R Z5468 u91 91),Z1160,Z1160⟩,⟨Z2171,Z6606,Z2171,Z2171⟩,Z3293,(R Z4926 u15 15)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5072 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1472 u13 13) u30 30),Z5696,(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨Z2611,(R Z7120 u10 10),Z2611,Z2611⟩,Z3784⟩,⟨⟨Z476,(R (R Z5219 u91 91) u124 124),Z476,Z476⟩,⟨Z1761,(R (R (R (R Z5819 u45 45) u48 48) u109 109) u120 120),Z1761,Z1761⟩,⟨(R u53 Z2807 53),(R Z7645 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4194 u91 91)⟩,⟨⟨(R Z964 u91 91),Z5373,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1981,(R Z6150 u10 10),Z1981,Z1981⟩,Z2999,(R (R (R Z4633 u45 45) u109 109) u120 120)⟩,⟨⟨(R u32 Z1191 32),(R (R (R Z5486 u45 45) u91 91) u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2198,(R (R (R Z6732 u6 6) u10 10) u13 13),Z2198,Z2198⟩,Z3385,(R (R (R (R Z4958 u15 15) u45 45) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5111 u86 86) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5730 u45 45) u109 109),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2673,(R Z7238 u30 30),Z2673,Z2673⟩,Z3835⟩,⟨⟨(R Z545 u91 91),(R Z5261 u48 48),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1816,(R (R (R Z5835 u45 45) u109 109) u124 124),Z1816,Z1816⟩,⟨Z2866,(R Z7688 u30 30),Z2866,Z2866⟩,Z4290⟩,⟨⟨(R u68 Z1002 68),(R Z5405 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2028 u111 111),(R Z6286 u13 13),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R Z3074 u64 64),(R Z4682 u124 124)⟩,⟨⟨(R u121 Z1271 121),(R Z5528 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,(R Z6795 u6 6),Z2242,Z2242⟩,Z3539,(R (R Z4999 u15 15) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5035 u15 15) u45 45) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1338,(R Z5566 u48 48),Z1338,Z1338⟩,⟨(R u46 (R u14 Z2366 14) 46),(R (R Z6862 u6 6) u64 64),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,Z3616⟩,⟨⟨Z321,(R (R (R Z5166 u45 45) u86 86) u109 109),Z321,Z321⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5769 u48 48),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u117 Z2738 117),(R (R (R Z7361 u13 13) u30 30) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3882⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R (R Z5289 u45 45) u109 109) u124 124),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u68 Z1863 68),(R Z5872 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2935 121),(R (R Z7747 u30 30) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4398⟩,⟨⟨(R Z1070 u86 86),(R (R Z5447 u48 48) u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u57 Z2093 57),Z6498,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R Z3233 u64 64),(R (R Z4909 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5057 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u32 Z1407 32),(R (R (R Z5680 u45 45) u48 48) u109 109),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7062 u10 10) u13 13),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3696⟩,⟨⟨(R u1 Z402 1),(R Z5192 u86 86),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1706,(R (R Z5791 u45 45) u109 109),Z1706,Z1706⟩,⟨(R u53 Z2756 53),Z7599,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R (R Z4130 u86 86) u91 91)⟩,⟨⟨Z905,(R Z5310 u124 124),Z905,Z905⟩,⟨Z1962,Z6054,Z1962,Z1962⟩,⟨(R u57 Z2951 57),(R Z7832 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4562 u48 48)⟩,⟨⟨Z1169,(R (R (R Z5473 u45 45) u91 91) u109 109),Z1169,Z1169⟩,⟨Z2182,(R Z6642 u111 111),Z2182,Z2182⟩,(R (R Z3314 u96 96) u120 120),(R (R Z4933 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5087 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1478,(R (R Z5702 u120 120) u124 124),Z1478,Z1478⟩,⟨Z2635,(R (R Z7131 u10 10) u30 30),Z2635,Z2635⟩,Z3800⟩,⟨⟨(R Z491 u78 78),Z5225,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1771,(R (R Z5823 u45 45) u109 109),Z1771,Z1771⟩,⟨(R u53 Z2817 53),(R Z7650 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4219⟩,⟨⟨(R Z969 u91 91),(R (R Z5382 u45 45) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1995,Z6206,Z1995,Z1995⟩,(R u57 Z3003 57),(R (R (R Z4638 u45 45) u109 109) u124 124)⟩,⟨⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5497 u91 91),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2219,(R (R Z6739 u6 6) u10 10),Z2219,Z2219⟩,Z3488,(R (R (R Z4963 u15 15) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5131 u48 48) u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1553,(R Z5748 u120 120),Z1553,Z1553⟩,⟨Z2689,(R Z7245 u111 111),Z2689,Z2689⟩,Z3858⟩,⟨⟨(R u68 Z586 68),Z5266,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1827 4),(R (R Z5839 u48 48) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2882,(R Z7692 u30 30),Z2882,Z2882⟩,Z4310⟩,⟨⟨(R u68 Z1010 68),(R (R Z5412 u120 120) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z2052 u8 8) u48 48),Z6394,(R (R Z2052 u8 8) u48 48),(R (R Z2052 u8 8) u48 48)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4694 u120 120)⟩,⟨⟨Z1288,Z5540,Z1288,Z1288⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6821 u6 6),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3564,(R (R Z5005 u15 15) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5040 u15 15) u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1347,(R Z5573 u120 120),Z1347,Z1347⟩,⟨(R (R Z2426 u15 15) u48 48),(R (R (R Z6882 u6 6) u64 64) u111 111),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3633⟩,⟨⟨Z328,(R (R (R Z5170 u45 45) u86 86) u109 109),Z328,Z328⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5776 u124 124),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u117 Z2742 117),(R (R Z7397 u13 13) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3930⟩,⟨⟨(R u1 Z814 1),(R (R Z5294 u48 48) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1900 117),(R Z5974 u6 6),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2939 121),(R (R Z7753 u30 30) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4418⟩,⟨⟨(R (R Z1101 u6 6) u30 30),(R (R (R Z5456 u45 45) u91 91) u109 109),(R (R Z1101 u6 6) u30 30),(R (R Z1101 u6 6) u30 30)⟩,⟨(R u121 Z2123 121),Z6515,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3244,(R (R (R Z4914 u15 15) u48 48) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5062 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z5684 u45 45) u109 109) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2581,(R Z7086 u10 10),Z2581,Z2581⟩,Z3730⟩,⟨⟨(R u65 Z422 65),Z5207,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1735,(R (R Z5795 u45 45) u109 109),Z1735,Z1735⟩,⟨(R u53 Z2761 53),Z7636,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4166 u86 86)⟩,⟨⟨(R Z915 u86 86),(R (R Z5320 u48 48) u91 91),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1971 u110 110),(R (R Z6106 u10 10) u13 13),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z2955 57),Z4586⟩,⟨⟨Z1178,(R (R Z5478 u91 91) u124 124),Z1178,Z1178⟩,⟨Z2186,(R Z6662 u111 111),Z2186,Z2186⟩,Z3339,(R (R Z4945 u15 15) u48 48)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1487,Z5720,Z1487,Z1487⟩,⟨Z2658,(R Z7143 u10 10),Z2658,Z2658⟩,Z3823⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z5233,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1790,(R (R Z5827 u45 45) u109 109),Z1790,Z1790⟩,⟨(R u53 Z2821 53),(R Z7657 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4238 u120 120)⟩,⟨⟨(R u4 Z978 4),(R (R Z5392 u45 45) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2009,Z6226,Z2009,Z2009⟩,(R u57 Z3013 57),(R Z4650 u48 48)⟩,⟨⟨Z1235,(R (R Z5504 u91 91) u120 120),Z1235,Z1235⟩,⟨Z2230,(R (R Z6746 u6 6) u10 10),Z2230,Z2230⟩,Z3505,(R (R (R Z4971 u15 15) u45 45) u109 109)⟩⟩,⟨⟨⟨Z225,(R Z5143 u86 86),Z225,Z225⟩,⟨(R u32 Z1558 32),(R (R Z5753 u45 45) u109 109),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2716 u124 124),(R (R Z7256 u30 30) u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3862⟩,⟨⟨Z639,(R Z5273 u120 120),Z639,Z639⟩,⟨(R u4 Z1834 4),Z5856,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2914 57),(R Z7702 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4334 u91 91)⟩,⟨⟨(R u68 Z1016 68),(R Z5416 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2060,Z6426,Z2060,Z2060⟩,(R u121 (R u117 Z3149 117) 121),Z4706⟩,⟨⟨Z1317,(R (R Z5551 u45 45) u109 109),Z1317,Z1317⟩,⟨Z2272,(R (R Z6829 u6 6) u30 30),Z2272,Z2272⟩,Z3572,(R (R Z5018 u15 15) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5026 u15 15) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1326,(R (R (R Z5559 u45 45) u48 48) u109 109),Z1326,Z1326⟩,⟨(R Z2289 u124 124),(R (R Z6838 u6 6) u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3591⟩,⟨⟨Z281,(R (R Z5150 u48 48) u86 86),Z281,Z281⟩,⟨Z1568,(R (R (R Z5761 u45 45) u48 48) u109 109),Z1568,Z1568⟩,⟨(R u53 Z2723 53),(R (R Z7342 u13 13) u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3874⟩,⟨⟨(R Z651 u109 109),Z5280,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u68 Z1851 68),Z5862,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2927 57),Z7721,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4361 u91 91)⟩,⟨⟨(R u53 Z1038 53),(R (R Z5424 u48 48) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2077 u120 120),Z6458,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R Z3205 u110 110),(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5047 u15 15) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1364,(R Z5583 u120 120),Z1364,Z1364⟩,⟨(R (R (R Z2504 u80 80) u110 110) u111 111),(R (R Z7000 u30 30) u64 64),(R (R (R Z2504 u80 80) u110 110) u111 111),(R (R (R Z2504 u80 80) u110 110) u111 111)⟩,Z3644⟩,⟨⟨(R u68 Z361 68),(R (R Z5184 u86 86) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u1 Z1663 1),(R (R Z5783 u120 120) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2748 117),(R (R Z7565 u64 64) u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4066 u15 15)⟩,⟨⟨(R u65 Z854 65),Z5301,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u109 109),(R Z6002 u6 6),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2944 121),(R (R Z7768 u30 30) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4492⟩,⟨⟨Z1153,(R Z5462 u91 91),Z1153,Z1153⟩,⟨(R u46 Z2147 46),(R Z6538 u30 30),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R Z3260 u111 111),(R (R Z4920 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5069 u86 86) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1469 u30 30),Z5693,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2608,(R (R Z7117 u10 10) u64 64),Z2608,Z2608⟩,Z3778⟩,⟨⟨(R u65 Z431 65),(R (R Z5215 u48 48) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1749,(R Z5814 u124 124),Z1749,Z1749⟩,⟨(R u117 Z2787 117),(R Z7642 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4186 u86 86)⟩,⟨⟨Z940,(R (R Z5355 u45 45) u109 109),Z940,Z940⟩,⟨(R Z1976 u110 110),(R Z6138 u10 10),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2980 121),(R (R (R Z4622 u45 45) u48 48) u109 109)⟩,⟨⟨(R u32 Z1184 32),(R (R (R Z5483 u45 45) u91 91) u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2193,(R Z6710 u64 64),Z2193,Z2193⟩,Z3357,(R (R Z4955 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5106 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1499,(R (R Z5727 u45 45) u109 109),Z1499,Z1499⟩,⟨Z2667,Z7227,Z2667,Z2667⟩,Z3830⟩,⟨⟨Z541,(R Z5255 u124 124),Z541,Z541⟩,⟨Z1813,(R (R (R (R Z5832 u45 45) u109 109) u120 120) u124 124),Z1813,Z1813⟩,⟨(R u117 Z2846 117),(R Z7681 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4254 u91 91)⟩,⟨⟨(R u4 Z989 4),(R (R Z5399 u48 48) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2025 u111 111),(R Z6262 u13 13),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u121 Z3039 121),Z4676⟩,⟨⟨(R u57 Z1253 57),Z5522,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2239,(R (R Z6773 u6 6) u13 13),Z2239,Z2239⟩,Z3534,(R Z4978 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z5032 u15 15) u45 45) u109 109) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1335,(R (R (R Z5563 u45 45) u109 109) u124 124),Z1335,Z1335⟩,⟨(R Z2293 u124 124),(R (R (R Z6847 u6 6) u30 30) u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3613⟩,⟨⟨(R (R Z306 u8 8) u15 15),(R Z5163 u86 86),(R (R Z306 u8 8) u15 15),(R (R Z306 u8 8) u15 15)⟩,⟨Z1595,(R (R (R Z5765 u45 45) u109 109) u124 124),Z1595,Z1595⟩,⟨(R u53 Z2732 53),(R (R Z7356 u13 13) u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3879⟩,⟨⟨Z748,(R (R Z5286 u45 45) u109 109),Z748,Z748⟩,⟨(R u68 Z1859 68),(R Z5867 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2932 121),(R Z7735 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4368 u91 91)⟩,⟨⟨(R u117 Z1065 117),(R Z5430 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2081 u120 120),Z6486,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R Z3209 u110 110),(R (R Z4905 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5053 u15 15) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1395 32),(R Z5656 u48 48),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7056 u10 10) u13 13),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3690⟩,⟨⟨(R u68 Z373 68),(R (R Z5189 u86 86) u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u65 Z1698 65),Z5788,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2753,Z7582,Z2753,Z2753⟩,(R (R Z4108 u15 15) u120 120)⟩,⟨⟨Z888,Z5305,Z888,Z888⟩,⟨Z1951,(R (R Z6026 u6 6) u64 64),Z1951,Z1951⟩,⟨(R u57 Z2948 57),(R (R Z7816 u64 64) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4522 u45 45) u109 109)⟩,⟨⟨Z1163,(R (R Z5470 u91 91) u124 124),Z1163,Z1163⟩,⟨Z2176,Z6622,Z2176,Z2176⟩,(R (R Z3311 u120 120) u124 124),(R Z4927 u15 15)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5073 u86 86) u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1474,(R Z5698 u120 120),Z1474,Z1474⟩,⟨Z2613,(R Z7123 u10 10),Z2613,Z2613⟩,Z3786⟩,⟨⟨Z482,(R Z5220 u91 91),Z482,Z482⟩,⟨Z1762,(R (R (R (R Z5820 u45 45) u48 48) u109 109) u124 124),Z1762,Z1762⟩,⟨(R u53 Z2808 53),(R Z7646 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4198⟩,⟨⟨Z966,(R (R Z5374 u45 45) u109 109),Z966,Z966⟩,⟨Z1982,(R Z6162 u10 10),Z1982,Z1982⟩,(R u57 Z3000 57),(R (R (R Z4634 u45 45) u109 109) u120 120)⟩,⟨⟨(R u32 Z1193 32),(R (R (R Z5487 u45 45) u91 91) u109 109),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2202,(R (R Z6736 u6 6) u10 10),Z2202,Z2202⟩,Z3422,(R (R (R Z4959 u15 15) u48 48) u91 91)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5113 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5743 u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2675,Z7241,Z2675,Z2675⟩,Z3837⟩,⟨⟨(R u68 Z574 68),Z5263,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1818,(R (R (R Z5836 u45 45) u109 109) u124 124),Z1818,Z1818⟩,⟨Z2878,(R Z7689 u30 30),Z2878,Z2878⟩,(R Z4298 u120 120)⟩,⟨⟨(R u68 Z1004 68),(R Z5408 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2029 u111 111),(R (R Z6292 u13 13) u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R Z3075 u64 64),Z4686⟩,⟨⟨(R u121 Z1279 121),(R (R Z5534 u45 45) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,(R Z6818 u6 6),Z2245,Z2245⟩,Z3540,(R Z5000 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5036 u15 15) u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1339,(R (R Z5568 u48 48) u120 120),Z1339,Z1339⟩,⟨(R u46 (R u14 Z2367 14) 46),(R Z6867 u6 6),(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,Z3617⟩,⟨⟨Z322,(R (R (R Z5167 u45 45) u86 86) u109 109),Z322,Z322⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5770 u48 48) u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u117 Z2739 117),(R (R Z7387 u13 13) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3883⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z5290 u45 45) u109 109),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u68 Z1864 68),(R Z5954 u6 6),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2936 121),(R Z7749 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4406 u120 120)⟩,⟨⟨(R (R Z1097 u6 6) u30 30),(R Z5449 u91 91),(R (R Z1097 u6 6) u30 30),(R (R Z1097 u6 6) u30 30)⟩,⟨(R u121 Z2112 121),Z6502,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3234 u64 64),(R (R Z4910 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5058 u86 86) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1412 32),(R (R Z5681 u45 45) u109 109),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7066 u10 10) u13 13),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3725⟩,⟨⟨(R u65 Z415 65),(R (R Z5200 u45 45) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1712,(R (R (R Z5792 u45 45) u109 109) u120 120),Z1712,Z1712⟩,⟨(R u53 Z2757 53),(R Z7633 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4142 u86 86)⟩,⟨⟨(R Z911 u86 86),(R Z5311 u124 124),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1963,Z6082,Z1963,Z1963⟩,⟨(R u57 Z2952 57),(R (R Z7841 u64 64) u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4566⟩,⟨⟨Z1175,(R (R Z5474 u48 48) u91 91),Z1175,Z1175⟩,⟨(R Z2183 u110 110),Z6646,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R Z4937 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5088 u86 86) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1479,(R (R Z5709 u45 45) u109 109),Z1479,Z1479⟩,⟨Z2639,(R (R Z7135 u10 10) u30 30),Z2639,Z2639⟩,Z3801⟩,⟨⟨(R Z492 u78 78),(R (R Z5227 u45 45) u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1782,(R (R (R Z5824 u45 45) u109 109) u120 120),Z1782,Z1782⟩,⟨(R u53 Z2818 53),(R (R Z7651 u30 30) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4222 u45 45) u109 109)⟩,⟨⟨Z970,Z5389,Z970,Z970⟩,⟨Z2002,Z6210,Z2002,Z2002⟩,(R u57 Z3010 57),(R (R Z4642 u45 45) u109 109)⟩,⟨⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5498 u91 91),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2223,(R (R Z6741 u6 6) u10 10),Z2223,Z2223⟩,Z3498,(R (R Z4964 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5134 u86 86) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1554 32),(R Z5749 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2696,(R Z7250 u30 30),Z2696,Z2696⟩,Z3859⟩,⟨⟨(R u68 Z587 68),Z5268,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1828 4),(R Z5841 u48 48),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2883 u64 64),(R (R Z7694 u30 30) u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4314 u91 91)⟩,⟨⟨(R u68 Z1012 68),(R Z5413 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2055 u8 8) u48 48),Z6402,(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4696 u120 120)⟩,⟨⟨(R Z1310 u30 30),Z5542,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z6823 u6 6),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3566,(R (R Z5009 u15 15) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5041 u15 15) u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1349,Z5575,Z1349,Z1349⟩,⟨Z2497,(R (R Z6883 u6 6) u64 64),Z2497,Z2497⟩,Z3635⟩,⟨⟨Z329,(R (R (R Z5171 u45 45) u86 86) u109 109),Z329,Z329⟩,⟨(R u32 (R u16 Z1614 16) 32),Z5777,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u117 Z2743 117),(R Z7502 u30 30),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3950⟩,⟨⟨(R u65 Z840 65),(R Z5297 u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),(R Z5982 u6 6),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2940 121),(R (R Z7758 u30 30) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4472⟩,⟨⟨(R (R Z1102 u6 6) u30 30),(R (R Z5457 u48 48) u91 91),(R (R Z1102 u6 6) u30 30),(R (R Z1102 u6 6) u30 30)⟩,⟨(R u121 Z2125 121),Z6526,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3246,(R (R Z4916 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5064 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5685 u45 45) u109 109),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2582,(R Z7107 u10 10),Z2582,Z2582⟩,Z3732⟩,⟨⟨(R u65 Z424 65),(R Z5210 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1738,Z5805,Z1738,Z1738⟩,⟨(R u53 Z2762 53),Z7637,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R Z4173 u86 86) u120 120)⟩,⟨⟨(R Z916 u86 86),(R Z5325 u91 91),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z1972 u110 110),(R Z6114 u10 10),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2956 57),(R (R Z4590 u45 45) u109 109)⟩,⟨⟨Z1179,(R Z5479 u91 91),Z1179,Z1179⟩,⟨(R Z2187 u110 110),Z6666,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3341,(R (R Z4949 u15 15) u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5100 u86 86) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1495,(R Z5721 u120 120),Z1495,Z1495⟩,⟨Z2660,(R Z7161 u10 10),Z2660,Z2660⟩,Z3826⟩,⟨⟨Z523,Z5234,Z523,Z523⟩,⟨Z1799,(R (R (R Z5828 u45 45) u109 109) u120 120),Z1799,Z1799⟩,⟨(R u53 Z2822 53),Z7658,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4242 u124 124)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5393 u45 45) u109 109) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2010,(R Z6238 u13 13),Z2010,Z2010⟩,(R u57 Z3014 57),(R Z4652 u48 48)⟩,⟨⟨(R u57 Z1239 57),(R (R Z5505 u91 91) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,(R (R (R Z6747 u6 6) u10 10) u64 64),Z2235,Z2235⟩,Z3527,(R (R Z4972 u15 15) u48 48)⟩⟩,⟨⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z5144 u86 86) u120 120),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u32 Z1560 32),Z5756,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2717 u120 120) u124 124),Z7259,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3864⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5274 u124 124),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u4 Z1836 4),(R Z5858 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2916 57),Z7703,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R (R Z4338 u45 45) u91 91) u109 109)⟩,⟨⟨Z1018,Z5417,Z1018,Z1018⟩,⟨Z2061,Z6430,Z2061,Z2061⟩,Z3158,Z4708⟩,⟨⟨Z1319,(R Z5555 u120 120),Z1319,Z1319⟩,⟨Z2273,(R Z6830 u6 6),Z2273,Z2273⟩,Z3574,(R Z5019 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5028 u15 15),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1328,(R (R Z5560 u45 45) u109 109),Z1328,Z1328⟩,⟨Z2290,(R (R Z6839 u6 6) u30 30),Z2290,Z2290⟩,Z3593⟩,⟨⟨(R (R Z302 u8 8) u15 15),(R (R Z5154 u86 86) u124 124),(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨Z1571,(R (R Z5762 u45 45) u109 109),Z1571,Z1571⟩,⟨(R u53 Z2725 53),(R Z7347 u13 13),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3875⟩,⟨⟨Z742,(R Z5281 u120 120),Z742,Z742⟩,⟨(R u68 Z1853 68),(R Z5864 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2929 57),(R Z7724 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4362 u91 91)⟩,⟨⟨(R u53 Z1041 53),(R (R Z5427 u91 91) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2078,Z6462,Z2078,Z2078⟩,Z3206,(R Z4726 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5048 u15 15) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1365,(R Z5584 u124 124),Z1365,Z1365⟩,⟨(R (R Z2505 u80 80) u111 111),(R Z7021 u64 64),(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,Z3647⟩,⟨⟨(R u68 Z366 68),(R Z5185 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u65 Z1689 65),(R Z5784 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2749 117),(R Z7568 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z4082 u15 15)⟩,⟨⟨Z859,Z5302,Z859,Z859⟩,⟨Z1924,(R Z6006 u6 6),Z1924,Z1924⟩,⟨(R u121 Z2945 121),Z7785,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4496⟩,⟨⟨Z1157,(R (R (R Z5465 u45 45) u91 91) u109 109),Z1157,Z1157⟩,⟨Z2164,(R (R Z6568 u30 30) u64 64),Z2164,Z2164⟩,(R Z3261 u111 111),(R (R Z4922 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5070 u86 86) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1470 u13 13) u30 30),(R Z5694 u120 120),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨Z2609,(R (R Z7118 u10 10) u30 30),Z2609,Z2609⟩,Z3780⟩,⟨⟨Z436,(R Z5217 u91 91),Z436,Z436⟩,⟨Z1755,(R (R (R Z5817 u45 45) u48 48) u109 109),Z1755,Z1755⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z7643 u30 30),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,(R Z4188 u86 86)⟩,⟨⟨Z941,(R Z5359 u120 120),Z941,Z941⟩,⟨Z1977,(R Z6142 u10 10),Z1977,Z1977⟩,(R u121 Z2981 121),(R (R (R Z4624 u45 45) u48 48) u109 109)⟩,⟨⟨Z1186,(R (R (R (R Z5484 u45 45) u91 91) u109 109) u120 120),Z1186,Z1186⟩,⟨Z2194,(R Z6712 u64 64),Z2194,Z2194⟩,Z3359,(R (R Z4956 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5107 u45 45) u86 86) u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1533,(R (R (R Z5728 u45 45) u109 109) u120 120),Z1533,Z1533⟩,⟨Z2668,(R Z7228 u30 30),Z2668,Z2668⟩,Z3832⟩,⟨⟨(R Z543 u91 91),Z5259,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1814,(R (R (R Z5833 u45 45) u109 109) u120 120),Z1814,Z1814⟩,⟨(R u117 Z2847 117),(R (R Z7686 u64 64) u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4274⟩,⟨⟨(R u4 Z990 4),Z5403,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2026,(R Z6270 u13 13),Z2026,Z2026⟩,Z3072,(R Z4680 u120 120)⟩,⟨⟨(R u121 Z1268 121),(R (R Z5524 u45 45) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2240 u111 111),(R (R Z6777 u6 6) u13 13),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3536,(R (R (R Z4994 u15 15) u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5033 u15 15) u45 45) u109 109) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1336,(R (R Z5564 u45 45) u109 109),Z1336,Z1336⟩,⟨(R Z2294 u124 124),(R (R Z6855 u6 6) u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3614⟩,⟨⟨Z315,(R Z5164 u86 86),Z315,Z315⟩,⟨Z1599,(R (R Z5766 u45 45) u109 109),Z1599,Z1599⟩,⟨(R u53 Z2736 53),(R (R (R Z7359 u13 13) u30 30) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3880⟩,⟨⟨(R Z752 u80 80),(R (R Z5287 u45 45) u109 109),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u68 Z1860 68),(R (R Z5869 u120 120) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2933 121),(R Z7736 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4382⟩,⟨⟨(R u117 Z1067 117),(R Z5443 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2082 u120 120),(R Z6489 u64 64),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3211,(R (R (R Z4906 u15 15) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5054 u15 15) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1398,(R (R Z5664 u45 45) u109 109),Z1398,Z1398⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7057 u10 10) u13 13),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3691⟩,⟨⟨(R u68 Z379 68),(R (R Z5190 u86 86) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u65 Z1700 65),(R (R (R Z5789 u45 45) u48 48) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2754 53),(R Z7592 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4122 u86 86)⟩,⟨⟨Z892,(R Z5308 u120 120),Z892,Z892⟩,⟨Z1954,(R (R Z6028 u6 6) u64 64),Z1954,Z1954⟩,⟨(R u57 Z2949 57),(R Z7822 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4530⟩,⟨⟨Z1164,(R Z5471 u91 91),Z1164,Z1164⟩,⟨Z2177,Z6630,Z2177,Z2177⟩,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z4929 u15 15) u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5080 u45 45) u86 86) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1475,(R Z5699 u124 124),Z1475,Z1475⟩,⟨Z2623,(R Z7126 u10 10),Z2623,Z2623⟩,Z3787⟩,⟨⟨(R Z487 u78 78),(R Z5221 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1763,(R (R (R Z5821 u45 45) u48 48) u109 109),Z1763,Z1763⟩,⟨(R u53 Z2809 53),(R Z7647 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4214⟩,⟨⟨(R Z967 u91 91),(R Z5379 u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1984,(R (R Z6166 u10 10) u64 64),Z1984,Z1984⟩,(R u57 Z3001 57),(R (R (R Z4635 u45 45) u109 109) u120 120)⟩,⟨⟨(R u32 Z1197 32),(R (R (R Z5490 u48 48) u91 91) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2207,(R (R Z6737 u6 6) u10 10),Z2207,Z2207⟩,Z3425,(R (R Z4960 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5114 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5744 u124 124),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2677,Z7242,Z2677,Z2677⟩,Z3841⟩,⟨⟨(R u68 Z580 68),(R Z5264 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1822 4),(R (R Z5837 u45 45) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2880 u64 64),(R Z7690 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4302 u124 124)⟩,⟨⟨(R u68 Z1006 68),(R Z5409 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,Z6350,Z2030,Z2030⟩,(R Z3078 u64 64),Z4690⟩,⟨⟨(R u121 Z1280 121),(R Z5535 u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2256,(R (R Z6819 u6 6) u30 30),Z2256,Z2256⟩,Z3543,(R Z5002 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5037 u15 15) u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1340,(R Z5570 u48 48),Z1340,Z1340⟩,⟨(R u46 (R u14 Z2368 14) 46),(R Z6872 u6 6),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,Z3619⟩,⟨⟨Z323,(R (R (R (R Z5168 u45 45) u86 86) u109 109) u120 120),Z323,Z323⟩,⟨(R (R Z1604 u91 91) u96 96),Z5774,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u117 Z2740 117),(R (R Z7391 u13 13) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3884⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z5291 u45 45) u109 109),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1871,(R (R Z5958 u6 6) u10 10),Z1871,Z1871⟩,⟨(R u121 Z2937 121),(R (R Z7751 u30 30) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4410 u124 124)⟩,⟨⟨(R Z1098 u30 30),(R (R Z5450 u91 91) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2117 121),Z6506,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3237,(R (R Z4911 u15 15) u86 86)⟩⟩,⟨⟨⟨Z88,(R Z5059 u86 86),Z88,Z88⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5682 u45 45) u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2560,(R (R (R Z7067 u10 10) u13 13) u64 64),Z2560,Z2560⟩,Z3727⟩,⟨⟨(R u65 Z418 65),Z5202,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1729,(R (R (R Z5793 u45 45) u109 109) u124 124),Z1729,Z1729⟩,⟨(R u53 Z2758 53),Z7634,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4150 u86 86)⟩,⟨⟨(R Z913 u86 86),Z5312,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1966,(R Z6090 u111 111),Z1966,Z1966⟩,⟨(R u57 Z2953 57),(R (R Z7852 u64 64) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4574 u120 120)⟩,⟨⟨Z1176,(R Z5476 u91 91),Z1176,Z1176⟩,⟨(R Z2184 u110 110),(R Z6650 u64 64),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z4938 u15 15)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5091 u86 86) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1481,(R Z5713 u120 120),Z1481,Z1481⟩,⟨Z2645,(R (R (R Z7136 u10 10) u30 30) u64 64),Z2645,Z2645⟩,Z3803⟩,⟨⟨Z493,(R Z5228 u48 48),Z493,Z493⟩,⟨Z1787,(R (R (R Z5825 u45 45) u109 109) u124 124),Z1787,Z1787⟩,⟨(R u53 Z2819 53),Z7652,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4230⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5390 u45 45) u48 48) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2004,Z6214,Z2004,Z2004⟩,(R u57 Z3011 57),(R (R Z4644 u45 45) u109 109)⟩,⟨⟨(R (R Z1233 u96 96) u120 120),(R Z5501 u91 91),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2224,(R (R Z6742 u6 6) u10 10),Z2224,Z2224⟩,Z3501,(R (R Z4965 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5136 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1555 32),(R Z5750 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7252 u30 30),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3860⟩,⟨⟨(R u68 Z592 68),(R (R Z5269 u45 45) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1831 4),(R (R Z5843 u48 48) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2884 u64 64),(R (R Z7696 u30 30) u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z4330 u91 91)⟩,⟨⟨(R u68 Z1013 68),(R Z5414 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2056 u8 8) u48 48),Z6406,(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,(R u121 (R u117 Z3136 117) 121),(R Z4697 u124 124)⟩,⟨⟨(R (R Z1311 u10 10) u30 30),(R (R Z5543 u45 45) u109 109),(R (R Z1311 u10 10) u30 30),(R (R Z1311 u10 10) u30 30)⟩,⟨Z2269,(R Z6827 u6 6),Z2269,Z2269⟩,Z3568,(R (R (R Z5013 u15 15) u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5042 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1353,Z5576,Z1353,Z1353⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6982 u30 30),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3637⟩,⟨⟨Z330,(R (R (R Z5174 u48 48) u86 86) u120 120),Z330,Z330⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z5779 u120 120),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u117 Z2744 117),(R Z7512 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3954⟩,⟨⟨(R u65 Z843 65),Z5298,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1907 117),(R Z5986 u6 6),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2941 121),(R (R Z7760 u30 30) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4474⟩,⟨⟨Z1129,(R Z5459 u91 91),Z1129,Z1129⟩,⟨Z2136,(R Z6529 u64 64),Z2136,Z2136⟩,Z3255,(R (R (R Z4917 u15 15) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5065 u45 45) u86 86) u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5686 u45 45) u109 109),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2602,(R (R Z7108 u10 10) u30 30),Z2602,Z2602⟩,Z3750⟩,⟨⟨(R u65 Z427 65),(R Z5211 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1743,Z5806,Z1743,Z1743⟩,⟨(R u53 Z2763 53),Z7638,(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z4174 u86 86) u120 120)⟩,⟨⟨Z917,(R Z5326 u91 91),Z917,Z917⟩,⟨Z1973,(R Z6122 u10 10),Z1973,Z1973⟩,(R u121 Z2977 121),(R Z4596 u48 48)⟩,⟨⟨Z1180,(R Z5480 u91 91),Z1180,Z1180⟩,⟨(R Z2188 u110 110),(R Z6678 u111 111),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3351,(R Z4951 u15 15)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5101 u86 86) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1496,(R Z5722 u124 124),Z1496,Z1496⟩,⟨Z2661,(R (R Z7162 u10 10) u64 64),Z2661,Z2661⟩,Z3827⟩,⟨⟨Z526,(R (R Z5250 u45 45) u109 109),Z526,Z526⟩,⟨Z1802,(R (R (R Z5829 u45 45) u109 109) u124 124),Z1802,Z1802⟩,⟨(R u117 Z2843 117),(R Z7659 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4246⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5394 u45 45) u109 109) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2013,(R Z6246 u13 13),Z2013,Z2013⟩,(R u57 Z3015 57),(R Z4656 u48 48)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5506 u91 91) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2236 u111 111),(R (R Z6767 u6 6) u13 13),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3528,(R Z4973 u15 15)⟩⟩,⟨⟨⟨(R Z277 u86 86),(R (R Z5145 u86 86) u124 124),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u32 Z1562 32),(R Z5757 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7332 u13 13),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3866⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z5275,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u4 Z1837 4),(R Z5859 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2918 57),(R Z7704 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4350 u91 91)⟩,⟨⟨Z1023,(R Z5420 u91 91),Z1023,Z1023⟩,⟨Z2065,Z6442,Z2065,Z2065⟩,(R (R Z3180 u30 30) u64 64),(R Z4714 u120 120)⟩,⟨⟨Z1320,(R Z5556 u124 124),Z1320,Z1320⟩,⟨Z2275,(R Z6831 u6 6),Z2275,Z2275⟩,Z3575,(R (R (R Z5021 u15 15) u45 45) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z5029 u15 15) u45 45) u48 48) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1330,(R (R Z5561 u45 45) u109 109),Z1330,Z1330⟩,⟨(R Z2291 u124 124),(R (R Z6842 u6 6) u30 30),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3594⟩,⟨⟨(R (R Z303 u8 8) u15 15),(R (R (R Z5157 u45 45) u86 86) u109 109),(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨Z1593,(R (R Z5763 u45 45) u109 109),Z1593,Z1593⟩,⟨(R u53 Z2726 53),(R (R Z7352 u13 13) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3876⟩,⟨⟨Z743,Z5283,Z743,Z743⟩,⟨(R u68 Z1854 68),(R Z5865 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2930 121),(R (R Z7731 u64 64) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4363 u91 91)⟩,⟨⟨(R u117 Z1062 117),(R (R Z5428 u91 91) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2079 u120 120),Z6466,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3207 u110 110),Z4730⟩⟩,⟨⟨⟨Z35,(R Z5049 u15 15),Z35,Z35⟩,⟨Z1366,(R Z5585 u124 124),Z1366,Z1366⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z7026 u64 64),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3651⟩,⟨⟨(R u68 Z367 68),(R Z5186 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u65 Z1692 65),(R Z5786 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2751 117),(R Z7577 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R (R (R Z4090 u15 15) u45 45) u109 109)⟩,⟨⟨Z864,(R Z5303 u120 120),Z864,Z864⟩,⟨(R u46 Z1926 46),(R Z6010 u6 6),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2946,(R (R Z7795 u64 64) u111 111),Z2946,Z2946⟩,(R Z4504 u124 124)⟩,⟨⟨Z1158,(R (R Z5466 u48 48) u91 91),Z1158,Z1158⟩,⟨Z2166,Z6594,Z2166,Z2166⟩,(R Z3263 u111 111),(R Z4925 u15 15)⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),(R Z5071 u86 86),(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨(R (R Z1471 u13 13) u30 30),(R Z5695 u124 124),(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,⟨Z2610,(R Z7119 u10 10),Z2610,Z2610⟩,Z3783⟩,⟨⟨Z470,(R (R Z5218 u91 91) u120 120),Z470,Z470⟩,⟨Z1760,(R (R (R Z5818 u45 45) u48 48) u109 109),Z1760,Z1760⟩,⟨Z2806,(R Z7644 u30 30),Z2806,Z2806⟩,Z4190⟩,⟨⟨Z956,(R (R Z5365 u45 45) u109 109),Z956,Z956⟩,⟨Z1978,(R Z6146 u10 10),Z1978,Z1978⟩,(R u121 Z2982 121),(R (R Z4626 u45 45) u109 109)⟩,⟨⟨(R u32 Z1187 32),(R (R (R (R Z5485 u45 45) u91 91) u109 109) u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2196,(R (R Z6713 u6 6) u10 10),Z2196,Z2196⟩,Z3382,(R (R Z4957 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5108 u48 48) u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z5729 u45 45) u109 109) u124 124),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2671,(R Z7237 u64 64),Z2671,Z2671⟩,Z3833⟩,⟨⟨(R Z544 u91 91),(R (R Z5260 u45 45) u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1815,(R (R (R Z5834 u45 45) u109 109) u120 120),Z1815,Z1815⟩,⟨(R u117 Z2848 117),(R Z7687 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R Z4282 u45 45) u109 109)⟩,⟨⟨(R u68 Z999 68),(R Z5404 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2027 u111 111),(R Z6274 u13 13),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R Z3073 u64 64),(R Z4681 u124 124)⟩,⟨⟨(R u121 Z1270 121),(R Z5525 u48 48),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2241 u111 111),(R (R (R Z6778 u6 6) u13 13) u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3538,(R (R Z4995 u15 15) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5034 u15 15) u45 45) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1337,(R (R Z5565 u45 45) u109 109),Z1337,Z1337⟩,⟨(R u46 Z2365 46),(R Z6861 u6 6),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3615⟩,⟨⟨Z316,(R (R (R (R Z5165 u45 45) u48 48) u86 86) u109 109),Z316,Z316⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5767 u45 45) u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u117 Z2737 117),(R (R Z7360 u13 13) u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3881⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R (R Z5288 u45 45) u109 109) u120 120),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u68 Z1862 68),(R (R Z5870 u120 120) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2934 121),(R (R Z7740 u30 30) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4390 u45 45) u109 109)⟩,⟨⟨(R u117 Z1069 117),(R (R (R Z5446 u45 45) u91 91) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2086 57),(R Z6494 u30 30),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3232 u64 64),(R (R Z4907 u15 15) u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5055 u15 15) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u32 Z1401 32),(R (R Z5672 u45 45) u109 109),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7058 u10 10) u13 13) u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3692⟩,⟨⟨(R Z384 u80 80),(R (R Z5191 u86 86) u124 124),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u65 Z1703 65),(R (R Z5790 u45 45) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2755 53),(R (R Z7596 u30 30) u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4126 u86 86)⟩,⟨⟨Z899,(R Z5309 u120 120),Z899,Z899⟩,⟨Z1957,(R Z6038 u13 13),Z1957,Z1957⟩,⟨(R u57 Z2950 57),(R (R Z7831 u64 64) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4558 u45 45) u109 109)⟩,⟨⟨Z1166,(R Z5472 u91 91),Z1166,Z1166⟩,⟨Z2178,Z6634,Z2178,Z2178⟩,(R (R Z3313 u96 96) u124 124),(R (R Z4930 u15 15) u48 48)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5085 u86 86) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1476,Z5700,Z1476,Z1476⟩,⟨Z2634,(R (R Z7127 u10 10) u64 64),Z2634,Z2634⟩,Z3789⟩,⟨⟨(R Z488 u78 78),Z5224,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1765,(R (R (R Z5822 u45 45) u48 48) u109 109),Z1765,Z1765⟩,⟨(R u53 Z2810 53),(R (R Z7649 u30 30) u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4217⟩,⟨⟨(R Z968 u91 91),Z5381,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1986,(R Z6170 u13 13),Z1986,Z1986⟩,(R u57 Z3002 57),(R (R (R Z4636 u45 45) u109 109) u120 120)⟩,⟨⟨(R u32 Z1200 32),(R (R Z5492 u48 48) u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2217,(R (R (R Z6738 u6 6) u10 10) u30 30),Z2217,Z2217⟩,Z3427,(R (R Z4961 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z5130 u45 45) u86 86) u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5745,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2681,Z7243,Z2681,Z2681⟩,Z3854⟩,⟨⟨(R u68 Z581 68),(R Z5265 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1825 4),(R Z5838 u48 48),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2881 u64 64),(R Z7691 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4306⟩,⟨⟨(R u68 Z1008 68),Z5410,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2033,Z6358,Z2033,Z2033⟩,(R u57 (R u53 Z3110 53) 57),Z4692⟩,⟨⟨(R Z1282 u91 91),(R Z5539 u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6820 u6 6),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3563,(R (R (R Z5004 u15 15) u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5038 u15 15) u48 48) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1346,(R Z5571 u48 48),Z1346,Z1346⟩,⟨Z2418,(R (R Z6873 u6 6) u64 64),Z2418,Z2418⟩,Z3620⟩,⟨⟨Z327,(R (R (R (R Z5169 u45 45) u86 86) u109 109) u124 124),Z327,Z327⟩,⟨(R u32 Z1611 32),(R Z5775 u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2741 117),(R (R (R Z7396 u13 13) u64 64) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3886⟩,⟨⟨(R Z757 u111 111),(R Z5293 u48 48),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u53 Z1874 53),(R (R Z5966 u6 6) u13 13),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2938 121),(R Z7752 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4414⟩,⟨⟨(R (R Z1100 u6 6) u30 30),(R Z5455 u91 91),(R (R Z1100 u6 6) u30 30),(R (R Z1100 u6 6) u30 30)⟩,⟨(R u121 Z2119 121),Z6513,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3242,(R (R (R (R Z4913 u15 15) u45 45) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5061 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z5683 u45 45) u109 109) u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2576,(R (R Z7085 u10 10) u30 30),Z2576,Z2576⟩,Z3729⟩,⟨⟨(R u65 Z421 65),(R Z5205 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1734,(R (R Z5794 u45 45) u109 109),Z1734,Z1734⟩,⟨(R u53 Z2760 53),Z7635,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R (R Z4158 u45 45) u86 86) u109 109)⟩,⟨⟨Z914,(R (R (R Z5319 u45 45) u91 91) u109 109),Z914,Z914⟩,⟨Z1969,Z6094,Z1969,Z1969⟩,(R u57 Z2954 57),(R Z4578 u124 124)⟩,⟨⟨Z1177,(R (R Z5477 u91 91) u120 120),Z1177,Z1177⟩,⟨(R Z2185 u110 110),Z6654,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3331,(R Z4940 u15 15)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5092 u86 86) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1485,(R (R Z5717 u45 45) u109 109),Z1485,Z1485⟩,⟨Z2648,(R Z7139 u10 10),Z2648,Z2648⟩,Z3806⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z5231 u120 120),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1788,(R (R Z5826 u45 45) u109 109),Z1788,Z1788⟩,⟨(R u53 Z2820 53),Z7654,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4234⟩,⟨⟨(R u4 Z976 4),(R (R Z5391 u45 45) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2007,(R Z6222 u111 111),Z2007,Z2007⟩,(R u57 Z3012 57),(R (R Z4646 u45 45) u109 109)⟩,⟨⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5502 u91 91),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2225,(R (R (R Z6745 u6 6) u10 10) u111 111),Z2225,Z2225⟩,Z3503,(R Z4967 u15 15)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z5140 u45 45) u86 86) u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1557 32),(R Z5751 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2714 u120 120) u124 124),(R (R Z7254 u30 30) u111 111),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3861⟩,⟨⟨Z637,(R Z5270 u48 48),Z637,Z637⟩,⟨(R u4 Z1833 4),Z5855,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2885 u64 64),Z7699,(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4333 u91 91)⟩,⟨⟨(R u68 Z1015 68),(R Z5415 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2058,Z6414,Z2058,Z2058⟩,(R u121 (R u117 Z3142 117) 121),(R Z4700 u124 124)⟩,⟨⟨(R (R Z1314 u10 10) u30 30),Z5549,(R (R Z1314 u10 10) u30 30),(R (R Z1314 u10 10) u30 30)⟩,⟨Z2270,(R (R Z6828 u6 6) u64 64),Z2270,Z2270⟩,Z3570,(R (R Z5017 u15 15) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5044 u15 15) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1358,Z5579,Z1358,Z1358⟩,⟨(R (R (R Z2502 u80 80) u110 110) u111 111),(R Z6996 u30 30),(R (R (R Z2502 u80 80) u110 110) u111 111),(R (R (R Z2502 u80 80) u110 110) u111 111)⟩,Z3641⟩,⟨⟨Z332,(R Z5182 u86 86),Z332,Z332⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5780 u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u117 Z2745 117),(R Z7521 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z3958 u120 120)⟩,⟨⟨(R u65 Z845 65),(R Z5299 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1909 117),(R (R Z5990 u6 6) u30 30),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2942 121),(R (R Z7762 u30 30) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4482 u45 45) u109 109)⟩,⟨⟨Z1135,(R (R Z5460 u91 91) u120 120),Z1135,Z1135⟩,⟨(R u46 Z2137 46),(R Z6530 u64 64),(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R Z3258 u111 111),(R (R (R Z4918 u15 15) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5066 u48 48) u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5689 u48 48) u120 120),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2605,(R Z7109 u10 10),Z2605,Z2605⟩,Z3756⟩,⟨⟨(R u65 Z428 65),(R Z5212 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1744,(R Z5812 u120 120),Z1744,Z1744⟩,⟨(R u117 Z2784 117),(R Z7640 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R Z4178 u86 86) u124 124)⟩,⟨⟨Z935,Z5334,Z935,Z935⟩,⟨(R Z1974 u110 110),(R Z6126 u10 10),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2978 121),Z4598⟩,⟨⟨Z1181,(R (R (R (R Z5481 u45 45) u48 48) u91 91) u109 109),Z1181,Z1181⟩,⟨Z2189,Z6682,Z2189,Z2189⟩,Z3353,(R (R Z4952 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5104 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1497,(R (R (R Z5725 u45 45) u48 48) u109 109),Z1497,Z1497⟩,⟨Z2665,(R (R Z7172 u10 10) u64 64),Z2665,Z2665⟩,Z3828⟩,⟨⟨Z532,(R Z5251 u48 48),Z532,Z532⟩,⟨Z1805,(R (R Z5830 u45 45) u109 109),Z1805,Z1805⟩,⟨(R u117 Z2844 117),(R Z7666 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4250⟩,⟨⟨(R u4 Z984 4),(R (R Z5395 u45 45) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2016,(R Z6250 u13 13),Z2016,Z2016⟩,(R u121 Z3036 121),(R (R Z4662 u48 48) u124 124)⟩,⟨⟨(R u57 Z1248 57),(R (R Z5507 u91 91) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2237 u111 111),(R (R Z6768 u6 6) u13 13),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3530,(R (R Z4975 u15 15) u120 120)⟩⟩,⟨⟨⟨(R (R Z279 u78 78) u86 86),(R Z5146 u86 86),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1564,(R Z5758 u124 124),Z1564,Z1564⟩,⟨(R u53 Z2721 53),(R (R Z7333 u13 13) u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3868⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5277 u45 45) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u4 Z1838 4),(R Z5860 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2920 57),Z7713,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4354 u91 91) u120 120)⟩,⟨⟨(R u53 Z1027 53),(R Z5422 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2067,Z6450,Z2067,Z2067⟩,Z3197,(R Z4718 u120 120)⟩,⟨⟨Z1322,Z5557,Z1322,Z1322⟩,⟨Z2279,(R Z6833 u6 6),Z2279,Z2279⟩,Z3577,(R (R Z5022 u15 15) u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23826 ok23826)
