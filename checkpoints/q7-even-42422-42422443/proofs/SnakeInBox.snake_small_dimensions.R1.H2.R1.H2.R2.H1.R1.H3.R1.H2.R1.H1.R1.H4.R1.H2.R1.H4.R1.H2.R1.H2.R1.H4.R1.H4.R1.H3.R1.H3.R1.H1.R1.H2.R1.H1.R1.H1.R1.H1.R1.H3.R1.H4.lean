import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s29805 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557292929052) (lf 7969876226739257507860) (lf 90117)) (node (lf 12550758539) (lf 138546787041308) (lf 12550758539) (lf 12550758539)) (node (lf 121510599237781) (lf 112161863598126) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389566549) (lf 139654083887216) (lf 8389566549) (lf 8389566549))) (node (node (lf 1006739467) (lf 810743599498428462) (lf 90170288537626) (lf 1006739467)) (node (lf 11585104749883086422042) (lf 360478) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9150593986187843240136) (lf 8855401024664405458996) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 17114783967) (lf 15234973722) (lf 17114783967) (lf 17114783967))) (node (node (lf 14161240211) (lf 1116994971095728186) (lf 936838887815643172) (lf 14161240211)) (node (lf 1646789) (lf 963886874261880862) (lf 1646789) (lf 1646789)) (node (lf 16040911015) (lf 8265069188806141919290) (lf 16040911015) (lf 16040911015)) (node (lf 3244337) (lf 999880490532110348) (lf 3244337) (lf 3244337))) (node (node (lf 18144022421519) (lf 1135033558861054054) (lf 18144022421519) (lf 18144022421519)) (node (lf 8781650092566125265038) (lf 963872580610506796) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 125358150811726) (lf 1957999) (lf 1957999)) (node (lf 3473761) (lf 7305604285601620901902) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1335431) (lf 139647037456412) (lf 7969687076654419230742) (lf 1335431)) (node (lf 11745419407) (lf 1117004865827602460) (lf 11745419407) (lf 11745419407)) (node (lf 48934106488855) (lf 131953073193006) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 124803965255692) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000833945388945089052676) (lf 1144009971790233646) (lf 999917874867535898) (lf 81000833945388945089052676)) (node (lf 17047175342) (lf 1144009971319816222) (lf 17047175342) (lf 17047175342)) (node (lf 123710025162959) (lf 9372062981116543303732) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195149) (lf 124805576065060) (lf 3195149) (lf 3195149))) (node (node (lf 47832447049751) (lf 1026933973664432206) (lf 7674728331454972461094) (lf 47832447049751)) (node (lf 44535388872717) (lf 15435874334) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664420122824) (lf 126456320278586) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3277113) (lf 936825693675978764) (lf 3277113) (lf 3277113))) (node (node (lf 11208532131) (lf 245788) (lf 11208532131) (lf 11208532131)) (node (lf 132505178595533) (lf 13825065004) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911055) (lf 125358553464916) (lf 16040911055) (lf 16040911055)) (node (lf 3457387) (lf 91268994875406) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1105927) (lf 138547525812254) (lf 747680004737122326) (lf 1105927)) (node (lf 12148170915) (lf 1144030862041055260) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068439) (lf 1035926877187260468) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144050661371723990) (lf 675621314609987604) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 927837190414786694) (lf 1026919680013271092) (lf 114354578391072) (lf 927837190414786694)) (node (lf 125908377247941) (lf 117653515976734) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025212121) (lf 1008922871206674486) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293463) (lf 124809065988152) (lf 3293463) (lf 3293463))) (node (node (lf 3825410069) (lf 14362386518) (lf 122059749982256) (lf 3825410069)) (node (lf 130306960629957) (lf 1144050653250650142) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941731) (lf 8855365009061525962828) (lf 1941731) (lf 1941731)) (node (lf 3342663) (lf 9395634188) (lf 3342663) (lf 3342663))) (node (node (lf 1026913085091496068) (lf 360476) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8855446076609906966672) (lf 15435874348) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958563) (lf 9372026969911710318676) (lf 958563) (lf 958563)) (node (lf 3408249) (lf 675621311724306452) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1187975) (lf 117653515894791) (lf 14765178902) (lf 1187975)) (node (lf 31339772796967) (lf 1117018059967332380) (lf 31339772796967) (lf 31339772796967)) (node (lf 103972048137830297449857048) (lf 9371864822732938641460) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2072701) (lf 1022407285433204758) (lf 2072701) (lf 2072701))) (node (node (lf 114358941237388) (lf 126452763508790) (lf 972886377069330464) (lf 114358941237388)) (node (lf 8486466154191170060422) (lf 927853678659469342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859779) (lf 1035951066443415606) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 1802339) (lf 3195173) (lf 3195173))) (node (node (lf 102264984453258) (lf 16912449543) (lf 114362363281476) (lf 102264984453258)) (node (lf 122609573945547) (lf 954862082686615596) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389533805) (lf 9371954907919625748556) (lf 8389533805) (lf 8389533805)) (node (lf 3473749) (lf 7674512145478718750734) (lf 3473749) (lf 3473749))) (node (node (lf 3288670245) (lf 963869282075574300) (lf 3288670245) (lf 3288670245)) (node (lf 48933972369429) (lf 8486313017503677579310) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023651) (lf 9372026971011221946454) (lf 2023651) (lf 2023651)) (node (lf 3441023) (lf 936830091722489876) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 155659) (lf 229383) (lf 114359142055956) (lf 155659)) (node (lf 59926672416781) (lf 12482723868) (lf 59926672416781) (lf 59926672416781)) (node (lf 134705007206597) (lf 113261375242286) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852433461) (lf 9371972933313251541088) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403029131) (lf 918829986595848197) (lf 120956614213658) (lf 10403029131)) (node (lf 1532059) (lf 138546786959390) (lf 1532059) (lf 1532059)) (node (lf 9150593986187843141784) (lf 126455917625396) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3293443) (lf 15234105376) (lf 3293443) (lf 3293443))) (node (node (lf 83417800140907063963435012) (lf 1144016568994218042) (lf 11006312484) (lf 83417800140907063963435012)) (node (lf 1663051) (lf 1035944469373550622) (lf 1663051) (lf 1663051)) (node (lf 16711999717) (lf 116560715481146) (lf 16711999717) (lf 16711999717)) (node (lf 3391797) (lf 999881590043754508) (lf 3391797) (lf 3391797))) (node (node (lf 1288047087694561294) (lf 1144046255673950320) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 62127843434573) (lf 1135009369000722476) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 138552290541646) (lf 7584210991) (lf 7584210991)) (node (lf 3391845) (lf 747675606019473422) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335443) (lf 98965106622494) (lf 82466593570838) (lf 1335443)) (node (lf 62125695688749) (lf 1008919572671741980) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110882003) (lf 8855446057362144362542) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800679) (lf 15234859020) (lf 8523800679) (lf 8523800679))) (node (node (lf 79174300680324) (lf 837768495663366196) (lf 14899429402) (lf 79174300680324)) (node (lf 14161584323) (lf 927840484519739422) (lf 14161584323) (lf 14161584323)) (node (lf 1144037465621446862) (lf 12482723894) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3211535) (lf 936839990213214246) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279848181766) (lf 14228185172) (lf 114360350015526) (lf 84023517546408279848181766)) (node (lf 12249124497688531386380) (lf 17046683678) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1117024664419893416) (lf 139650460008506) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3440955) (lf 738667308461096972) (lf 3440955) (lf 3440955))) (node (node (lf 12013854883) (lf 131948911771676) (lf 12013854883) (lf 12013854883)) (node (lf 132506252353743) (lf 14227767340) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040714415) (lf 138552693194836) (lf 16040714415) (lf 16040714415)) (node (lf 3408241) (lf 9529851918) (lf 3408241) (lf 3408241)))) (node (node (node (lf 581639) (lf 98959536521221) (lf 10066722838) (lf 581639)) (node (lf 837768498751226002) (lf 1117010363385823260) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076770979996205891734) (lf 7896044232040197341236) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264583224) (lf 124804502323220) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 2214731791) (lf 1116991672560844852) (lf 393248) (lf 2214731791)) (node (lf 8412670172895966150788) (lf 138546787041310) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714764496) (lf 1026938369496236086) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375389) (lf 1859640) (lf 3375389) (lf 3375389))) (node (node (lf 5973155865) (lf 15301640197) (lf 1818672) (lf 5973155865)) (node (lf 8117504253868195217548) (lf 837765192095219756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958115) (lf 9371900864724097204300) (lf 1958115) (lf 1958115)) (node (lf 3490125) (lf 7674728317161321299980) (lf 3490125) (lf 3490125))) (node (node (lf 30239724199971) (lf 136347495268380) (lf 30239724199971) (lf 30239724199971)) (node (lf 5839167571) (lf 17046683692) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 125358687682646) (lf 974931) (lf 974931)) (node (lf 3187075) (lf 693635708623208468) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1187973) (lf 1105964) (lf 84665616826394) (lf 1187973)) (node (lf 11437512780695877238806) (lf 1144040757645852700) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441764505) (lf 8855364995867386429492) (lf 119311441764505) (lf 119311441764505)) (node (lf 208915598884972) (lf 16845553686) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 3422724115) (lf 139646903238710) (lf 122059749982240) (lf 3422724115)) (node (lf 4899528773) (lf 1080976068271767582) (lf 4899528773) (lf 4899528773)) (node (lf 13134604257418382426148) (lf 1144040757645852726) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3260711) (lf 2056414) (lf 3260711) (lf 3260711))) (node (node (lf 102264984453258) (lf 17046683655) (lf 14899789894) (lf 102264984453258)) (node (lf 114912858267791) (lf 1035926877187244076) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693645) (lf 9371972922318135263308) (lf 7315693645) (lf 7315693645)) (node (lf 3424599) (lf 6124994650483552600078) (lf 3424599) (lf 3424599))) (node (node (lf 1384615) (lf 1080962874132037660) (lf 1384615) (lf 1384615)) (node (lf 12544182333624451366932) (lf 954858784151748654) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056403) (lf 138553498501216) (lf 2056403) (lf 2056403)) (node (lf 9059942428) (lf 738671706507608084) (lf 9059942428) (lf 9059942428))))) (node (node (node (node (lf 548883) (lf 125353251864604) (lf 14899380244) (lf 548883)) (node (lf 1433647) (lf 1135009369000722460) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406084) (lf 8265096203806836424750) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114357) (lf 9371981942711529554020) (lf 16712114357) (lf 16712114357))) (node (node (lf 11476787339) (lf 11677319173) (lf 120956614279194) (lf 11476787339)) (node (lf 2072763) (lf 918829986595848222) (lf 2072763) (lf 2072763)) (node (lf 139103322218701) (lf 139650057355316) (lf 139103322218701) (lf 139103322218701)) (node (lf 3514795) (lf 15235514400) (lf 3514795) (lf 3514795))) (node (node (lf 117110136283283) (lf 13691314252) (lf 118758262374436) (lf 117110136283283)) (node (lf 13758980235) (lf 1144030862041055262) (lf 13758980235) (lf 13758980235)) (node (lf 16711999689) (lf 9298113878533520130106) (lf 16711999689) (lf 16711999689)) (node (lf 3522869) (lf 7674539165976971395084) (lf 3522869) (lf 3522869))) (node (node (lf 53328528793629) (lf 95660598870044) (lf 53328528793629) (lf 53328528793629)) (node (lf 62127843418185) (lf 963882476215304236) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735119) (lf 8855473096552094679118) (lf 8523735119) (lf 8523735119)) (node (lf 3539301) (lf 936826793187606542) (lf 3539301) (lf 3539301)))) (node (node (node (lf 106501) (lf 245765) (lf 936831191234117654) (lf 106501)) (node (lf 11216124826914795126800) (lf 1135020364117164060) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610110881943) (lf 9298194936729743179822) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 1022401787338113038) (lf 7986798647) (lf 7986798647))) (node (node (lf 1171471) (lf 12080021509) (lf 122056796831776) (lf 1171471)) (node (lf 1613893) (lf 1080962874132037662) (lf 1613893) (lf 1613893)) (node (lf 1144037465621446862) (lf 927853678659469366) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3195157) (lf 11141079078) (lf 3195157) (lf 3195157))) (node (node (lf 117657945956486) (lf 1035944471588290644) (lf 114354578456624) (lf 117657945956486)) (node (lf 114912724082829) (lf 1144037459110920222) (lf 114912724082829) (lf 114912724082829)) (node (lf 893003) (lf 9298185936127558189114) (lf 893003) (lf 893003)) (node (lf 3350935) (lf 90169349013516) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 95660598984732) (lf 29140078370853) (lf 29140078370853)) (node (lf 132506252353741) (lf 1135023662652096556) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662171728) (lf 8855446078252865290324) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3506545) (lf 999913476015652878) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1630343) (lf 8925921324) (lf 107762206408726) (lf 1630343)) (node (lf 11363716797751741530132) (lf 15301640220) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53332287348821) (lf 8855274923874838855732) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712114393) (lf 124809469132820) (lf 16712114393) (lf 16712114393))) (node (node (lf 3288473613) (lf 102263507337270) (lf 14898626592) (lf 3288473613)) (node (lf 56630687948871) (lf 954865381221548062) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709958062288) (lf 15033172022) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359007) (lf 1022431477910601798) (lf 3359007) (lf 3359007))) (node (node (lf 118757524684948) (lf 15435874309) (lf 122059749982264) (lf 118757524684948)) (node (lf 8707854109071898083468) (lf 11677319212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859787) (lf 9371909871923351961676) (lf 1859787) (lf 1859787)) (node (lf 3490127) (lf 114358605185036) (lf 3490127) (lf 3490127))) (node (node (lf 783718705347707014) (lf 954858784151683100) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14430150867) (lf 1144040757645852716) (lf 14430150867) (lf 14430150867)) (node (lf 679987) (lf 138552827412566) (lf 679987) (lf 679987)) (node (lf 3416479) (lf 7969687075554907602964) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253521) (lf 126452763508780) (lf 972862187813208090) (lf 1253521)) (node (lf 66524279136281) (lf 1144050653250650140) (lf 66524279136281) (lf 66524279136281)) (node (lf 136903762043033) (lf 8265096207105371308084) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980484317) (lf 936833391532834842) (lf 16980484317) (lf 16980484317))) (node (node (lf 10134659219) (lf 12482723845) (lf 14899970080) (lf 10134659219)) (node (lf 5973286981) (lf 954876376337989662) (lf 5973286981) (lf 5973286981)) (node (lf 9003074083391570215076) (lf 7600977394952135344186) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457325) (lf 78074720927756) (lf 3457325) (lf 3457325))) (node (node (lf 15944730714125) (lf 1026943869403299936) (lf 14765719640) (lf 15944730714125)) (node (lf 122609439695047) (lf 112155286749228) (lf 122609439695047) (lf 122609439695047)) (node (lf 7315497005) (lf 9372062994310682837068) (lf 7315497005) (lf 7315497005)) (node (lf 3211609) (lf 7305586271203111387150) (lf 3211609) (lf 3211609))) (node (node (lf 3959791659) (lf 116553870131228) (lf 3959791659) (lf 3959791659)) (node (lf 121510599237843) (lf 7527109347266800336942) (lf 121510599237843) (lf 121510599237843)) (node (lf 1728691) (lf 136354743648356) (lf 1728691) (lf 1728691)) (node (lf 95666571690012) (lf 90169885884436) (lf 95666571690012) (lf 95666571690012))))) (node (node (node (node (lf 1335429) (lf 136348368306204) (lf 693636809745448982) (lf 1335429)) (node (lf 11142328842320922066958) (lf 13690830876) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 9003002017000365523092) (lf 117659421818926) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 9372026979807314968678) (lf 16443547861) (lf 16443547861))) (node (node (lf 7453250302387237781643) (lf 1026916381478387758) (lf 107762474844186) (lf 7453250302387237781643)) (node (lf 1532079) (lf 1035923578652311582) (lf 1532079) (lf 1532079)) (node (lf 138553499295956) (lf 9298185932829023305780) (lf 138553499295956) (lf 138553499295956)) (node (lf 3227913) (lf 1859616) (lf 3227913) (lf 3227913))) (node (node (lf 7822230218758660702340) (lf 1135019265209892940) (lf 11140464678) (lf 7822230218758660702340)) (node (lf 1679437) (lf 1135024762163740702) (lf 1679437) (lf 1679437)) (node (lf 16711983305) (lf 8855401027962940342330) (lf 16711983305) (lf 16711983305)) (node (lf 3522871) (lf 747674506507845644) (lf 3522871) (lf 3522871))) (node (node (lf 87046200935750735069642768) (lf 112155286552604) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 101553310987325458780586000) (lf 1117004865827602476) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114734831) (lf 8486466160781729382484) (lf 17114734831) (lf 17114734831)) (node (lf 3457383) (lf 9529720846) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1155205) (lf 123151745007621) (lf 10066591766) (lf 1155205)) (node (lf 3691421747) (lf 1035944469373550620) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631495) (lf 954862082686631988) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130775) (lf 1022425976594284558) (lf 16712130775) (lf 16712130775))) (node (node (lf 113811198713999) (lf 1008905279020367877) (lf 936839987327189024) (lf 113811198713999)) (node (lf 55531042086981) (lf 102258474139678) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556769360) (lf 954876376337989686) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162391) (lf 1859632) (lf 3162391) (lf 3162391))) (node (node (lf 2214797335) (lf 1135023663390621780) (lf 13153894448) (lf 2214797335)) (node (lf 114912724033677) (lf 1135033558256893982) (lf 114912724033677) (lf 114912724033677)) (node (lf 811051) (lf 9372080998813587701818) (lf 811051) (lf 811051)) (node (lf 3342661) (lf 882782497342357516) (lf 3342661) (lf 3342661))) (node (node (lf 88255274378863047984037892) (lf 112155286667292) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 132506252353681) (lf 1035945568885194796) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194321) (lf 9371972926716181774420) (lf 16175194321) (lf 16175194321)) (node (lf 3473779) (lf 14765113358) (lf 3473779) (lf 3473779)))) (node (node (node (lf 598021) (lf 112159246352428) (lf 999913476552523798) (lf 598021)) (node (lf 12148170901) (lf 16912449564) (lf 12148170901) (lf 12148170901)) (node (lf 103972048137830297584173128) (lf 8265060178308352278580) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1007675) (lf 1022401787874983958) (lf 1007675) (lf 1007675))) (node (node (lf 5436219409) (lf 117656670355510) (lf 972885277557686304) (lf 5436219409)) (node (lf 127008023044291) (lf 1080966172666970142) (lf 127008023044291) (lf 127008023044291)) (node (lf 843875) (lf 16643981366) (lf 843875) (lf 843875)) (node (lf 3211553) (lf 124809335406672) (lf 3211553) (lf 3211553))) (node (node (lf 32437673615371) (lf 16643981317) (lf 1802296) (lf 32437673615371)) (node (lf 43435743043599) (lf 98959670804524) (lf 43435743043599) (lf 43435743043599)) (node (lf 1663147) (lf 131955086458956) (lf 1663147) (lf 1663147)) (node (lf 3342673) (lf 14899314700) (lf 3342673) (lf 3342673))) (node (node (lf 1384489) (lf 98959670804508) (lf 1384489) (lf 1384489)) (node (lf 14430134419) (lf 7527082325669036064814) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 8855464093750886432854) (lf 2007267) (lf 2007267)) (node (lf 3539325) (lf 738671705165398036) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1646745) (lf 138547525812268) (lf 738675004505620506) (lf 1646745)) (node (lf 1531963) (lf 102258474057758) (lf 1531963) (lf 1531963)) (node (lf 136903762026697) (lf 9150539922645040398388) (lf 136903762026697) (lf 136903762026697)) (node (lf 1720444884832141422) (lf 124809334964250) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10403111059) (lf 1008908580038639674) (lf 7674593222366639472676) (lf 10403111059)) (node (lf 14564270279) (lf 1080977167783411742) (lf 14564270279) (lf 14564270279)) (node (lf 13208400242012121219142) (lf 8855355991966666555450) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408175) (lf 7231790286609372577804) (lf 3408175) (lf 3408175))) (node (node (lf 1279038238836817932) (lf 1117018060839911524) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8781650092566125297862) (lf 123151745204268) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484325) (lf 8855392031758801862734) (lf 16980484325) (lf 16980484325)) (node (lf 3318163) (lf 693632410088325134) (lf 3318163) (lf 3318163))) (node (node (lf 11745452195) (lf 125351036895260) (lf 11745452195) (lf 11745452195)) (node (lf 121510330785941) (lf 8264979110216524578862) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131109) (lf 138553901154406) (lf 8121131109) (lf 8121131109)) (node (lf 102263507337244) (lf 9932505108) (lf 102263507337244) (lf 102263507337244)))))) (node (node (node (node (node (lf 155653) (lf 117656804573212) (lf 990899680093700116) (lf 155653)) (node (lf 837765199679471754) (lf 139646432886812) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 134704738771141) (lf 8412634127599762243630) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566517) (lf 138555109113976) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812045835) (lf 95666437537838) (lf 990883187821690906) (lf 1812045835)) (node (lf 11585104749883086422042) (lf 123151745122334) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8265118743802991411352) (lf 9371909858729212428340) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 17114718431) (lf 16845586458) (lf 17114718431) (lf 17114718431))) (node (node (lf 7748434236364146507923) (lf 1135009369605242938) (lf 11006246948) (lf 7748434236364146507923)) (node (lf 14564335817) (lf 14227767326) (lf 14564335817) (lf 14564335817)) (node (lf 15503777959) (lf 8412643141396086767674) (lf 15503777959) (lf 15503777959)) (node (lf 3260721) (lf 81373255860236) (lf 3260721) (lf 3260721))) (node (node (lf 17044242358287) (lf 1144040758115811430) (lf 17044242358287) (lf 17044242358287)) (node (lf 8781650092016033906830) (lf 12482723884) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 126457662455886) (lf 7584211047) (lf 7584211047)) (node (lf 3490145) (lf 7674539167076483022862) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1204363) (lf 8925839390) (lf 990876590483390486) (lf 1204363)) (node (lf 16040452263) (lf 1135019264605519900) (lf 16040452263) (lf 16040452263)) (node (lf 12618104419557713788998) (lf 136351119769646) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147495) (lf 124803965452300) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000834017446539126980612) (lf 1144009971924451374) (lf 118757591285786) (lf 81000834017446539126980612)) (node (lf 4765294659) (lf 98959670804510) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862871) (lf 918836583665713206) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244301) (lf 15235055652) (lf 3244301) (lf 3244301))) (node (node (lf 84022336846697872777953286) (lf 1144027564110495822) (lf 7674737338654227218470) (lf 84022336846697872777953286)) (node (lf 59928820162573) (lf 16107044894) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117024664420122792) (lf 131953878499386) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3309881) (lf 972854491231813644) (lf 3309881) (lf 3309881))) (node (node (lf 11476967587) (lf 123151745007644) (lf 11476967587) (lf 11476967587)) (node (lf 114912858316945) (lf 1080977167783411756) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911023) (lf 126458065109076) (lf 16040911023) (lf 16040911023)) (node (lf 3506539) (lf 936826793187737614) (lf 3506539) (lf 3506539)))) (node (node (node (lf 122887) (lf 139646903238686) (lf 747680005273993238) (lf 122887)) (node (lf 12148170899) (lf 14362001436) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 7527109350565335220276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 1022399588717477908) (lf 2039929) (lf 2039929))) (node (node (lf 927837190347636870) (lf 1035926879268028468) (lf 118753161773088) (lf 927837190347636870)) (node (lf 7822338331541218279556) (lf 442398) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025212113) (lf 1135023662652096566) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162395) (lf 15235514424) (lf 3162395) (lf 3162395))) (node (node (lf 5972893717) (lf 1026938371710943318) (lf 13959299120) (lf 5972893717)) (node (lf 121509793800333) (lf 1144052852273938462) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056429) (lf 9371873843126332932172) (lf 2056429) (lf 2056429)) (node (lf 3375437) (lf 936825693676175372) (lf 3375437) (lf 3375437))) (node (node (lf 1026919682161262724) (lf 123151745122332) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8855446076609906933904) (lf 16107044908) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958547) (lf 9372062998708729348180) (lf 958547) (lf 958547)) (node (lf 3424633) (lf 7969669061156398088212) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1253511) (lf 360453) (lf 14899396630) (lf 1253511)) (node (lf 31339772698647) (lf 1144039658134208540) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509781) (lf 7822347327737772490804) (lf 123709622509781) (lf 123709622509781)) (node (lf 1711436586065756268) (lf 124809334931478) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1204243) (lf 131950321729590) (lf 13288128544) (lf 1204243)) (node (lf 8486466157489772093574) (lf 13690830878) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859747) (lf 1135030259721961526) (lf 1859747) (lf 1859747)) (node (lf 3309861) (lf 1859804) (lf 3309861) (lf 3309861))) (node (node (lf 10403070090) (lf 16912539772) (lf 14765555780) (lf 10403070090)) (node (lf 114912858300559) (lf 963869282075574316) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194637) (lf 8486529206778466173004) (lf 7584194637) (lf 7584194637)) (node (lf 3490133) (lf 999880490666328078) (lf 3490133) (lf 3490133))) (node (node (lf 3825541157) (lf 12080021532) (lf 3825541157) (lf 3825541157)) (node (lf 46734814781461) (lf 9371756733043346669614) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 125359358771296) (lf 2023635) (lf 2023635)) (node (lf 3473791) (lf 972858889278324756) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 286731) (lf 1105948) (lf 118757188632596) (lf 286731)) (node (lf 11068532859376786292772) (lf 1008908577555300380) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510330671253) (lf 9298086850338686091310) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980582645) (lf 8855473106447699329120) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476770955) (lf 918829990421299246) (lf 122056125841434) (lf 11476770955)) (node (lf 12550824091) (lf 139646432804894) (lf 12550824091) (lf 12550824091)) (node (lf 9150593986187708924056) (lf 131953475846196) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3416479) (lf 15234170912) (lf 3416479) (lf 3416479))) (node (node (lf 83418980732527781374738436) (lf 954875280114745420) (lf 990899681167441956) (lf 83418980732527781374738436)) (node (lf 5302231115) (lf 1080980466318344222) (lf 5302231115) (lf 5302231115)) (node (lf 16712081639) (lf 8265096210403906191418) (lf 16712081639) (lf 16712081639)) (node (lf 3424565) (lf 82472767504396) (lf 3424565) (lf 3424565))) (node (node (lf 1288046537603203086) (lf 1135043454465704056) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 62127843434569) (lf 1144016568389681196) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735143) (lf 139651802185806) (lf 8523735143) (lf 8523735143)) (node (lf 3424613) (lf 78068547059726) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597587) (lf 102263507337246) (lf 82467130441750) (lf 1597587)) (node (lf 62125695672361) (lf 1035941170838618140) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748119) (lf 9298185929530488422446) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 16845471756) (lf 8523800663) (lf 8523800663))) (node (node (lf 918813498284261508) (lf 918833289090400308) (lf 747687700647411744) (lf 918813498284261508)) (node (lf 13624729795) (lf 954862082686615582) (lf 13624729795) (lf 13624729795)) (node (lf 123160269340878) (lf 1008908577555300406) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244303) (lf 124809469280294) (lf 3244303) (lf 3244303))) (node (node (lf 118207768879251) (lf 1008922873689800788) (lf 118758396592166) (lf 118207768879251)) (node (lf 12249124496039062568972) (lf 1026943867054456862) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1117024664285675688) (lf 8855446063959214129210) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3473723) (lf 7231862344203410636812) (lf 3473723) (lf 3473723))) (node (node (lf 12013887651) (lf 136347495153692) (lf 12013887651) (lf 12013887651)) (node (lf 123709085573265) (lf 1008922871206674476) (lf 123709085573265) (lf 123709085573265)) (node (lf 1974385) (lf 139652204838996) (lf 1974385) (lf 1974385)) (node (lf 3441009) (lf 936826793187803150) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1171591) (lf 98964972404780) (lf 122055857471510) (lf 1171591)) (node (lf 1482805) (lf 1135024762163740700) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 102266661453876) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466033208) (lf 1022425976996937748) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3288473615) (lf 1135006071070359604) (lf 107756703383584) (lf 3288473615)) (node (lf 8412670172896167501956) (lf 139646432886814) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1013431976714764496) (lf 1035945568885194806) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473693) (lf 13154148420) (lf 3473693) (lf 3473693))) (node (node (lf 10268893333) (lf 15301910628) (lf 122059078811704) (lf 10268893333)) (node (lf 8707800064226900869260) (lf 918829986595848236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056431) (lf 117661435084876) (lf 2056431) (lf 2056431)) (node (lf 3359055) (lf 990899679556829196) (lf 3359055) (lf 3359055))) (node (node (lf 56628540203047) (lf 138546786959388) (lf 56628540203047) (lf 56628540203047)) (node (lf 5704933443) (lf 1144037459110920236) (lf 5704933443) (lf 5704933443)) (node (lf 974899) (lf 126458199326806) (lf 974899) (lf 974899)) (node (lf 3219847) (lf 693635709696950292) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1253509) (lf 123151745122309) (lf 84666153697306) (lf 1253509)) (node (lf 31339772813353) (lf 1135039055815114780) (lf 31339772813353) (lf 31339772813353)) (node (lf 136904298930391) (lf 9371873829932193398836) (lf 136904298930391) (lf 136904298930391)) (node (lf 1711436586065756268) (lf 124804904779802) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5570207763) (lf 139647037456438) (lf 13959299104) (lf 5570207763)) (node (lf 5436416071) (lf 1117004865827602462) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076771388835266596) (lf 1135039055815114806) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 639588115048153100) (lf 3309863) (lf 3309863))) (node (node (lf 102264984453258) (lf 17046757502) (lf 122060556337232) (lf 102264984453258)) (node (lf 131406606508239) (lf 1080962874132037676) (lf 131406606508239) (lf 131406606508239)) (node (lf 7315693613) (lf 8855473095452583051340) (lf 7315693613) (lf 7315693613)) (node (lf 3473751) (lf 675618012652552206) (lf 3473751) (lf 3473751))) (node (node (lf 1384613) (lf 1116991671687872540) (lf 1384613) (lf 1384613)) (node (lf 12544308436063486623764) (lf 11677384750) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056371) (lf 139653010145376) (lf 2056371) (lf 2056371)) (node (lf 2953019397) (lf 7231862348601457147924) (lf 2953019397) (lf 2953019397))))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353386082332) (lf 693636808134836246) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 1144016568389681180) (lf 26941189316623) (lf 26941189316623)) (node (lf 8117540287063797563540) (lf 8855392014166615818286) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549861) (lf 9372063007504822370404) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624270987) (lf 11678031918) (lf 122056125906970) (lf 13624270987)) (node (lf 16980074677) (lf 954858784151683102) (lf 16980074677) (lf 16980074677)) (node (lf 139103053717709) (lf 9298167918430513791028) (lf 139103053717709) (lf 139103053717709)) (node (lf 3383707) (lf 15235530784) (lf 3383707) (lf 3383707))) (node (node (lf 117110136316053) (lf 1026932874152804428) (lf 14765293604) (lf 117110136316053)) (node (lf 13893198019) (lf 14362001438) (lf 13893198019) (lf 13893198019)) (node (lf 16711999657) (lf 9371900854828492554298) (lf 16711999657) (lf 16711999657)) (node (lf 3408183) (lf 7969687071156861091852) (lf 3408183) (lf 3408183))) (node (node (lf 53328528793617) (lf 98959536406556) (lf 53328528793617) (lf 53328528793617)) (node (lf 62128917192781) (lf 13690830892) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735087) (lf 9372026966613175435342) (lf 8523735087) (lf 8523735087)) (node (lf 3359079) (lf 972855590743441422) (lf 3359079) (lf 3359079)))) (node (node (node (lf 172037) (lf 1089566) (lf 972859988789952534) (lf 172037)) (node (lf 11216124826914795094032) (lf 1144027563506122780) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415303) (lf 9372080992216517935150) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 1130488178395004942) (lf 7986667575) (lf 7986667575))) (node (node (lf 43433863667727) (lf 12080685108) (lf 11006148640) (lf 43433863667727)) (node (lf 46734412161093) (lf 1116991671687872542) (lf 46734412161093) (lf 46734412161093)) (node (lf 139652943757518) (lf 13690830902) (lf 139652943757518) (lf 139652943757518)) (node (lf 3227925) (lf 15234170928) (lf 3227925) (lf 3227925))) (node (node (lf 117657878806662) (lf 1080980467727859796) (lf 14898626608) (lf 117657878806662)) (node (lf 121509793849541) (lf 1080989262411497502) (lf 121509793849541) (lf 121509793849541)) (node (lf 892971) (lf 9371972912422530613306) (lf 892971) (lf 892971)) (node (lf 3547567) (lf 747674507178983436) (lf 3547567) (lf 3547567))) (node (node (lf 55528894308389) (lf 98959536521244) (lf 55528894308389) (lf 55528894308389)) (node (lf 123709085556881) (lf 1144030862041055276) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657386792662171696) (lf 9371954912317672259668) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3359091) (lf 114358739402766) (lf 3359091) (lf 3359091)))) (node (node (node (lf 139269) (lf 102263507337260) (lf 999907978994302998) (lf 139269)) (node (lf 11363716796102272647188) (lf 15435874332) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426882133) (lf 7600977391653600460852) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905708437720) (lf 9932922900) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5435957261) (lf 112159112134710) (lf 458784) (lf 5435957261)) (node (lf 98530627489893313900199942) (lf 12482723870) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709823844560) (lf 15301640246) (lf 123709823844560) (lf 123709823844560)) (node (lf 3408159) (lf 1022435875957178438) (lf 3408159) (lf 3408159))) (node (node (lf 1269787) (lf 15436144742) (lf 13959299128) (lf 1269787)) (node (lf 1695823) (lf 1080959575597105196) (lf 1695823) (lf 1695823)) (node (lf 1859755) (lf 123158993305676) (lf 1859755) (lf 1859755)) (node (lf 3178833) (lf 118756651761676) (lf 3178833) (lf 3178833))) (node (node (lf 1035920284480454790) (lf 11677319196) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14295916739) (lf 1144052852273938476) (lf 14295916739) (lf 14295916739)) (node (lf 111830139851395718072385586) (lf 139652339056726) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3441021) (lf 990876590349172756) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1384593) (lf 131948911886341) (lf 120956614082586) (lf 1384593)) (node (lf 11511025036863824265240) (lf 1144052852273938460) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622493385) (lf 8412670159695316156468) (lf 123709622493385) (lf 123709622493385)) (node (lf 1139548161054703836) (lf 1022431474957811738) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10403094675) (lf 12483338298) (lf 1802272) (lf 10403094675)) (node (lf 5973352521) (lf 13825064990) (lf 5973352521) (lf 5973352521)) (node (lf 1892455) (lf 7896125300132025040954) (lf 1892455) (lf 1892455)) (node (lf 3506477) (lf 666609712812425228) (lf 3506477) (lf 3506477))) (node (node (lf 18143888187405) (lf 1080987063388209157) (lf 14899937368) (lf 18143888187405)) (node (lf 122609439694991) (lf 116553870131244) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175177957) (lf 9372081008709192351820) (lf 16175177957) (lf 16175177957)) (node (lf 3227993) (lf 990874390923231246) (lf 3227993) (lf 3227993))) (node (node (lf 3959808043) (lf 117653515976732) (lf 3959808043) (lf 3959808043)) (node (lf 119311307530437) (lf 7822257252446690033710) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056518695862450) (lf 138553766936676) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 98964972404764) (lf 7674593213570546450452) (lf 98964972404764) (lf 98964972404764))))) (node (node (node (node (lf 1597573) (lf 138547391594524) (lf 7231817313704694988822) (lf 1597573)) (node (lf 11745452199) (lf 1008918473160097820) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 123156980039726) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443547829) (lf 9372081032898448162936) (lf 16443547829) (lf 16443547829))) (node (node (lf 1155085) (lf 1035923580733145134) (lf 108861986488346) (lf 1155085)) (node (lf 2089147) (lf 1080959575597105182) (lf 2089147) (lf 2089147)) (node (lf 138553499295948) (lf 9371972909123995729972) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260681) (lf 2056224) (lf 3260681) (lf 3260681))) (node (node (lf 954862087049461892) (lf 1144026464464650316) (lf 936839987327336486) (lf 954862087049461892)) (node (lf 44535388921925) (lf 1144031961552699422) (lf 44535388921925) (lf 44535388921925)) (node (lf 16711983273) (lf 9371909862027747311674) (lf 16711983273) (lf 16711983273)) (node (lf 3178809) (lf 76969035431948) (lf 3178809) (lf 3178809))) (node (node (lf 10625756950164884619280) (lf 113254932398108) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 101553901350691461298454544) (lf 1135019264605519916) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194319) (lf 8855401042256591503444) (lf 16175194319) (lf 16175194319)) (node (lf 3539303) (lf 6125057700878335901710) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1220741) (lf 123151745007623) (lf 6125057705276382412822) (lf 1220741)) (node (lf 3959857203) (lf 1080980466318344220) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631447) (lf 12080037940) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783975) (lf 124809469083662) (lf 17114783975) (lf 17114783975))) (node (node (lf 113811198697611) (lf 1008905281503756340) (lf 972868784883023904) (lf 113811198697611)) (node (lf 97926090784102505085681668) (lf 112155286749214) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401054597152) (lf 13825065014) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211543) (lf 1007664) (lf 3211543) (lf 3211543))) (node (node (lf 3825410071) (lf 1144030862511161428) (lf 122059078811696) (lf 3825410071)) (node (lf 130306960662733) (lf 1135039055815114782) (lf 130306960662733) (lf 130306960662733)) (node (lf 614443) (lf 113263388508236) (lf 614443) (lf 614443)) (node (lf 3211591) (lf 936825693676109836) (lf 3211591) (lf 3211591))) (node (node (lf 88255274414891845003001860) (lf 113254932512796) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8855446076609906966728) (lf 1080981565829988396) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175177937) (lf 8855473099850629562452) (lf 16175177937) (lf 16175177937)) (node (lf 3506547) (lf 14899331086) (lf 3506547) (lf 3506547)))) (node (node (node (lf 598041) (lf 116557158711340) (lf 114359276273686) (lf 598041)) (node (lf 99517816152213) (lf 17046683676) (lf 99517816152213) (lf 99517816152213)) (node (lf 103971162662587912732344344) (lf 8855355988668131672116) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072827) (lf 1130488178931875862) (lf 2072827) (lf 2072827))) (node (node (lf 9731956877) (lf 442373) (lf 122058944577568) (lf 9731956877)) (node (lf 127008023109831) (lf 1116994970222805022) (lf 127008023109831) (lf 127008023109831)) (node (lf 811075) (lf 16912449590) (lf 811075) (lf 811075)) (node (lf 3244321) (lf 13959454800) (lf 3244321) (lf 3244321))) (node (node (lf 85231410240267290920763402) (lf 16644087928) (lf 1818680) (lf 85231410240267290920763402)) (node (lf 12322920481182758551622) (lf 837768490630152236) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9224444023323630321834) (lf 136353133035596) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375445) (lf 5534689832924518449166) (lf 3375445) (lf 3375445))) (node (node (lf 2751782949) (lf 837768490630152220) (lf 2751782949) (lf 2751782949)) (node (lf 963886882651390098) (lf 98967723868206) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2007251) (lf 9371972927815693402198) (lf 2007251) (lf 2007251)) (node (lf 3359103) (lf 747678904554356756) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1646761) (lf 139646903238700) (lf 738675005042491418) (lf 1646761)) (node (lf 1414197357163462698) (lf 112155286667294) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 136903762026649) (lf 9298113875234985246772) (lf 136903762026649) (lf 136903762026649)) (node (lf 210015244730486) (lf 124809469181978) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 12013723795) (lf 1026922978548154426) (lf 7969741127546529169444) (lf 12013723795)) (node (lf 1646791) (lf 1117005965339246622) (lf 1646791) (lf 1646791)) (node (lf 13208400242012121219110) (lf 9150503897146556252218) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440943) (lf 7674512144379207122956) (lf 3440943) (lf 3440943))) (node (node (lf 1279039888305586188) (lf 1135032459349426276) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8191291231262545068174) (lf 138546787041324) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906676941) (lf 9298113889528636407886) (lf 15906676941) (lf 15906676941)) (node (lf 3375457) (lf 693632411162066958) (lf 3375457) (lf 3375457))) (node (node (lf 12550791339) (lf 126450682740764) (lf 12550791339) (lf 12550791339)) (node (lf 117112149942421) (lf 8412553062806469427246) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131093) (lf 139653412798566) (lf 8121131093) (lf 8121131093)) (node (lf 113254932381701) (lf 972858889278521364) (lf 113254932381701) (lf 113254932381701)))))) (node (node (node (node (node (lf 548869) (lf 229381) (lf 108861583835156) (lf 548869)) (node (lf 26941055131661) (lf 927843783054671900) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 8855355985369596788782) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852564565) (lf 139654620758136) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812062219) (lf 837765192095219717) (lf 91269800181786) (lf 1812062219)) (node (lf 1532083) (lf 131948911886366) (lf 1532083) (lf 1532083)) (node (lf 9150593986187843240088) (lf 123157382692916) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 1148555360443678942) (lf 124805575901216) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1220629) (lf 1144016568389681157) (lf 936838887815708708) (lf 1220629)) (node (lf 1712329) (lf 1008922871206674462) (lf 1712329) (lf 1712329)) (node (lf 9076870067985174806694) (lf 8855364999165921312826) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309873) (lf 675616912067182604) (lf 3309873) (lf 3309873))) (node (node (lf 1288047087694594070) (lf 1144040758250029158) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 1712209) (lf 1008908577555300396) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 131955220676686) (lf 8523751535) (lf 8523751535)) (node (lf 3514795) (lf 990876589946519566) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 98959536406533) (lf 999883789738131478) (lf 1335435)) (node (lf 16040452239) (lf 1144026463994478620) (lf 16040452239) (lf 16040452239)) (node (lf 12618104419557713788950) (lf 138550143057966) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147479) (lf 1022435872064864268) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000834017453136398098436) (lf 98964972421172) (lf 122060555894810) (lf 81000834017453136398098436)) (node (lf 13356277955) (lf 837768490630152222) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862863) (lf 954865381221548086) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260685) (lf 1022425978204897318) (lf 3260685) (lf 3260685))) (node (node (lf 84023517438318590189256710) (lf 14227767301) (lf 990906278371524646) (lf 84023517438318590189256710)) (node (lf 12249124497688531386436) (lf 16643981342) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1080990369708572840) (lf 136351925076026) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3359035) (lf 122055186186252) (lf 3359035) (lf 3359035))) (node (node (lf 12013838499) (lf 125351036698652) (lf 12013838499) (lf 12013838499)) (node (lf 123709085573321) (lf 1144027563506122796) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718415) (lf 131955623329876) (lf 17114718415) (lf 17114718415)) (node (lf 3285391) (lf 972855590743572494) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 139647037456414) (lf 7305658333195195957270) (lf 188423)) (node (lf 12550824099) (lf 1026938369496236060) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 7600896326860307644468) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528305946681) (lf 1022401787740766228) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1187857) (lf 1080962874132037637) (lf 14764343328) (lf 1187857)) (node (lf 8412634141899923931268) (lf 125351036895262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025179345) (lf 1144030862041055286) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195163) (lf 15235530808) (lf 3195163) (lf 3195163))) (node (node (lf 3825475609) (lf 15033171973) (lf 14496235568) (lf 3825475609)) (node (lf 130306960629901) (lf 810743593928343596) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941707) (lf 116561923440716) (lf 1941707) (lf 1941707)) (node (lf 3440973) (lf 122055186382860) (lf 3440973) (lf 3440973))) (node (node (lf 1026919682362613892) (lf 126450682658844) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8855446076609772716176) (lf 16643981356) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958515) (lf 9372081013107238862932) (lf 958515) (lf 958515)) (node (lf 3449251) (lf 999881590580625428) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1384583) (lf 1089580) (lf 738675003700281370) (lf 1384583)) (node (lf 11437512781245968695334) (lf 1117019159478976540) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 119311441764553) (lf 113261777895476) (lf 119311441764553) (lf 119311441764553)) (node (lf 1711436586065756268) (lf 124809469149206) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1543675923) (lf 136348368306230) (lf 972891874627551264) (lf 1543675923)) (node (lf 8486466157489704943750) (lf 1008918473160097822) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 1144037459110920246) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 2056412) (lf 3162407) (lf 3162407))) (node (node (lf 12483518610) (lf 17046683653) (lf 14899773508) (lf 12483518610)) (node (lf 122609573945543) (lf 12080021548) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194605) (lf 8855464088253328293964) (lf 7584194605) (lf 7584194605)) (node (lf 3359063) (lf 81373390077966) (lf 3359063) (lf 3359063))) (node (node (lf 3825606697) (lf 1026919677798285340) (lf 3825606697) (lf 3825606697)) (node (lf 48933972254741) (lf 837765192095285294) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 131956428636256) (lf 2023603) (lf 2023603)) (node (lf 3506559) (lf 122055723057172) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548875) (lf 123154228576284) (lf 122060555845652) (lf 548875)) (node (lf 11068532859376786292748) (lf 1026922976333217820) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 134705007206549) (lf 7896161322331974303790) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114405) (lf 9372081019704308629600) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624254603) (lf 954858787440328750) (lf 10335158298) (lf 13624254603)) (node (lf 12550758555) (lf 95661135872030) (lf 12550758555) (lf 12550758555)) (node (lf 123709890928845) (lf 136351522422836) (lf 123709890928845) (lf 123709890928845)) (node (lf 3449251) (lf 124808529051680) (lf 3449251) (lf 3449251))) (node (node (lf 83418980840614172431630340) (lf 13690830853) (lf 999907979933827108) (lf 83418980840614172431630340)) (node (lf 13893214411) (lf 1117009263874179102) (lf 13893214411) (lf 13893214411)) (node (lf 16175128777) (lf 8412670162993851039802) (lf 16175128777) (lf 16175128777)) (node (lf 3473717) (lf 693631311650439180) (lf 3473717) (lf 3473717))) (node (node (lf 18144022470681) (lf 1144052852877934716) (lf 18144022470681) (lf 18144022470681)) (node (lf 62128917192783) (lf 927853678659469356) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 8855446074954330406990) (lf 7449927759) (lf 7449927759)) (node (lf 3457381) (lf 78069083930638) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597603) (lf 113258757996574) (lf 882787994900365334) (lf 1597603)) (node (lf 62125695672337) (lf 1080977167783411740) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881991) (lf 9371972905825460846638) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 1022399588314824718) (lf 8523800631) (lf 8523800631))) (node (node (lf 112159649513604) (lf 927840488345157684) (lf 90163174998048) (lf 112159649513604)) (node (lf 14161600707) (lf 12080021534) (lf 14161600707) (lf 14161600707)) (node (lf 139653010940118) (lf 1026922976333217846) (lf 139653010940118) (lf 139653010940118)) (node (lf 3260687) (lf 11140882470) (lf 3260687) (lf 3260687))) (node (node (lf 83573018345606) (lf 1026937272199315540) (lf 14765309990) (lf 83573018345606)) (node (lf 12249124497688531337228) (lf 1080987063388209182) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909421) (lf 9371954898024021098554) (lf 909421) (lf 909421)) (node (lf 3506491) (lf 990882087370522636) (lf 3506491) (lf 3506491))) (node (node (lf 8338730055520019054755) (lf 138546786844700) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 132505178595473) (lf 1035944469373550636) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856716849) (lf 8412724220483030745172) (lf 62129856716849) (lf 62129856716849)) (node (lf 3457393) (lf 9529917454) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1237127) (lf 98965106622508) (lf 10066788374) (lf 1237127)) (node (lf 31339638464533) (lf 1144031961552699420) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 8264979113515059462196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988130136120) (lf 1022431474555158548) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 5435957263) (lf 1144013270325116980) (lf 114354578456608) (lf 5435957263)) (node (lf 1630279) (lf 918836583665713182) (lf 1630279) (lf 1630279)) (node (lf 123709958095064) (lf 1117010363385823286) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490077) (lf 15235317828) (lf 3490077) (lf 3490077))) (node (node (lf 14563877015) (lf 15301640199) (lf 13288128568) (lf 14563877015)) (node (lf 8707854109071898132620) (lf 954858784151683116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958091) (lf 8412679180088710447180) (lf 1958091) (lf 1958091)) (node (lf 3440975) (lf 999907978323214348) (lf 3440975) (lf 3440975))) (node (node (lf 88858040197222780681601030) (lf 139646432804892) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5704933395) (lf 1080990361923141676) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 131955757547606) (lf 811091) (lf 811091)) (node (lf 3375485) (lf 693635710233821204) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1384581) (lf 125351036813317) (lf 882790193923620890) (lf 1384581)) (node (lf 66524279136309) (lf 1144046255204073500) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709622509721) (lf 7896161325630509187124) (lf 123709622509721) (lf 123709622509721)) (node (lf 208915598835820) (lf 137999044313114) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1812127763) (lf 918836587491065914) (lf 122060286918688) (lf 1812127763)) (node (lf 5973286983) (lf 1135019264605519902) (lf 5973286983) (lf 5973286983)) (node (lf 15906676933) (lf 1144046255204073526) (lf 15906676933) (lf 15906676933)) (node (lf 3375405) (lf 639588116121894924) (lf 3375405) (lf 3375405))) (node (node (lf 18143888236565) (lf 1026943867054456837) (lf 14765654096) (lf 18143888236565)) (node (lf 122609573945487) (lf 1144013269854748716) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389501005) (lf 9371981929517390020684) (lf 8389501005) (lf 8389501005)) (node (lf 3490135) (lf 675618013189423118) (lf 3490135) (lf 3490135))) (node (node (lf 1400875) (lf 1144013269854748700) (lf 1400875) (lf 1400875)) (node (lf 12544308434414017740820) (lf 1026916379263418414) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859795) (lf 126459138850916) (lf 1859795) (lf 1859795)) (node (lf 8925839388) (lf 7969732111551181389844) (lf 8925839388) (lf 8925839388))))) (node (node (node (node (lf 1138821) (lf 126452897726492) (lf 6051225692985136201750) (lf 1138821)) (node (lf 11142328842871013457958) (lf 927853678659469340) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 9003002018649834406036) (lf 9298113871936450363438) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980549845) (lf 9372081021903331885156) (lf 16980549845) (lf 16980549845))) (node (node (lf 11476885643) (lf 11677319175) (lf 10335223834) (lf 11476885643)) (node (lf 2072757) (lf 11677319198) (lf 2072757) (lf 2072757)) (node (lf 1135030266232471756) (lf 9371954894725486215220) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3178761) (lf 16846143520) (lf 3178761) (lf 3178761))) (node (node (lf 810731505810817156) (lf 1080976069681348684) (lf 14899511332) (lf 810731505810817156)) (node (lf 13893197963) (lf 1080981565829988382) (lf 13893197963) (lf 13893197963)) (node (lf 16712081637) (lf 117660227125306) (lf 16712081637) (lf 16712081637)) (node (lf 3424567) (lf 990876589812301836) (lf 3424567) (lf 3424567))) (node (node (lf 53328528777241) (lf 3624124444) (lf 53328528777241) (lf 53328528777241)) (node (lf 62127843418129) (lf 1008918473160097836) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449731119) (lf 9372081009808703979598) (lf 7449731119) (lf 7449731119)) (node (lf 3408231) (lf 120955808776206) (lf 3408231) (lf 3408231)))) (node (node (node (lf 303109) (lf 245767) (lf 120956345647126) (lf 303109)) (node (lf 11216124826914660876304) (lf 14227767324) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441649815) (lf 837768490630168628) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114800375) (lf 124804099473422) (lf 17114800375) (lf 17114800375))) (node (node (lf 81604190059559036492267526) (lf 12080021511) (lf 91263223513120) (lf 81604190059559036492267526)) (node (lf 55530505183301) (lf 1135006070465789982) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843297) (lf 1080976068271767606) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 15235530800) (lf 3277077) (lf 3277077))) (node (node (lf 1253401) (lf 1117009264746889300) (lf 458800) (lf 1253401)) (node (lf 121509793849485) (lf 1117018059967332382) (lf 121509793849485) (lf 121509793849485)) (node (lf 909387) (lf 9298239979323086733370) (lf 909387) (lf 909387)) (node (lf 3195205) (lf 7674593209172499939340) (lf 3195205) (lf 3195205))) (node (node (lf 55528894341157) (lf 3624239132) (lf 55528894341157) (lf 55528894341157)) (node (lf 132505178579089) (lf 14362001452) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510795824) (lf 8855464092651374805076) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3391859) (lf 999917874062229518) (lf 3391859) (lf 3391859)))) (node (node (node (lf 204805) (lf 112155286667269) (lf 108861718052886) (lf 204805)) (node (lf 11363716797751741415444) (lf 16107044892) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 66526963769431) (lf 7822338320538517733428) (lf 66526963769431) (lf 66526963769431)) (node (lf 1024123) (lf 15234924564) (lf 1024123) (lf 1024123))) (node (node (lf 3288604689) (lf 113258623778870) (lf 891820483057057824) (lf 3288604689)) (node (lf 98531217821732469624815622) (lf 1008908577555300382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859683) (lf 15435874358) (lf 1859683) (lf 1859683)) (node (lf 3490079) (lf 124809335324742) (lf 3490079) (lf 3490079))) (node (node (lf 32437673631771) (lf 16107044869) (lf 122060286918712) (lf 32437673631771)) (node (lf 44535523139655) (lf 1135002771930857516) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056395) (lf 125358016593996) (lf 2056395) (lf 2056395)) (node (lf 3244369) (lf 122060555780108) (lf 3244369) (lf 3244369))) (node (node (lf 1035923583082487942) (lf 1135002771930857500) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14295916691) (lf 810743594062610478) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 8412724221582542372950) (lf 2023669) (lf 2023669)) (node (lf 3473789) (lf 999883789603913748) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1646737) (lf 136348368306220) (lf 122056125710362) (lf 1646737)) (node (lf 11511308765289750265880) (lf 95660598984734) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136904298930389) (lf 8486457135990288580660) (lf 136904298930389) (lf 136904298930389)) (node (lf 2089087) (lf 972862188551864346) (lf 2089087) (lf 2089087))) (node (node (lf 12013707411) (lf 12482723847) (lf 1818656) (lf 12013707411)) (node (lf 13490512069) (lf 1008919572671741982) (lf 13490512069) (lf 13490512069)) (node (lf 61029808136231) (lf 112162668904506) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522861) (lf 6051198665889813790732) (lf 3522861) (lf 3522861))) (node (node (lf 1279039888305635348) (lf 1035953267547095140) (lf 1818844) (lf 1279039888305635348)) (node (lf 122609439662223) (lf 117653515976748) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980517101) (lf 116562057658446) (lf 16980517101) (lf 16980517101)) (node (lf 3277145) (lf 999881590177972238) (lf 3277145) (lf 3277145))) (node (node (lf 3959775267) (lf 442396) (lf 3959775267) (lf 3959775267)) (node (lf 119311307530389) (lf 7896044228741662457902) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 139653278580836) (lf 2007157) (lf 2007157)) (node (lf 98965106622492) (lf 91269397528596) (lf 98965106622492) (lf 98965106622492))))) (node (node (node (node (lf 1138823) (lf 138547525812252) (lf 7305604289999667413014) (lf 1138823)) (node (lf 96218744414351) (lf 1026932871938015260) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 125356003328046) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 1022398488668962828) (lf 16443416757) (lf 16443416757))) (node (node (lf 42334217805837) (lf 1080959577006932014) (lf 990906277566218266) (lf 42334217805837)) (node (lf 2089135) (lf 1116988373152940062) (lf 2089135) (lf 2089135)) (node (lf 138553297895628) (lf 9298194940028278063156) (lf 138553297895628) (lf 138553297895628)) (node (lf 3293449) (lf 1022408385884373028) (lf 3293449) (lf 3293449))) (node (node (lf 954862087250813060) (lf 13825064965) (lf 122056931213350) (lf 954862087250813060)) (node (lf 44535388921869) (lf 15033171998) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712081609) (lf 123157785346106) (lf 16712081609) (lf 16712081609)) (node (lf 3211577) (lf 76969572302860) (lf 3211577) (lf 3211577))) (node (node (lf 10625756950164750401552) (lf 116553869934620) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 101553901350691461164236816) (lf 1144026463994478636) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194287) (lf 9371909876321398472788) (lf 16175194287) (lf 16175194287)) (node (lf 3359083) (lf 7305658328797149446158) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1351813) (lf 125351036698629) (lf 999889287296352278) (lf 1351813)) (node (lf 3959873587) (lf 1117009263874179100) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068487) (lf 1008905279020384308) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783959) (lf 138003608616974) (lf 17114783959) (lf 17114783959))) (node (node (lf 783705509597364358) (lf 1008905281637974068) (lf 11140382752) (lf 783705509597364358)) (node (lf 117111747289283) (lf 113254932594718) (lf 117111747289283) (lf 117111747289283)) (node (lf 193520556769312) (lf 963886874261880886) (lf 193520556769312) (lf 193520556769312)) (node (lf 3227927) (lf 2056240) (lf 3227927) (lf 3227927))) (node (node (lf 5972893719) (lf 1144030862645379156) (lf 13288128560) (lf 5972893719)) (node (lf 121510062301325) (lf 1144046255204073502) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288176133264657432618) (lf 8412643151291691417676) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227975) (lf 120955674689548) (lf 3227975) (lf 3227975))) (node (node (lf 125906229436579) (lf 116553870049308) (lf 125906229436579) (lf 125906229436579)) (node (lf 8265082710607389065360) (lf 15033172012) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507124990160) (lf 9298194957620464107604) (lf 132507124990160) (lf 132507124990160)) (node (lf 3252619) (lf 5682272796012252938260) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605869320014184452) (lf 116557292929068) (lf 999917874599100438) (lf 79791760605869320014184452)) (node (lf 12148056213) (lf 1080987063388209180) (lf 12148056213) (lf 12148056213)) (node (lf 103972048137830297584173080) (lf 9150503893848021368884) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 2089211) (lf 124804636344342) (lf 2089211) (lf 2089211))) (node (node (lf 14026940559) (lf 1089590) (lf 13153894432) (lf 14026940559)) (node (lf 7896134315035445444742) (lf 1135009369000722462) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876195) (lf 17046683702) (lf 1876195) (lf 1876195)) (node (lf 3277089) (lf 14496325720) (lf 3277089) (lf 3277089))) (node (node (lf 10404098780955983101962) (lf 16912449541) (lf 108864805060676) (lf 10404098780955983101962)) (node (lf 12322920481182758551566) (lf 918833285130780716) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1941613) (lf 138552156323916) (lf 1941613) (lf 1941613)) (node (lf 3391829) (lf 5682263785514463297550) (lf 3391829) (lf 3391829))) (node (node (lf 3288670247) (lf 918833285130780700) (lf 3288670247) (lf 3288670247)) (node (lf 1744981) (lf 8264952088618760306734) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 8855473100950141190230) (lf 2007219) (lf 2007219)) (node (lf 3383707) (lf 81367618813972) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7379454317793767374980) (lf 139647037456428) (lf 990882088310046746) (lf 7379454317793767374980)) (node (lf 1414197357163462682) (lf 113254932512798) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 136904298930377) (lf 9371900851529957670964) (lf 136904298930377) (lf 136904298930377)) (node (lf 210015244730478) (lf 138003608715290) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 14161207443) (lf 1035930177802911802) (lf 999890387747520548) (lf 14161207443)) (node (lf 14027399365) (lf 1135020364117164062) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563297027211302) (lf 9371864826031473524794) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457327) (lf 7969660049559096819724) (lf 3457327) (lf 3457327))) (node (node (lf 18144022454295) (lf 1144039658604183652) (lf 18144022454295) (lf 18144022454295)) (node (lf 8781587041621250719886) (lf 927843783054671916) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484301) (lf 9371900865823608832078) (lf 16980484301) (lf 16980484301)) (node (lf 3408225) (lf 693632411698937870) (lf 3408225) (lf 3408225))) (node (node (lf 11745452171) (lf 131948911968284) (lf 11745452171) (lf 11745452171)) (node (lf 121510599237829) (lf 9371783754641110941742) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121131061) (lf 136355548954736) (lf 8121131061) (lf 8121131061)) (node (lf 113258757996572) (lf 122055723253780) (lf 113258757996572) (lf 113258757996572)))))) (node (node (node (node (node (lf 155655) (lf 1089564) (lf 990906277163565076) (lf 155655)) (node (lf 26941055082509) (lf 954865381221548060) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704738771093) (lf 9371864819434403758126) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852564533) (lf 139654889193596) (lf 7852564533) (lf 7852564533))) (node (node (lf 9597722763) (lf 837765197128482862) (lf 936833390257504282) (lf 9597722763)) (node (lf 1532075) (lf 136347495268382) (lf 1532075) (lf 1532075)) (node (lf 9150562459341049888920) (lf 125356405981236) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3260675) (lf 124805710135328) (lf 3260675) (lf 3260675))) (node (node (lf 46732801187861) (lf 1144016568860000314) (lf 122056796995620) (lf 46732801187861)) (node (lf 1777865) (lf 1026937269984591902) (lf 1777865) (lf 1777865)) (node (lf 16175128805) (lf 7896161328929044070458) (lf 16175128805) (lf 16175128805)) (node (lf 3375413) (lf 7969669056758351577100) (lf 3375413) (lf 3375413))) (node (node (lf 1288047087694594062) (lf 1135039056419192944) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 53331750412365) (lf 1080966172666970156) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 136353267253326) (lf 7584211023) (lf 7584211023)) (node (lf 3375461) (lf 84671925010446) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597579) (lf 98964972404766) (lf 84672461881366) (lf 1597579)) (node (lf 1071952929991475342) (lf 13825064988) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104419007622332438) (lf 139649654702126) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121147447) (lf 124809334849548) (lf 8121147447) (lf 8121147447))) (node (node (lf 112709673787531) (lf 98965106638900) (lf 14765211674) (lf 112709673787531)) (node (lf 13624713411) (lf 918833285130780702) (lf 13624713411) (lf 13624713411)) (node (lf 140202699579599) (lf 963872580610506806) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162383) (lf 936839988602601510) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546404981246148614) (lf 14228168788) (lf 999913477626265638) (lf 84023517546404981246148614)) (node (lf 12248998395249496195084) (lf 16912449566) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1117019166727536808) (lf 138550948364346) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3391803) (lf 9395503116) (lf 3391803) (lf 3391803))) (node (node (lf 11476983971) (lf 126450682544156) (lf 11476983971) (lf 11476983971)) (node (lf 132505178595529) (lf 963886874261880876) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718383) (lf 136353669906516) (lf 17114718383) (lf 17114718383)) (node (lf 3375473) (lf 122055320535054) (lf 3375473) (lf 3375473)))) (node (node (node (lf 319495) (lf 95666437472300) (lf 122055857405974) (lf 319495)) (node (lf 12550824083) (lf 1080981565829988380) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 7822257255745224917044) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693419988264583256) (lf 124804502126612) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1140973581) (lf 1080962875541815348) (lf 14898561056) (lf 1140973581)) (node (lf 8412670170696942895236) (lf 136347495350302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709890961617) (lf 14362001462) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244315) (lf 811064) (lf 3244315) (lf 3244315))) (node (node (lf 5972959257) (lf 15033475168) (lf 1802288) (lf 5972959257)) (node (lf 8707854109071898132676) (lf 95661135872044) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941675) (lf 9298113888429124780108) (lf 1941675) (lf 1941675)) (node (lf 3457357) (lf 9395699724) (lf 3457357) (lf 3457357))) (node (node (lf 1368103) (lf 131948911886364) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 16912449580) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 123159664394326) (lf 974947) (lf 974947)) (node (lf 3539321) (lf 82473304375316) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1646727) (lf 360455) (lf 747682203089240090) (lf 1646727)) (node (lf 11437512781245968695318) (lf 1135033558256893980) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 136903762043093) (lf 8412643138097551884340) (lf 136903762043093) (lf 136903762043093)) (node (lf 208915598884980) (lf 10067140630) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1812111379) (lf 138547391594550) (lf 120960238354464) (lf 1812111379)) (node (lf 1646665) (lf 1026932871938015262) (lf 1646665) (lf 1646665)) (node (lf 13134604257418382426180) (lf 1135032458745249846) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3227943) (lf 1859806) (lf 3227943) (lf 3227943))) (node (node (lf 12483518602) (lf 17046741118) (lf 14765572166) (lf 12483518602)) (node (lf 131405666967751) (lf 1008905279020367916) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389501029) (lf 9150611993433217990732) (lf 8389501029) (lf 8389501029)) (node (lf 3408215) (lf 5682272792713718054926) (lf 3408215) (lf 3408215))) (node (node (lf 11342766245) (lf 1035926877187244060) (lf 11342766245) (lf 11342766245)) (node (lf 12544308436063486623812) (lf 918829986595913774) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056419) (lf 136354475212896) (lf 2056419) (lf 2056419)) (node (lf 3539327) (lf 9932374036) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286739) (lf 125351036682245) (lf 14765162516) (lf 286739)) (node (lf 11068532857727317475340) (lf 1080966172666970140) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 134704470204565) (lf 116559910174766) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114389) (lf 9298194966416557129828) (lf 16712114389) (lf 16712114389))) (node (node (lf 10403045515) (lf 963865986695086126) (lf 936833390257569818) (lf 10403045515)) (node (lf 1532085) (lf 837765192095219742) (lf 1532085) (lf 1532085)) (node (lf 139103322218709) (lf 138550545711156) (lf 139103322218709) (lf 139103322218709)) (node (lf 3482023) (lf 124809065988128) (lf 3482023) (lf 3482023))) (node (node (lf 83418980840616371656237060) (lf 13691297868) (lf 999913477492047908) (lf 83418980840616371656237060)) (node (lf 13758980291) (lf 1135023662652096542) (lf 13758980291) (lf 13758980291)) (node (lf 16175128745) (lf 8855392020763685584954) (lf 16175128745) (lf 16175128745)) (node (lf 3506485) (lf 693631312187310092) (lf 3506485) (lf 3506485))) (node (node (lf 18144022470673) (lf 2953035804) (lf 18144022470673) (lf 18144022470673)) (node (lf 62127843434513) (lf 954875276826345516) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927727) (lf 9371972923417646891086) (lf 7449927727) (lf 7449927727)) (node (lf 3506533) (lf 882783596853854222) (lf 3506533) (lf 3506533)))) (node (node (node (lf 7158066364012550996100) (lf 116557158711326) (lf 891795194289324054) (lf 7158066364012550996100)) (node (lf 11215841098488869093392) (lf 1117005965339246620) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653084887) (lf 8855473078959908634670) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 1130485979371716622) (lf 7986798679) (lf 7986798679))) (node (node (lf 112159850864772) (lf 954862085975212084) (lf 90163711868960) (lf 112159850864772)) (node (lf 8338874188302428700867) (lf 1008905279020367902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 139653010940110) (lf 1144016568389681206) (lf 139653010940110) (lf 139653010940110)) (node (lf 3326223) (lf 15235072038) (lf 3326223) (lf 3326223))) (node (node (lf 963853893275631750) (lf 1026937272333533268) (lf 14899527718) (lf 963853893275631750)) (node (lf 121510062301387) (lf 1135030259721961502) (lf 121510062301387) (lf 121510062301387)) (node (lf 893027) (lf 8855464078357723643962) (lf 893027) (lf 893027)) (node (lf 3522875) (lf 999889286625263628) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 139646432690204) (lf 1351717) (lf 1351717)) (node (lf 123709085556937) (lf 1080980466318344236) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722499121) (lf 8486511196778003169364) (lf 62129722499121) (lf 62129722499121)) (node (lf 3482023) (lf 108861181181966) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1368199) (lf 3624239109) (lf 999906879482658838) (lf 1368199)) (node (lf 11363716797751741530148) (lf 15033171996) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1777753) (lf 8412553066105004310580) (lf 1777753) (lf 1777753)) (node (lf 16712130777) (lf 124809334915092) (lf 16712130777) (lf 16712130777))) (node (node (lf 2214731789) (lf 1144013270459334708) (lf 118753161838624) (lf 2214731789)) (node (lf 56630151028807) (lf 927843783054671902) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709958095056) (lf 1144031961552699446) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522845) (lf 16845930564) (lf 3522845) (lf 3522845))) (node (node (lf 14563877013) (lf 15301927012) (lf 120960238354488) (lf 14563877013)) (node (lf 8707854107422429315212) (lf 963865983540641836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958059) (lf 8855401037858544992332) (lf 1958059) (lf 1958059)) (node (lf 3457359) (lf 999913475881435148) (lf 3457359) (lf 3457359))) (node (node (lf 88859811120685952419553286) (lf 927837185984806940) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5839151171) (lf 1135033558256893996) (lf 5839151171) (lf 5839151171)) (node (lf 811059) (lf 136353804124246) (lf 811059) (lf 811059)) (node (lf 3391869) (lf 7674539170375017906196) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1646725) (lf 125353251864620) (lf 936833390257373210) (lf 1646725)) (node (lf 66524279136297) (lf 1135043453861691420) (lf 66524279136297) (lf 66524279136297)) (node (lf 136903762043081) (lf 116560312827956) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980549853) (lf 1022407285701640218) (lf 16980549853) (lf 16980549853))) (node (node (lf 5570224147) (lf 954865384510095418) (lf 14496235552) (lf 5570224147)) (node (lf 5436416069) (lf 1144026463994478622) (lf 5436416069) (lf 5436416069)) (node (lf 15369543845) (lf 1135043453861691446) (lf 15369543845) (lf 15369543845)) (node (lf 3440941) (lf 7674485122781442850828) (lf 3440941) (lf 3440941))) (node (node (lf 18143888236557) (lf 1026943869269082208) (lf 14899871824) (lf 18143888236557)) (node (lf 131405666967695) (lf 102258474139692) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389500973) (lf 9372026965513663807564) (lf 8389500973) (lf 8389500973)) (node (lf 3178841) (lf 7231799294908138962958) (lf 3178841) (lf 3178841))) (node (node (lf 3154485291) (lf 113254932594716) (lf 3154485291) (lf 3154485291)) (node (lf 12544308436063486509076) (lf 1144009971319881774) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1859763) (lf 131956697071716) (lf 1859763) (lf 1859763)) (node (lf 95666437472284) (lf 990882087907393556) (lf 95666437472284) (lf 95666437472284))))) (node (node (node (node (lf 1204357) (lf 131948911755269) (lf 693636809208578070) (lf 1204357)) (node (lf 11142328842871013457934) (lf 954875276826345500) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 9002984002601856041108) (lf 9371900848231422787630) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549813) (lf 9298240003512342544486) (lf 16980549813) (lf 16980549813))) (node (node (lf 13624369291) (lf 1008901980485435397) (lf 990899680496353306) (lf 13624369291)) (node (lf 16912957620) (lf 1008901980485435422) (lf 16912957620) (lf 16912957620)) (node (lf 123160135106764) (lf 8855464075059188760628) (lf 123160135106764) (lf 123160135106764)) (node (lf 3211529) (lf 811040) (lf 3211529) (lf 3211529))) (node (node (lf 954846693886673028) (lf 1117004866700378188) (lf 936839987327270950) (lf 954846693886673028)) (node (lf 927853687049044106) (lf 1117010363385823262) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175112393) (lf 8412679170193105797178) (lf 16175112393) (lf 16175112393)) (node (lf 3473719) (lf 84671790792716) (lf 3473719) (lf 3473719))) (node (node (lf 10625473221738958618640) (lf 102258473943068) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 62128917192777) (lf 1035940071326973996) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 117661971955796) (lf 16175194343) (lf 16175194343)) (node (lf 3424615) (lf 122055320403982) (lf 3424615) (lf 3424615)))) (node (node (node (lf 565253) (lf 1105950) (lf 122055857274902) (lf 565253)) (node (lf 1466419) (lf 1026937269984591900) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 918833285130797108) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130791) (lf 137998239006734) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370651179753903570950) (lf 12080701492) (lf 882796790993436704) (lf 81605370651179753903570950)) (node (lf 55531042054213) (lf 1144013269854748702) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 1144026463994478646) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293461) (lf 811056) (lf 3293461) (lf 3293461))) (node (node (lf 1677910037) (lf 1135023663256404052) (lf 120959432949808) (lf 1677910037)) (node (lf 121510062301381) (lf 1144039658134208542) (lf 121510062301381) (lf 121510062301381)) (node (lf 909355) (lf 9372026955618059157562) (lf 909355) (lf 909355)) (node (lf 3260741) (lf 91268860657676) (lf 3260741) (lf 3260741))) (node (node (lf 88253503491431971867082756) (lf 102258474057756) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 132506252353737) (lf 1008923970718318636) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510795824) (lf 9298185950421209350228) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3424627) (lf 118756785979406) (lf 3424627) (lf 3424627)))) (node (node (node (lf 335877) (lf 112159112134700) (lf 990906277297782806) (lf 335877)) (node (lf 12148170917) (lf 16643981340) (lf 12148170917) (lf 12148170917)) (node (lf 66526963769429) (lf 112162266251316) (lf 66526963769429) (lf 66526963769429)) (node (lf 1040507) (lf 16845537300) (lf 1040507) (lf 1040507))) (node (node (lf 5436088337) (lf 116557158711350) (lf 936856480001851424) (lf 5436088337)) (node (lf 127007486173379) (lf 1026922976333217822) (lf 127007486173379) (lf 127007486173379)) (node (lf 827491) (lf 16107044918) (lf 827491) (lf 827491)) (node (lf 3178785) (lf 16845946950) (lf 3178785) (lf 3178785))) (node (node (lf 32437673615379) (lf 16107217008) (lf 14496235576) (lf 32437673615379)) (node (lf 44535523106831) (lf 1144009971319816236) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056363) (lf 126457528238156) (lf 2056363) (lf 2056363)) (node (lf 3260753) (lf 14765096972) (lf 3260753) (lf 3260753))) (node (node (lf 1035923583015338118) (lf 1144009971319816220) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134467) (lf 6862999539014284247086) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 8855446079352376918102) (lf 2056437) (lf 2056437)) (node (lf 3506557) (lf 84672327663636) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1384601) (lf 138547391594540) (lf 10335027226) (lf 1384601)) (node (lf 11511308765289616048152) (lf 3624239134) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622493337) (lf 8855392017465150701620) (lf 123709622493337) (lf 123709622493337)) (node (lf 1720444884832141422) (lf 1022435873004388378) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14161191059) (lf 12483354682) (lf 747687701855387684) (lf 14161191059)) (node (lf 14027399367) (lf 1035941170838618142) (lf 14027399367) (lf 14027399367)) (node (lf 65427854647335) (lf 8265060181606887161914) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359023) (lf 666609714423037964) (lf 3359023) (lf 3359023))) (node (node (lf 1279039888305635340) (lf 1080989263820882020) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 131406606491791) (lf 442412) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175177933) (lf 8486457150283939741774) (lf 16175177933) (lf 16175177933)) (node (lf 3293529) (lf 82472901722126) (lf 3293529) (lf 3293529))) (node (node (lf 3959775243) (lf 123151745204252) (lf 3959775243) (lf 3959775243)) (node (lf 121510330785989) (lf 102266258800686) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389599349) (lf 131956831289446) (lf 8389599349) (lf 8389599349)) (node (lf 8925921308) (lf 120956211560468) (lf 8925921308) (lf 8925921308))))) (node (node (node (node (lf 1204359) (lf 139646903238684) (lf 7674539171474529533974) (lf 1204359)) (node (lf 11745452175) (lf 1080976068271767580) (lf 11745452175) (lf 11745452175)) (node (lf 48934106587207) (lf 126455514972206) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 1022401787203895308) (lf 2023543) (lf 2023543))) (node (node (lf 80999653353768227677749252) (lf 1116988374025961518) (lf 114359544709146) (lf 80999653353768227677749252)) (node (lf 17114292399) (lf 1135002771930857502) (lf 17114292399) (lf 17114292399)) (node (lf 1135030266232471756) (lf 9371981916323250487348) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3326217) (lf 124805575999524) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 13825531982) (lf 11140530214) (lf 1237015)) (node (lf 42336231399437) (lf 15301640222) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712081577) (lf 125356808634426) (lf 16712081577) (lf 16712081577)) (node (lf 3227961) (lf 882782497342226444) (lf 3227961) (lf 3227961))) (node (node (lf 2617548835) (lf 117653515780124) (lf 2617548835) (lf 2617548835)) (node (lf 123709085573325) (lf 954876376337989676) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718439) (lf 123159530176596) (lf 17114718439) (lf 17114718439)) (node (lf 3391851) (lf 7674593210272011567118) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1613957) (lf 125353251864606) (lf 90170020102166) (lf 1613957)) (node (lf 12550840499) (lf 1135023662652096540) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 1026919677798301748) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781975) (lf 16845488142) (lf 16577781975) (lf 16577781975))) (node (node (lf 927820697673220230) (lf 1026919677798285317) (lf 3758489632) (lf 927820697673220230)) (node (lf 125907840311491) (lf 116553870131230) (lf 125907840311491) (lf 125907840311491)) (node (lf 193520556703776) (lf 14227767350) (lf 193520556703776) (lf 193520556703776)) (node (lf 3277079) (lf 124807857881144) (lf 3277079) (lf 3277079))) (node (node (lf 2214797333) (lf 14362001413) (lf 120960238354480) (lf 2214797333)) (node (lf 130306155323533) (lf 1135043453861691422) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 8486430127586663841868) (lf 1958125) (lf 1958125)) (node (lf 3260743) (lf 122055186317324) (lf 3260743) (lf 3260743))) (node (node (lf 810740302977712260) (lf 117653515894812) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8855378520966094717072) (lf 15301640236) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974965) (lf 9371981933915436531796) (lf 974965) (lf 974965)) (node (lf 3375481) (lf 675621310113693716) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1106053) (lf 117656670355500) (lf 118757322850326) (lf 1106053)) (node (lf 1098977826827436180) (lf 1144037459110920220) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103972048137830297584074776) (lf 9298077846437966217268) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056379) (lf 137998775877654) (lf 2056379) (lf 2056379))) (node (node (lf 14026940557) (lf 125353251864630) (lf 936857579513495584) (lf 14026940557)) (node (lf 8486430125394151096454) (lf 1144016568389681182) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892579) (lf 1026943867054456886) (lf 1892579) (lf 1892579)) (node (lf 3326241) (lf 15235481688) (lf 3326241) (lf 3326241))) (node (node (lf 10404224882845061103626) (lf 16912523388) (lf 990906280384790596) (lf 10404224882845061103626)) (node (lf 12322920480632667160590) (lf 927840484519739436) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194661) (lf 139651667968076) (lf 7584194661) (lf 7584194661)) (node (lf 3424597) (lf 666610812324053006) (lf 3424597) (lf 3424597))) (node (node (lf 3825541159) (lf 954862082686615580) (lf 3825541159) (lf 3825541159)) (node (lf 48933972369477) (lf 8412526041208705155118) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056439) (lf 9298194958719975735382) (lf 2056439) (lf 2056439)) (node (lf 3408255) (lf 882786895388737556) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1138699) (lf 810743599364210734) (lf 999889287564787738) (lf 1138699)) (node (lf 1414197357163397146) (lf 116553870049310) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 136904298930329) (lf 117659824472116) (lf 136904298930329) (lf 136904298930329)) (node (lf 1720444884832141422) (lf 10335576090) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12013756563) (lf 1080966174076698682) (lf 91270471270436) (lf 12013756563)) (node (lf 14564270277) (lf 1144027563506122782) (lf 14564270277) (lf 14564270277)) (node (lf 16040911047) (lf 113262180548666) (lf 16040911047) (lf 16040911047)) (node (lf 3211569) (lf 990873291277369356) (lf 3211569) (lf 3211569))) (node (node (lf 18144022454287) (lf 1144039658738401380) (lf 18144022454287) (lf 18144022454287)) (node (lf 8781650092566125297806) (lf 954865381221548076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135039063399366860) (lf 123159127523406) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3440993) (lf 7231817309306648477710) (lf 3440993) (lf 3440993))) (node (node (lf 12550758563) (lf 136347495350300) (lf 12550758563) (lf 12550758563)) (node (lf 134705007239381) (lf 7600977388355065577518) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389566565) (lf 138554572243056) (lf 8389566565) (lf 8389566565)) (node (lf 116557158711324) (lf 9932570644) (lf 116557158711324) (lf 116557158711324)))))))
set_option maxRecDepth 524288 in
private def p29805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18b4952889b0b2646c2952c62d0b1646c632a91fb0bfe159c32a91b0a15717fc81dc5670ccb19543324983853623a432a88df114a220c42888e10ace17fc2c981b50c5247ec95148e9802e01ac02f812d002a01a405e806d0032074401e88a1119a25f4474884310f6260c0da81cb20763e6c0c090aaa547135c3c384e8a5431c34378c7af0de14a7e23a8412a53b00e401f83b106a14a6e0b88e6a8ccf1954333518783e6461a94ccfe702e23c9a94bcfe7252b3c9c0b89076a527166c1d485bca49319948f1d1e324914a463a5835a8e9f1ebc3a7528f83e608ec946c27b251746cc3925289807600f412f5287849217ca942c65903e609ea941c7e724254a06127878d8f1a1ebc386527f839643fa93ec78b0f8a1bba93dc4fb24be09ea939c54f0b7946ae37e872a9d2b46ac2e94e7d89421342736d27300b91e5e3cb87c50e99397e3d7878c9cb718a42c584848eb311d420b47558b1613e234cc7bd0d32017236fc75903321cc436f439b87361d5402e4e3d8bfe159c26b825f035e13a43328e338f161f143e94e2f9cb638f4719843f02fa38ba72dc18102fe396c21f8e7c9c6f3a547368e37087e060c72f476f8ede1ae63e486b8a4f311fc03e47b58fa21ed42e952778332498693086bc8ee31dc4358c7cb0d6149d624d8ee4a4e7496c34b52718db60672937c2b723b949b60728124a4d708441195269829a04b28e9c1970d43474c3505267877201f238ac7c50e29499630387b78f8a1edc2e947098fa21c22931c6d70d4f1f2435352618f7a1b6a92fd24b0e55108e31784230ed613e292dc7cb0d41175e2eb85df0ca6152c92d85bca4bb1a843e586baa4b73b9426384991dca131c2338ee50cba3ba425483a1093549664a7894b00f925c63ad83ea92df25bc4b8807ca4af492c3865255a31a1c4a230c4610d37017434d87748eab1d5434c497f873a1dce3b987558f7a1d5220dc97d12fe01f20b3c0dd00f905960b3802302c9104e20985db083512fe0c884bea4a719643c152438c66490a8f2c65b23c91da63e28768a4a31e143a8524f8e661cba926c71724971ebc3cc51e98cb247a2924c7db0e4a19e632b86790b9609ea923d1a10f991df63e8877c8e971f343ee874aa3d713648f552458bfe159c3315243824209a2920c2d109f148fe0478162a33f15c404e919ea47b027415c832aa4770e841be5239861a0d1a361c7c90d8548de36e92358d36017238fc7bd0e3d48ce0f585288e471de4391522588c64892376c5030a4d1a4e34986eca46316742de47a18f4214f2917c5990d0948b604e8f58a45718f4342522985a245a263cc60118f11a2e34587cea44f0b041a35219a4321da2912c3d1088d19f632b867ca447164433e47838c5a19ea348c6910f05476602e91d904ed488607c8132a43f16148d7521d8c2a1052393c451084912162b787268903120403c848488970f4c1ea802e888b112c2f18444a437164c8d752198f8a1f8290bc315062600ba331c6570cc6485627e92138cae18a42c58678a423137c2d082db0c7e1412336c6010cd91e76349879d0a79483e335920d8a7a1f343ee879ca4170c44187802ea41300ac0b15207a3de1f82902c4e109c600ba901c62b0ced48063ea87478f5e1d1a8ffc565071247f6185809d065147ee34987db0cf147e62ff8664a3ef16cc3e787d10f5147d68be87a68def15948f685b30dee1f743d351f38b0a19da8f8c57b0ab51c9e33487cd0df31a4c3ed86768d1f08a42db44fda3c61f6a1acc4d90e4e1cac345868f0df21e543d0821909fa0d6429e46fb8df647be3e28796a3db07bc11482148f3f1e7c29e51eb85a213f23b5c7990f5e1daa8f4c23d04f5479e0f9917e8cef195c33b51e5891e185433951e38fba1f3237ec7af0df9478637e87af0fc5477e0e885a303a5477613a91db80ba4766390869b8f4a1a6a8ebc2a505bd475635891d38f961b628e8c0cf032d473e07b80f50be5473601d860f0c2204728e5c5e50be2110a8dfc429085e17ca86fc50305f646fa86ad0d505d60ba486b50d5a1be0bbc86a51c986e20aac16e51c785ea0bdc1a351c58b42470e186855aa37f013c8df51c181e604528dfc1d3005a0b8221cc43d087217ca8dec05105f601f28ddc4df0cba18ec2f951b985120582054c03901511b863e586e0a36f079c02781a103a546d61d7807c85070a0c0c586d38e4e1f4436951b38d2646c63e6866a830f02cc0c3468d836a1a328d7c6570c5a19fa8d6d1ad0cd61f3434987250f6609ec29c85d2a35b14bc29985d304f646ae3db87c50e51465632b919523311a3615c8605013a135c275878b0d1a46a63778745231214ec19551a780e2120a8d2c7490a7a1a443d151a3813a3d3a8d0c7dd0e4946568c786788783465425c43bb877601d41e0519f870e0c2c194519d870e12fa8c4c5712311461626b86070ad646128cdc6bd0f7a1aaa8ccc65702aa465e0f8827ea32b45f43bd519389ba0b0427851918c0615bc332518b8cae05548c586930f9a199c2df85c50cf609f48c7c7df231b1f44393518b8cae1c943ed827d0b9619ea8c4c09d041d461e11d827aa30b06d427547538d4e1f243a951838cf214f43ef879f8fa21e7a8c0c5f70ada19928bfc23d050145f63ee87daa2f71a443f25179813a05da8bbc2ab05c9148e18582d106b51486290807b0a45) (ReplayFast.packedGroup 6 0x1c1411a5241888a110c1ec812ca3db183429251b98572139a8d6c4550c8d465e0f98280a30f060487a517f8c6a38f62d286849c6f07bc3d0437b8a9a0dea717c2a505c11f763cf87948fa305148ee47cb88a6191a3e4c60725450d662ca83588f8b195471e42838cb20a0a3e1c65523591ef602592b48847136421147bb9c5e38da242c65509091bde11486f68f7318bc92045238b1a148a3a8c32f0ea119fe26c867e8f67178c95347af8cb2461a3d6c04524d91d5626c87548f4b19648cb47a38b1247b23c1c6570f051e4e04491b884ff196413f44e789ae139a084c033021113e626c84f8837300d40dc41bb806a06ea0dbc035036d0aee01b82ba814700c4051409f8062027a050c0310141029601880a4824f01140934125808a0492094c0450251048e0228122821b00cc08640b5808602d205bc043016d073602381cc821f00cc08741cf808e073a085c03302151e2632c917e85ab012416a42d380920b4a33dc6570cf513ee26c84fa8ebb1f443ae47858fa21e2234ec7dd0d391d963ee87928eaf1f743b246d18fba1b42009c7a500251cde3d287368dd31e9437446a58f4a1a92381c7a50e051ab63d286ac8e7f1e943ab473d8f4a1cfa373c7bd0dcd1af63de86bc8d671ef435947338f7a1cf238cc7330e311c4639987108deb1ccc37a46cf8e661b3a3b6c7850ed91d8e3c287628e931e143a446d58f0a1b52366c7850d991e863d787a08f171ebc3d647798f8a1f0a385c7c50e151d7e3e2875e8e731f143c547318e621ce23a0c7310e811c163bc87048dd71de437546e38ef21b8a39ac7cb0e691b163e586c48dcb1f2437245d38f76174a34fc7b90ba51a763d985d28a7b1e8c29e405d8d3e017234bc69d00b91a5634b805c8d0f1a5402e40138d0e004a344c68900251cbe3978733257f1f9c33b52238cae488a13dc65904f509f632c827c8503196414046698caa19a28c0c655230113a626b84e889d7135c275468d8ae21a32941c051250549fe025927ea4d3013493452bd8c224a227cac3a11f2921c62bb8870a53b15dc94e45d78cb6175a917c65d245d48ae32e922aa3bf013c8ef51d780a2475a910c04d24414aee2c89202a39301448e450df83d2437a8e0c03b23814ae604480a883a3013c0e841d3809e074a0ebc04f03ad0b8602882e085cb014417242df80a20b7a16ec05105b90b8e02882e2a2ef01448bb46858cba1a120eac04f03a9070601e81c0815b00e405641ad89c606b2157c4e1055d046e01d811a822f00ec08b411580760452061c04b0185141626f8504825f01340974133809a04ca098c04d0261030602580c0817b012c05e40bf809602fa055c039015502be01c80ae823300ec08c412d809a04b208ec03b023906fe01e81be838b00f40e241c3807a070a162c03f05890b0e01f82c2859300fc16442c7807e0b1a165c03f0595464632a919089e3137427846738cb619ca945c04b251549e632a9278a56f0a6c0b252b5817a0244959c0930ab54ac684290bd02fe3e82820c12103964102957c2e109c20ab42f94f059e0a3efc0b89012a55b17cc081928ea5570f5c1ec802ea51f154c2a88099240945ee0158023062d1d461b084c3077919fe2c584fa86bb195c2c8835d0cfe45ec3a8528b81ba0d8c93f528385560b7a93fc093017d47862c980b3235e478410c527b8ad606d410552798cae381a90ac30b070e0d728fdc60f08f6194a6efc6290c56377a8fcd08d02de3d0284bcfff02da4252839c639088e176c329506d8c72183c23386529863164c2c58c30a0770f4420b47598c1e1d6281ac47d24f13c560b681731e29400e0a686529f2b166c186837e9f1f11c42224f79a1623f9412690d09e973de477581711ebd396e7c7902d030641b247ec2b911f9260e839903503063e524bec01d003e058a47ed003212e05c47a548718b360e842de47998b360eb42de47258e4a142c14c829d12be14543cc887111f6237c4ba897d03e247a4461c72f0e664a0a438c56f10e207c446191e911b9230e2ff889b8caa4a2a438c299053a195447e8e5b120d1e6628a887110de21ec2ff87988fb71f743ed91ae8f33485428a903b10dd1c964af85151136230c3089289046e142c32a87cf0ade260c0f8827b0e4a1cac3ee87af0f9a1e648fd91f9113147ee8fd88df12ea46ce26c91b2a3f719548fc51b38b1e18c495549838ade195447d888711a223f426b85ff0396163c31884fb23661e4a3e7c87110a2211c42984d90b1e18c40e581f324f51df63be87ce9187257c44d86550a2a47ec285898310fe230445488c309ae07cc11e927f04f5260e4af889b23f6142c32a85151306226447d8975230e4a3626c927f839618c42c7872b0f5e1e6427d498392be226c8fd89830ade08e4301865524fe221c0f8928ca4ff257c44d91fb130600642b7860300be01b40e88655251e06d4285803d24fe23f24c1c89b13054aae0e584faa553164c924c65524914a7e01d803f253d1a4e3498724a3f7226c8fd49838c06195428a884710a6260c43752a78bb610ac32952a58fba1f6c90951fb914a195428a860311a2237c4418983a30e159c945489b9136184411f928891d31bec10a466b8caa1c4439987d90cd5226e285851513061454285829b11d2195444d8899118221bc8c891b18b2618b48fd87cc91371454285829b11d2)) (q (ReplayFast.packedGroup 6 0x50a62b985268703186c278437b86f60e02a13c4b722e55096294942380ee1222a10c0710911507e19e83c4a83b037c1e1541b86620f12a0cc123001e0732a0bc2fb05c5505629f854d0699504e03d80730785504620093cd022e122c30891cea3ef15848fb433186620cfc2ad440383c600d4022813b24690fce1f984030be5503e925869ea81b13b4162540b89de0b1aa04c0ff0be5501e072810aa80b079c0e8540389de14aaa00c41d09054ffe073817102154ff604480aa8d53496c35453fb8802045a363c0ed02ba049435e86c6a7f3021c06d80be8cf345f48d08678a7ef1e8439587e30cf14fd633b93f3a31e09ea8fbd1f70cc94efe90b93bea7e3060409c93dd01da1aac35e8124a7df48d402e86bf0e82049c00882d2a7db18742258416a7d73a543d753e98d3a1efa9f3c23d0f854f9671984e6a7c7172c13d53e181da048a9efc0cb019243029eec085016d4f6e06b80cd1f154f660198037006a3faa0e7c1dd039d4aae9558446a653180c9944e2f85ea38ba9ebc7790fc14f560cf81b6a7a707cc0c386d304fd4f46316938aa3c3072c8f053cf8ade19a29e6c14f02394f2e27e8668a79302740bd53c789fa199a9e2c451020e4f0e1e483eaa7831ac435d53bf8b42156a9dec0db015d062e148818b1bfd4eee2c98676a773041c1284c81948e366c0838c80a76f17dc333536d87924db29dac60125e54ece319812108494ec635286b4a75f0ab41ed53ad820e0fb29d5c6210cf54ea608083db004e058a9d3c56d0cd14e9607c812ea74708e413353a183de085a9cfcd05070e33e29cec1af056213c29cdc62127154e6630e85f2a72f1e0c66b5395860e14aa9c9c1b50c0e13a29c8c6230f6d4e3e2998280a71b10e41be428b851617ca9b3c1cb24851f6e90b855a8317335c591818b14aa0a6c700862d26ce4e146f2848d1ab215b43ed8dfd0bee4e2e332938989fa19ea3edc18b1646295466b829b1c024e146f293670caa11d483687db1b994e160c890f4a6cf18b46d286010cf61f7c34593668ebb1d743ef537d88d64dda9bdc30d266b168499a536b810e00ba0c5c18b1bfd4d4631b850483174dec0c5927926a2130466b8b231c023734316812126fa37f42fb867b0fc21f7c3b4868b0cca15b46ac848d1b4a0f249b5537d94aa1f6e9c28c8b0472180c9c4937d07923694246860f1ab2194c2b6863726ea37dc3e6858b0fb54df6316937ca7131f4c3f093750a5a46ba9c3c58b26be1f848d75385a70237dc2c591af0fc61f7c925918d2366308414c8d23270708f49a34c2f8b2630ba9c0c63726d14dfe9b091aea6f7062c9a884c119ae12847008dff1b0a4dc43ef868b26f54df69af87b71bee135c2848deea6f74dec2b68d59091a4dcc6d2537ba6ea322c9bb8dfd26f317dc33253778c724da29bac6030cc94dce3008666a6e316448d7418ba6a2128c2528cd7164637346c281210536062a9b7c63526d1062e691823d164629540aa827d0e5a1b540c580b3053a30829b6c12126d7114c2125353847a4d4a9b4c6110ca5109e09082d1084d4d469a88b22a6c7052c09653519bfe4d4466b8e010f061f7c3459362a6cf19949b2c56f17854d8e52a918b26ba348c1478c8aa6c3481c8d9524d8c62072c8d9924d04c94d7e26c86310f6d4c1e03793069c6f165471b43418682156a9aec6030ccd4d6e0f891e8842f02cc2ca8216a6b31a743e65351a6a22c8a91bd237032d4d5e11e9242a6ab01ec03b848aa42b02cc2ca92148edb1db4212472787921c9a9a9c23918a14d4666b8de51bfe29540c8865505360a746918c2102aa479c39686d5030e06146c28121094e37329a7c23d04f94d360a68130a6970f4420a534980e20f129a3c15504f9417614481649f6b41740c08fb4a68b1ac434a534380e2122a9a0c57b058d4cfe2d4855aa67b08fc2f9533b8d16199299cc09101854cde04580a882ef1b340bb533585b60de2999c2a905854cc631d859f0d09486690c8424a65f1a2c8be86650a5a19da996c4fd0cc94cae0d281bea653041c1f686650ec61f5a993c2a505b94c96332924704f94c8e0aa92ce8edb1db42e952e789224b9a990c59f0c7614140f4852aa63f0f44208531d83c24bd298dc1a9263307a40e853178352074298ac60125a91cc615d873100b94c4e2bc86130ce54c463b287bea61f1de4323530d8cca1d9e3458766a60f18e4237807b00f201d430783d1237a0c04983530b811e02f2984c60b060e194a983c417089203c409653058d161f02907c30b241d4c0e920930180560b7a97fc48f08294bf60da87c8a5f7023c06152f989ba0b0420b92f7a39e045297ac6970e0a08ca8dcc56923714bce2b78664a5e3077c33f52ef824e4bb635c8686a3db18e403b847123da194a975c48d05820f4423186190821489e1cf830d0af6123491352e98af6489a973c57d0ce54b9604780bea5c70e7c1868378a5c3169c96fc6350d094b762d3922aa2f306448bc52db89ce0f9c96cc7630f1d4b5e24b8672a5ab15b43324523870e148a967c1f3259d4b4e2bc91e4a5a3114c8b952cf8cca491c13f52cd81ba0302965c5a524554b262be84930ce54b1e21684889fdb115c08381b51fd94b162d284a50d09483e32a81f3241d4b0e854817d20c54b060598fb8a56b0b7c015812ca54f03e409652a38bf6115c323526d8d2e) (ReplayFast.packedGroup 6 0x76c9ea47b98b1a1ee29efc0cd27bd4f6e06c93daa5e318a4978467f8c5219fa3d6c1370f591d563148754a3cf19648f34fa180863e827d7c2f51f5d531617f94c4a64f0bd499345d78a86175a8ebc2f523ad1cbe39791e8aadf18eca4e555584865552996d32d235d116e0a1845aaadb493c3ec8666aad718d491755698a5a14cc9fa445d867a16f222cc3070915016e22c805b08b94fbe06f80ae881f0c0c24343fb87f6103c2f94127809210849f7800500061afc0935567808a04f434c5565891a12baab1c0dd06da4b92ab0c5a906f91d4e3a98398aabf153c2ac8382aabb0934087555b81be0cf49fe5321a6421482aacc7030db9025604b80950ab5555e27f836705bd5556120802eaaa700b40e0540583425012aa8c36d01ba0ef2aa7c59b061a55362bb855aaa97534c1285255847a09a492a827aa67b197c99e55498482090c90b432586160c92aa3c5c907cd551630592e6a6b34dd411c9358a8cf176ca3347b3888a18e43d98442aa870bdc16f552f8aea4792a80d50101da54baa10c075284155063019492a6834d041a6434986920d342bd8faeaa7f138426e82c6aa7b17dca495407826e501a3bad2350eea117a153c2c32a420a9c1bc46b7849a1adc086540982025022050c081014154ee29091938af6464a050c0c7014154e601b82ef246954de17c807caa070214a81551182725442a9ad2350dba0662a99c1710106034c736951caa63093413b46b78d6e1c8c13b53ed8046007c00b802927d954be8cd8122aa5b008c054552ba4c2066aa94c1712a35549e18082c6aa4b0bec1705523860e121aa6ad4d5032d548615282f50585547e17f8482aa3b034c19080a0aa37020c0505277827205f493b8124aa33030414e84b08d831c8c36055178102031c05b484585f20b72421c845108601f2a8ac015003a01f28e6d1cd022d544e8e78116a86b50d40875511808a05f491b550f854e0b12a86c0090141542e08a91cda39a473a398c04905461cc2a15c13f28555426045808d0ab5541e181814d0862120aa4fc4ef0589502e180940a83cf079ca4f55058db6065aa81c357016d54060c193dca9d300cca7453a58066050c17994e88e7705349d2436f87a211321b1c36306de156a39ac2bb0e6a1cea965c4a7259553fe15482c8a9fb039c12681088147081c05154fb80ee01e42818528a8070c04a0154f9829a10c409747718d2e1c8c139445b82161dc422d54f7887603f409753fb829e4fea8d3c075234d53d60ed819f037553ce1e884670c1e105a002c73d246a001416954f18332475408554ef810a02d2a76c7850f294fc606493f0814b0c8406980a4a9d704dc0728122a9d348d435a810a810f036c04380bca9cf053c200848aa9cb052c0788116a9c71a54358810ea9c3007403080aaa9870be4a6154df9d1a05b473954dd8e8e0ca213ec27d29b705d4a6cc6cd0e59535e092876f08b552960a594a4a9ab1b5c35c8122a9a7468438354d1804602aaa67c1390249533606a926ca997008c08a54c98bc217b426f84e10892111c1b282dea98f137427181c2a5b715a415c92da9dbf3b341f28edea98b137427083fd058d530e26f84e1085a0b82a60d25b013d1fd63f987f500f91fc63f787f100f952fe19b94bd85fa0b12a5dc2631cb90ce617e80df06720f12a5cc7df231a09f2a5bce2702e6393aa0fc0df283d52d67458e85049a391aa59c4dd09be52c603c80770a4952be20093cca95b1614a55c6210ced1bb617d86ec9f4301147d08f768d371a6c22d54a983520922a52c0f102291bb60f486ec9f5f0a941634fa180923ebca5280491f5e011c86f8fa0a94f50fc09654a5887e3eeaa51d43f02655286078814b025d527e0d081bea59318549644bdf8c0617fc5ef549da6321412a4dc1eb09e15266a428664a92f147c03e5335861a0e8499a539989be18fc9cc5495882e0d0c20a539987a24e62a49d32d0ced1ee626c87b8a923189422a948f8cca52369828646a9170b6ca3f844d0a0a49a40f4948980520742a43c121206d52163b287cca9071f54a40c78b0b6151fe16d863f088549c634c9270a38b137c8e2547d8c1e4b22a3dd30f0fc1464e30c9192845f0344117809f24b61bfaa29d4530c8d1c2638487c0a8f319dc29b827a87c31c2c3bc87b704a20f8432547ab8c921de43d554778b3248aaa3ac4a5266151ce252917ea8e3139c192946f8e921e3aa36c1eb038951ae18082caa8d31044a33c5e30ca551961e9946386020b12a30c5bf0b8617d43b4842528bf113c329545d85a2108aa2dc5850ac60e4c2d8545983e209ea4d8c1f11361515e2b08668a8ab0b042bd84f104ba1062a29c7850f8151463c585b2a89f158433251f5a3ea19daa26c56126e91e6e16084188e3346cc0e5879b0e3209a2a25c513262e1412a24d44524d1511e1dd83c501ba0e0aa22c0fb01fa4aae328864f0be504ae014802302564aaaa21c24d036d5106097943f81fa03ec2f946af810e036c0544011802200241ab80b705a61d04357543d8a7e15341a553518a4a4d44295435186a215141a4543b868a0cd42ad46df81ae1b7c1cc5439821250de13994358e461ada8e1c2c7058615ec8e1542d819e00c402280e50d2a1ac4a165433805200940b45431860a0f14a17c5bb0b72156aa16c173021550ae073816d0215503618085772819))) (q (q (ReplayFast.packedGroup 6 0x103e266840f099d302e2c88c0aacff597c4e0567d8762133ab3ac7df231a4d6c5e355999626566455653a184524e82ad3c1ef0452569a668ca9719a14e8e13693a2ab3b15cc30d959cab1b07cc04e822904f61a4cac6554baad2524a5cac7cd0a6e46848f44a97972a2a5c14d8dea8def072c37b4a97972a37ac14e8a970bf62e546f5829d149e347458e8c1b1bd20554967856f17792a5e52782951a3a08f42fd8a97190a09b4083954b0f5d59ce2fd967097bb07cc44d4a978bf62fe454b8bdd047a09b4083954b268d59860f98d7f8ace226a5cacb95052235faaccc26d2b3135fe3c18b95052a17ec3f087df0ef24634ab98c4d26b62d9a5cacb951bd217ecb3a4b95acc20a646bf85fb2ce62e546f456738c4e1f348be93bb18352e5696a92f3172959866f486270bf6199c3e6917d23423474b3094789aff37a46bf82990c4e17ec60d93bb2ce61f7a6bfc8710c4e3474b308b1d149e592c6bf567b84da4ee2b3cd1b329da5962b3bc0fb0265226e44d827aaceb598c6f2562ba6da1da4b15424f8e16093a16cc2d90a0956c62fd95b0a82b14fca0a834f05fa0f0ab39c68b25e62ef2b38c26d04724ee2988c26d262159be0f8957084cb072c394871504c9371e1e48dc6acdb1f8433b566ba5aa13f495d5669a51a479ab33d33b0f8147860f791e0accb0c141de56638b0a4cb2b1dc1f32c75598668e823d19a1597e0f893b52cbb491c13d565b8cb207c4ad2c30b2b4959662fd91b88df71bec10c565783d20752b2ac1cb09f5594e2c29202a7d317ec1e493e8aca3137c290527d8abe08a49c9927ba4fa49eab27c23b04a55936083823b0f1b06d49c9878d04a5592e2c894b8a9a708ec0f881b50502534c12956499cbe46e2b23c15523325916a6c817892e318944b8564382da402a9fac59303e64fd2a5cc155297219da4b8c5fb0792114c34e8970ac8308a42d9563f850258f68d08786ac771654185879cac4358849da470f8e1e0942b1cc56f2c6f164ca9e56358ade54f2b19c7d30ebe0faab18c5910ced570626c95c0a55307c42b792a8ac5f15bc9c5562d8ef21f2ab15c7e10f0558a69f785bcac4f18f42f956258aea19cab11c1f12afd588692387a4ab3b56b4ace561f84ae17cab0ec5d104f5586e2c99492ac331a346f15617a01e45c41f291628a7319648c68538ac2b1f34b09d17d29595846877905f02fa428ab07c7290fc251e2b06c107201d582e2c2953caadb55b43d75609a78e19dab03c2ff09150f5e223844507ae0b7ab02c61309e1580e879900f02e63d5ab00d4d3268d57fe0aa93d28a7314e43da55fd865e156aad5c577074256aaafdc0bd06f957e61d095f7861a0d2a976d2ed0249502604a9408abeb0b64a4e55b988b20c1cadc53e98c4a4fa43e552d9a5b20faaaf9c2ff059557c68d283248f031e2c3c055ef8c2657b62bc84f0abd746fc24055ad807e00f4278559dab3a56b2af4c63d088556c61e495b0a72313649c855e78e221f62af2d5090159576611e86012bb1578e3008655079256ca29cc5390b9e09eaaecc3c92bb157860aa8a5aabbf15ec1a555dd8c1a562a3bac2f10ee9576e38186bea41f15b42ca920eabb318cc3e155d7809e014428255d5839a1ba435f55d38b0616ca9f3c62727cd0f86313823907c11e8e0e587a289f7160c31184faaba300cc01b83ec8c93188c32455cf8b0e16caad9c4d92b65534603894d0ab9b473c08d5287805600b4943470f8ec61c3aae5c389064957262b584e6ab8f1d8c2e955c5862e156aae1c4d90b1a1e82ae0c58d0f390afe01682bf2b151f2e2fd87caab3317ecacc55bf8b0e56daadec7490e1d1f2e31287caab7701e4adcc0770a5556de1c485b0ab6b0ac41f655b38c5e1eda344c6e30d1156c622983ea87c317ec1f055af82aa2962ad6d5ad070156a601395a8ab5b0c0416155ab861a0d32ad4c02b02d55026a04816aab4f02742b8820cab4b15c43d0531183964c42847d08f1e8605bc86655a3aa1202aaad0c69d0f0d567e29f854d068d56760de802eab1f562cac782c2a413009c904559b8056046aaccc62508a6192a862d0c51fee05b48444119829e046216cc05105b200baacbc0df25715656a048162ab27079c27851cba39649a42265591a93614a2ac7c3012b154c46311858309f64c44324558d8aca0832ac5c4f1293606faac4c0890159561e0e58265042a561637e8716a5bb128c96e44e98ace17fc2745583805e0144ab75581805a0ab4ab751b5876646d2abfc665248e47a2474c1cb11d246caabec2fb05b955ee27e8782aaf3009401481628f571eac2d9557783de08a48c8927b0dea1f62933c3b724cd55d69ba92470f5d4d1e11d9346a8b308eca2c557384da189c324541b81be506a9dfc4df277d4be630c92f8a65b1584996412785da049aa78c13f29e11cc61748730800b01240025439828250e2a25c5e528954e1e32b9386a55f014495751b18cae46c2ab8c62d0e5d54060c19500a4ef03b493b553d8c4254f2008c0cd002104ae035812aa85b04e4a16536381e24d8aa2ac61b28a9509618394248e3318c438c536d8c664db28f6c07923d91bde2c486f6aadf167cab7555d82825572a7ec14129f9540e066950281470344051544383c6510aaabc36d2599541e17d9556a7db04449f6549f898a541aa01c1eb28054f56180949e83b7) (ReplayFast.packedGroup 6 0x5b763168cd8a403157c15c920126295b6e2c2867cad27184459296db0c22349414d9692adb75b6cb498611053a308ab6dc6112da6186c2b385f52646295ab69c6110c2e380a3b6c659047a0484319876c850704841415201a402572ab49c6111c09186e30d96930c2237c25cac62d17295a4e30e861b2d263682b64c1f305055a4eb49861b183a5b243e6917d2da65b6631093baad93186cb6493b5177d58aeb158cd6ad275a4cb6956d78ac219b2a45c5a12915478e2c981f323c64dcab6ac033006e0fbab69d6d30c3637d2b69c61b0536347cb68c26919a55b3e25e84b9028a035c3b85693ad92186c14c8d1f2d26334ab66c43109015b2e3118561291d52662b0949909f55b2630b861b1be52a2654f822915115b1e50496c584d227d2b61c4750c1e194ab60d17d0cf55a3e2d28378accf0de4b2ac2f905c1594623384aa82d7023c0b555f99f760604831477d871a158425c877d0cc956f68be91f28f6b08e430487b4ab331a2c334557387fa50f2ab7c3d108ce111aa0cc5fb0e9f1584b3387ca86bf1d3c1af46e78d7a1b9ca0c554b810202d2a91c131025a18e4a1f55218c1619ca1f2d1451ff20f9489c53e9a1ba43bc1f28fe6a68b050c0739344a7cf009c012958ea35302742b891a8a7270c341d08346a6b3008c99fc07102294a060fd91c4a4bf07ec99f522b89d238cc85551e7ab7a09428dcd1d5021d1bee2bb86fa87a7104c1e982c49dc30394a744edd89ba594215fc57b057d004617580108257018c0954ecb89425a3a763c5772bf13a5e30291b89cff15ac9c94e678c064d626e5c0730a5532062b59393036a4a02192c2b924620e14192946f237131fe3a79214952f15a4b0049b1ad62497cb2a4265847a0994b5847c7894648aa3bfc30307791cee2bb85990df51c4e0f989b08e230ec41a68351061e549a0c3c19102aa479c36981868df70ec42de464b87420de2137c56f2c4509a6137826907921bec2fd8a430cce1f348d093831625135603c877e87c30554851426f84de09a41e486fb148609a41e485cd0df6196463f826d2a960f8438887290f8e4e0cacc426f8df609a41e496c084d317ec9f386fb07ba190c9f48a970e764fa426c95730df63b841348dd108a63b742609331193a192c5334269a7d255cc77086fb07ba190c13484531dba130414e93312a4601dc0a681d51d8e399c1318eac84d34fa4ab98ee1092212d439d84d509b2135c32e86fb0bf60f74313823d04f2372430985791b96167c31d933128ea0a74ae684c302ca352cab78e531d2e3b6c29c8ec71cfe5484019871304de05b47658507190204fc1ca82ef04d249c239dd3e90df60f74321873b152f2a5c24084571db91cee9f484d92ae61bec77096c108a63b742609331052a299c59c8155024239fc39d8e66ad830a546e853e9847a19649f486fb1ba21bec32c823d0bf6189c3db82950d3a1c1c39496c12a9631fab60c9e128b226fab5fc61725cd5236a468666ad7b37d42838dfaad770f246e956b98af256b2b00c2b92c0153660aa938329b245e2b5bc693231159fe03883bca68701d49a155f1861657c2b00c38706494c463c595c48eff01c41df46fb8bf60f7413c95730df61664a3b8a9708ae0a7496581650efe192cb00931109322c9cad790a6a62309e40b28575052a2f6c5568c65016605542de92cd1f0d1dfe11e877f2cfe29623bfca271342274c0598575052a16f44f192cd04da3eb237dd5730bf60f7413c86fb26221dfc24c8165053a58045938155214d5ace92396b08eff1bec9888a9708ae192cab98627052a4b2c645877f18c94c4637d95730bf609e4251829d24564cc4965858102ca580498896b2ac03199c3e691a127065ac454a53118bf6189c32c82952d6e4c440aa90a7092258045ed8c8918ca315c0f991e70396158c1ac5311952a2c849888aacad6f322c5919601ac02552a37dca552ae61bec54b86272596289c3bfc38d0efd1bee251829d259648ac99889d3144e26842c086fb14a555ceb078a5b0bf655cc70386670f9a46849c18b288e130a54648464b8bf6189c136954b0e12192aae2c587071a16c2ab9d60f0bf6296c14a8c912a961c443e395728eff115c25c877f0ef24a8aab7c65d2ade14140168025034e5712982d30525455ad6855948523655ace6ff8b271bf2362461286fb816659540f981cb0df55ac611e9284a8ef128ca3b56af85ee0f5ab44c63f2d110a9615282c4ad5b166c1be56ab8b0a16c25cdc563173556962c895a4943b15b42b38a1cad53159c9c5532f8f824cbc3df47db8b361f6aa6bc13d29ad09a6023804504d15a9e2fb9662ad4b15341a7424f8bf208f413681b528b2093c39456a38bfa55ca911d17d24455a860aa8b22ad3f0a545b2569d8bf2191a344c15522f106e634481b8ad370ac420c569988c6132625084c8ad2f48c44e95675875248c2b07d6932c1e59d4929568187625a02b4ad1d7082d5a4e3139692a68b4d1408656938bee2e52b47c3d12d1d5a462ba9292ad1f118ca3f560f852a583c2fe968eac1f0a5411e86272c1e1de4ab9968f96ca5a369ad924f0fce494ab45c6b9299d5a2616d844cad0f1644634568383e25a0ab42d18d2cf74d6c4e0472f8b2607cc397554b8bf608f4b3d4c0b8b26302a5cac23d2ad219945ca954aad071614ab8417782ee1cb2b40c5772461)) (q (ReplayFast.packedGroup 6 0x3b821f6c3c907d95cde2c59492ae6b194cb98c54909ba150426f85bd0a414f962ff93e4ae5b4d8c22446a98d52027a9b5c04b26d555fe18194e68dd30cf424f4273829e0c0c24441b78a8206da0ddc13b04c65cc413a86e90e4106de2ec867281d7037c19e80ae81d3012cb96400f8106034404f40078db61c7c36c86e10d62050401981e3049a5574084827704e6001c00780eb01d2189c2fd8699036e06ec34e856b0f0e55fab99c0e7027e0422b98c1df04c6073272ec1e92e0538b672e817d02fe38b28eec39723b93a1e7438e8aae5f137427181c09cbb39740c18e34ae5b00ec27184e1011e03cc01755e1abc22ca2b95c1f1113552ee26f84e3297552fe36b8196a97707a40e94e87a9763a1a4c2c4dd09c252fa475c8eb130a072c4514bcb9a5a58f45e54d71996e35246b8826919f95ca674f87d0ac7b39fcb1e9458ae4f5454054487d90f621f4b5a529ba5363b7e0b9816f1c893a1676f8e549cd7388474482071d0939661098e869c63396471881811cd54a6e94d8e469c473acc75082071c453a7e0f181e51d3d5c961588416ae4717842ec8652ae43079406a8234a6a30c1c9a8571f9d463ae41038e28ae3b3a8c764824d1ca95c6e26e84df2e3301d40398524ae2f0bfca9f57158bc2137426f85d90a4207a43298e39860e1492172c4df09c20d4c05982d105ca38e2b88d3432e1f0c0c1e14db39b66379a93ec1ef24f95c0e1829248a5ff0f44231861525fd36ce6688db282cf0c0c0b356f7a1663c9c10390c8adc343cc8b884b722d95b7e01d8039007a3fc47988173216524ae668892a854f0c0415345238a461e5c3dc56cb8ada17dca4192d4ad6b1474a4b56458bee5b2aaf3d16f22d20d5c7dd523b8b360144025830d247552ae2c894aaa623484c98887e2ab0b167c31d95d6aa6f0be41818378a8f34d74af38252821b050413b871d0d621b84086800f0375472e2f291caa7e746cc690538f8842418a369c0512a6d05de04e81770f490866921958504310a0e11e8282830b1b4c0c24eab89c6075c75542158b1e0852987c1f1260b164c8f55289a71e4dd292ac23b020e591414047c38476180c44d46f782424952318c62f0ded099631882648b9f135c2b3920d215517363e686688a6317342e085c70b9e1f0a196d24f0fb219a213fc1f304fd0c9e1968531064d492626f84dd0a4d47ae92491eb0b8a4fca8f5c6770b7e4922675c62d28f114f626b8569061614f2155c505055655f210ad6b1039646ac10a41c183d6070237bc58d23d5187631494928c37182408382528c2315b49ba455fa51213a6308861d09d2114c31285f5261e5bdc2af44e98c22186c30e86f719a2157c33684e90c4e4c12274c4e92e0632a2274c5f50496184430e86f719a2157c30d96e10ace09e469a932309d1192e26b96de8c2f0c34325455f8c2218742af86172e1d1bdeb8896e10c3a157c308861728ee128c14d93312d6a33ac66d82691a421bdc5c456b58c3a1844b5a82690c365b842af829b0ace17d469a932313e95ad630d96e12e22157c251829b26623484b5a8ca8ae235c0c30e97110c215c4e7d6904d0302434ab88cd1504d2331ab87c29b1a4e09a466d4d3595a609a45614ceb99d609a469a56e18c3a157c308829d17d609a414d8bf6aaff0adc273461d8abe0a7430e8c0f2e06187468481f30c365b842b3861d0bea55fc65f57038536157a8d6c6252359157e30e855f2e0636aab86c5972939302e26b8c0aadd315a4b748e96ac771964b1d570b8346080ab84c15505014f962b393e521555c1e24c9174ae0b0a3c0b257038c22157c66e82692e030a3c694445d8a9e15dc22e56fbadf63a5ab6ac559068d5b3ea8480a899db33b41348d36a54709a466e464d84d232ca274c4570cda1f4c3af96d50fae1a443bc87d51cbe159c95184e709d219342e48627056e078c1f596cf000e50e2b7fccbb2c1e33fab7ec29918495bdeb7b861aadf738cc98a56f99a16583c66056ed8b360de2b71c1e309d15aa6b548d26ada702747ab56a9ac1e336ab49c45719a1302e2b58e368abf5aa4b7686171816349cb4982990abd302eb5496ed0c2e349c30896a90c42185c14c96e310e2302c33b8c252da61f8ab71c2992d52185c61296e30c36185c30896a91aba18842c986770fc65bce72f8e96ada75b8c30896d319a2492cb5486172de646cc6fc85970df55bceb5496f28abf5aa430b8c250fc65aa430d86170b261e2c6ff855f0b6608a45e356f78fa642aab7ad60f15855bb630886210c365bb4308960f2de7185c66d56f1ac1e2802b77d60f15915bb69c490aaadc75aa4b70c61d0c2e36a2b69c28f2da55aa630886210c3617d4b54569d8532274a9ebc621295a4f5cb4e56d38c221884b6987830fc21de495186112da61e0c3ef868b2c1e186c30b861d21563442b69c61b2d261f7c34590ab2da6187430b8cc2ada75a4c3f086110ef218849515693a7561846b69861b2d265b8430890ab0f9a45f49298cd8adc35b8414c96d32d26186c85587cd22fa1844b714a498c562922b75c4fd0cf919b62b3866cadd351bcb0053c388a24f0ab73c09d17895b963168ac6adc7336490d8c22a7c719f433d853727c557c615c95f0adc3184469256df857215a4b6f53f78cae164418593f6adbf0e1caf84e958cae08f474a91e8a64b0554a4985cb2649) (ReplayFast.packedGroup 6 0x220a3f8c7f111a9222e2fa86010bfe5d8c49647f18cc60a3c446888b0af61fc2446c88f00be15842c2885110b618b430094928fe3223c417806b00d201b40378893111a220c5ef887f0fe2226411c8107036a51e2449c88f00be224c9da87cd22fa486c452957711bd224e45795771259222e447882f1116223442d88af0c06224a445c05f105e01ac0348019007e01b40378601289e1f4c3e6870b22fa222c449888310fe1fc411c9673020e51e444f81b52bba2262449c05f0b0a08a48fb488b905e23cc42346638cc6017c449888b11a62394b0a93149117223c331888b2cc6017a449c88f0cc6222c02f8585265a235a445c5f70c0224d2331c88b051e224c48b8603111e017c2b0944f0cc6598c3e688e111ae45f428491f311be172415c93290fed224e447805f12162364469488b911e017c41788d51116223498a87cd22fa224a46ac88f00be235447788d911a1235602f856111a9245e447805f114a22bc46cc6012cc5224e90f8882911f236444987cd22fa017c44791f291b3224c3e6917d00be594c90d88d911261f348be805f007600fca7994ad11c924563ea866891bb16142b09480913b0e4c8b64893a8ae017a2e7c82f1125017e4ab889d0ada2374417805f122a173c28a975f126a2234310961a8b9f20bc44985cf10de42ac3e6917d11e7486c42845cf80be23742e7962323221f348be921b11bd173e0f78593113a195c035806900da01bc85585cf0faa397c479809d063e46143fa48f3a1561f348be921b0faa1bc444e81ef0ada083c0da88a480bf227418c882f00be0a3c95e889d0632017c147856d0b2623cc43788fb03de47aa479c89d0632017c14788f30bfe4aa485587cd22fa486c468405f80be005c00a801b2ebe567248ac5ff0c06588a447c82f007600fc310862b113e53cc447489d913a2192479c82f2eae5cac42388d583e64c1244ec8dd105e00f446a88f31266227448a919312ee17fc954828f11fd23ce48b975f105e0a3c47992bd9132221c44185ff172923ce2b7859303de47ac479491789d220bc446890b2ec624b42ff828f255223ba46ac56f105e23543168917113a231c2c99540922f1984392895b2eca46443e987792d45235695e88e32eca15bc41788d5122e58dc44548d5a3221f348be8039007e3b1c4ad94ab11a95d962b7882f10fe58dc4645623915e5d7c46052bd91c6198439248dd91ba20bc95e88931166486c3ef868b232221924bac50b12e94af630092bd2eca15bcb11862d0c0220bc147961b110d5d9643a960f2eaf0a3c42952bda57a08fc43286010ade588c4795071847241c2417c8dd2ede20bc30097570c5a5d944ab9767a3e613f4a275765aede5d9c28a972b105e180446e88652c465d92bbcc2b924b15ddeb3788a4aedf0a64bb788f2aeeb1e2cb55576faede2372b26c6050ad65932bb7d76f2eae5d9c432935b249e1f9cbba957b0e8225dc285921312e95dd6bb397750e4a261abbac2952c7a22ca8b0c39322c15dce43b874110dd5dbe43296832ead5d8e01e803f0af613c2bb0c5752a410f8e30486570c5a08e434e83e304a549668c88e33230948f62b8923c90670274798482f80d601a4036806f10662374417874124b14a7e247929eaaf725ec28a8986905f5d9c4199757105e25ec28a898710ee5a0cbb1482f90ca20cc2b7882f2af60cb49ad557baece5dbc28a9760905f20bc419957b2ee53b860228ee0aee75d5c2c2856f2ece00f4b379761232656642d8829911da22a41c992bd11f21794b615599ab321ea2abdd757128f180cb314833aaf620cc4939767253e123c855895e906720bc46e8833128d5dc60b7816d1e0520cebb3806b002e00fc01d94f3025e5d5c33a8807128212b441994878322521abb7c29911fd5dae2ff92d4905f5d5c46b87830fbe4634417885b2eae5dac8cc87feaaf72374abd9756aedb24b446f826911f53a563168e94aed70a644775769813a041c77f510b857206d4885576792b65d5c46e960f2ecb0a6447957638532240a915c1b524553ca60da826d1e515d8614c88faaebf00f401f86192eab15cc2785265aeaa0d3a838c4d724c93c8e7f18f2302e241c2baec183206d1a162608684aeb700ec01f97598baa178c20c5757853a259aa30c12128c13ce615c809d1e715d5618683c29ff705147fd575391f61d04481572b8ace15bc43754918bee5242b5cc8e7119609b44c554018ade5caa354c081018e1aa4aa552db8c0a4b6a93dd27b1cfd230e346887a8e83184cb5c47319186516202ec2a300ba1cc43a083dd28020b4a17ac2f50549532e0398077299602a2ba8ce3d26620b8aba7c0cd2a715d369e684e92a2553560be813929a949869308196ae970fd420385f2ae935bc4537574786ca550a9b5c03909c613849b554c98bc217b4a648448ae8b3b3474c57439c5203447668e88a9930bdca64554389be1384aa1573585460b4a15dc00d05755756aea81229d9b035475c49859d9a2614a628ee2833b03540ce53b1819e50ac9d8951a930b3b3477189850bc21764b9a527782de49da34ac69524b6546e0b7951aae8305b407394e8ae7f5c8c9244e4f9cf205b4727478d8c0e1e32a81c17f2a055cf602482ed24e13a9602480471d493b060a28ec0ae7703b4a6b42c986320b22a63c25d298d5ce614e84ae845f081c1174ee1826e)))) (q (q (q (ReplayFast.packedGroup 6 0xc7e0a783f52e99082e2c3878b2b6d04a60ef826304ea1b0409440bb8aca07bc114820a80db4684a2c406b82de05fc8e8401982de0062034c4012399017e09e8124807f07f405d8098807b0e4c1c48d0080770fbc2e183e8807305c4a7e40198062033ca88401580d2005411b855e802b01a400a80190bfe159c035805f105e00e401e803b120e221c46897570ff219943ea924b105646cc69087f111f20644b7b403b802a006418f85ff1afd0066035806909d220bc01c8019007a00fc036803b110e23ec1c097630ae6074446888ed10a623fc1148725120214243fc8d21013a072c799472580d620bc01d8887007e01a447d8853007a0e042b988ff0452162400a85cf8bee47da01dc72500d200f401f85cf0f4a0e0443788df2d621cac927878b0fb21f3c4bc803b0e8225da3e7d37900291e96392801500d213a43d2886f2ec6214442b87cf10ea5ac492391808f9f214411e806b002a195441785090f9d1e962e78725002a1e942c482292b3216ca3d2c0150e4a1e94196c32d2d611e9646f857311c51d062c496408e4b01a4417803d007e22641c0855d063e20bc441823d2cba19a400a45cf802a01a401e803f0aba0e04b9544578de22452149c5612ae9005600a895e80df51640da91a10f9101a6034806b85360a4a034c015052d00ee3928015852a005200dc17302da3c3200bc1f304290056149801b105e01a401d8039002e005400c806d0536115c30586350b9e02f40b0865303a20924035882710fe22ec3f688a880d701ac00b812d002a20bc03480bd0036198401d8039007a01bc415975311f2214c0c881b51e963c140c1906480df01b4417801903a2005403480bd00361d04035803b007201bc3d2889912de20fc3f6c19102aa3d2c834821320cd1e9611d8659089e0a4c32d882f09ae181cb1e87cf10a2208c26f9331237646fc1e3876d10bd173e149829b0e8220bc3f788110fe61fe43f6856b036a1f248d096b10fed115e00d874100d600f403785cf09161e944088819101a1ffc3f987ed08ae06d488847a5803601ac03785cf09160a4c14d8661007600f43d2975311f223bc48088a91fda214a3d2c5cf0f4a2324457826911491e9600d806b00de173c245895b003624ac01d8927020e115c80545cf91664b244038741129600e401e8865121e06d4419431f905e07cc0f888468527017c4b3401b80be006c4b34209839618c200dc209003615d4a90956b0b32130c2de401b84124a7c3a0805f00da01bc149801b12750a4e14982092a8a017c417831f1142246c4c4881f10f608a440d431f80da1d040378209003718d429292c5105e006400d806f0b3e1e92149c741129508263a0866100be01ac034806d00de0c7c20d89791022173c104952f28ee244c4968943090e114c149809d2ee50a4e3a0892d007600e477e810711820a4cbb645cf8e820c7c408882f1132017c036806b00d201bc20d803912ee173c489884b125a123cbad92c510de24841df8229013a0e2479d484b8e820c7c4bc83dd00be01b4035806900de1d0420d829b2ed9173e18f874112ee2044417889900764b2424896bf125a2304437810704523fda18fc5cf063e256a40dc039007e3ce218fc06d00de1d04295881b00be0824a97893b0ffe242c14d88ef10b607cc18f481b80be206c40f884b052a082446688c31235212e3a0887690370a543a0884b057221dc40d880690ef01b4037852a90971d04036806f0a560824487481baa5e249c035803b007e01bca3b88b3090e2504083845320011fc64178019003601bca3a859f0c761e9699884a305ba527218fc663052a0c7a331c1b52d6e516218fc09d007600e401f88af0c0a0ae4b248ef90e561e940b68f1e8413124494e4169847a563202fc05f0b9e164c0b482910cc505a62e78209111e0c7c3f8805f103607bc2b581b502d11fc6463822910950c7e02f888f063e0a443f888a8863f00ec01e831e90371d0401d803d12ee21bc4608229063f440c7fc824d2269017e02f831f007a440a02fc05f0412261c40d85ce863f017c10489870b9e0c7c40dc22910ed0c7e2e7859300be0c7c465828f11ce240c3d5c1f32ae10c7e02f88770f56017c10489870b9e164c32b8039007e07bc2b281b512f644e47a08eb70c1a206cbb187a912320c7c3cf47ab80be08244c385cf0b2600ec4c586211ff2223443b81ef1116232c2fe824d0f55222e44585ce911b017c10489870aca21da40dd5ad0aba16ca104c05f007600e4432889304122234465881b113e081c0da897b2ebe24dc0838f02913f082402f96df103508264498865007600e414a8209040e3c0c148889f049a3d1a44fc5cf0b265ddc454420990ca224c14a85cf03de00e401e8f31041205a4b6f87f282d30a443a085cf0b2605a440887f90cf21f220b4c291007200f4798803b1fe2005c00a817102d24202449c5cf10ca07bc2d5805f111e227c449957b12f6141c469898091ab08ec9fa48d380be262c31088cb0b26239cb5c82392b0d224e02f889f111e232c4498864913f173c447874100be0a4444f88c12ea608ec9fa86210c5225d44bc489f90ca223c4598893807a06d4881488f852a22362e7886503de222e2c9805f051e239cab889028fe3173c2c9867d0fbe46343d788b28cc7214c0f9957110a1017e44786631116017c41787f12cc6) (ReplayFast.packedGroup 6 0x6e241ec0c30182009403981d0904b00b401483da854b5514305846b0c720f4497f848f25a64c1c9b18411054a112240bce0905222f2a20fc62523de1de49c884f9083e191a407c07926911fee0f5825e8fd70eb405c880d0b791f6e2c58585185d1dbe18082a9058d017e09e845f0ede017a3c0c0d32a511b9e12387da8d57161c1c680568017137430685f28013077437386ab016a002400595d48e4f053c202951e8e1b048439346f398a22e1c73f8d2e8cd30a4414a8c5089730a544f444578eb61824083945f07d510967ca80872b5509562ba85bc82cf466ca8b415f8c2a105a05dc379060a511a02cc3050789015e25c87810b61015608a8029037d014e13188a0800b15ec32f855b04020afc0174003806200d401b80331fde3bd41a18fea8003254421186f302ce0a3c4ae80350066115c000856f1092180c427823928f1000600280530006000428a89728007145440b400180021b3c3ec93750a2a2312000c031006605ec0c88825006600c40bc817b032209e4001800100aa015c01a860326ea1f4c385825304aa08e413a871b0d86057a029c031006a00cc436880f117e25b48c886030fa61f5c38586cd04a605ec11c81911589001601880330b56014c33487d70d9a1c3402c8005101e05ec0c8883c80b319a43ea86f1006a215405d829911110016029857b0009014e01a88b910d646443ea86f101760a6444b40058b0600dc4c280350cd21f543e987d70de2492c3c5870b0ed21b34ae285b1000a1fac3fd80bb061a22344e94005806200cc0bd8191096e2094001805300aa016402b80350066180ca3c82550ba2172c11c827509f21c6c39080050d72048c212416782ce2542431c60328f1059e379895d02ce218a3a5c5612796594a0b3c1670a6e07c40f78885053a24143a4c6290909059e2b78031006a059a386c031006a00dc2b686690faa1d1c378832b0a76083c43588f910e51bce14a82910e1a23c440288b110c600d401b86f323522432379c1f1006a00dc39c9185128a24344a491890de61d2447c890a8e1b51f4458870d0ddf00c401a886311e224944aa856503e21824107874b0ddd1c3601a80370066218c478892504761824129870d1cbe461428a894891f300c401b88f8922f183c23a89158c6a194a487c0df077d1d2e01a80330e95241ea768754915322a43dc49018b16517247dc121243246ba211c95911f62404487894912ca146430689510b0600dc4c29473120e247431a860d0ca6113c23a893f05a2108c1e489248233473c08c491384724932483c63528e61974483490f9292242e28a8954920f11ac25183d72006548a481c4ef21652406480891d12b2254447d89490a2a240c01a8037127e128488a84ef22c9240e46d89552ca61f8c3ef924b231a46cc448829910c64d6c478490191f625244a8858b0c52256448082d125761f8c92584f8920324fc23586390c1a194a47fc573252523ee47d845712b923ee4ac8035006e00cc47f88fb100a218c4a48579052a479414888b1124a46a447886090e16593a47fc86300660a5414888b111e208ec3c648fbaa8a243247cc393064d23ce12992a1041d1d2e3af870b2ba2174412944578ace42ac719845689d746043a5921488af00d401b85ff09d5059e22b820e801f03440ee8e6d001d005600a816691df0054b5a46d3802a1b4a3edc0150fb523b600a95f485b3005416c48e9802a46d2473c0152b05239600a926691c70054aa448e1802a555246fc015292d235e00a93be91a7005495648d1802a4a3a466c0152069232e00a921691930054905444b802a112a463c0152409230e00a91bc805f0054017407d802a01f2460c65f02c922ee79e913f064244da318c1cb0c610176174805c812f025c18b48b38bda5a6c4c248af8cba589a318c6311153481c95d48a58bda178c2f485db294501ae0a2806a914303b4a6a466383e2198a44fc14f2e990b9620e82e48377077c0dd48998be2472a449ccd12df1223e30093228f1b15ac3c6431f8bd20c7a446c65f24bd222e021974e910f0c14b9f488383e249ea155c54d055521fe26f8eaa90f717dca4c482f8c1220ba43bd46529fd042609b810890eb0ba4b9a431582da5cca01fc315007d21be063954a90cb13a499e47ff87a21ffa42fc04520c50c96302832490b719547334857812a058a388c5770e21214e2a6941490a3160c474484baa7e470a423c63f29151f1627487c4907f195cad248338c0e3202417c23b277120ae30394d2904f180cab64127827a049a411c5632b9504260728108903f18249e2427f82aa09fa40dd0611f720604879481982fe3dca408c17d20c10076030801d01510fbe1e8846707dd203629f854506f9201e15c915e8fff014402684670ff318e422447f79f76461c83147f3adae1fc627e96528fdf053c20094e70fde18e424147ef829e50421b9c37706e6156a12fc4e904bd1fb60b694fc8f9f10c49a644518f9e5a4c6f38451162d1f3e5828b0108aa2c323d2d2510f611ab61a7834d05fa03741e14091a516030405f83c3077a02442ce954c8d2b053cba5974c85a700c434a40078282033c0b9800723a10036356873d016e003416947978cbe08fc9cc472580ea01cc29446c189f21e5c1ad455f8bee18046d343f58bee180c63c43ef8c1e10521f4c0cf2a350e0601980311de5)) (q (ReplayFast.packedGroup 6 0x3a5c19287872c762d120d9d52f20da2d9c2918b6281470f34272829528da142cbb0800f05a652bc0e3864300020a442d586072c7a213405187950fbe1fb483688670e56468472f88810ad21f2427381b3056a2e84444829d09661cc40b28f79110e5784a66908a91130c2c5e086590f72570c0f98b4e91032e345cb87b917211fb63f685330e56397c05187df079a071cb1e82d3001e0a744408e97173e2ecc9b88b7291032e345ce937116e11fb6299872b01461e5428581c7079a003c169963d0f5e2e5c5a591b316e11ebe72f86590ad23a5c5cf8b4d175a0c2c0f995c28a670f340e3963d0476003cbb08575110209ea051c3cd038e58f411d82d3001e0a542ba918d0f0a1ebc13d886701464d1c2998b4b1d2e2d32299d63d24620e1453d87ed14fd028e2998713014626f419289ba9103125c42e84c724621c4a433c1c7079a58f42858295001e0b4ca97906d10ba270c4df89c50146148c4dd485da68e2a02426d63d10cd100e17781e3028209dc39095391116100c0248f709053098c977477f898e1dfa3fac3fd2be50b4e28e97610a3e193c0948385075a131c37f87f505a6207e14a88b711dd1fd61e681c72c7a1fb416988ef046a2172169c00f05a65d823f6c607047615a474b82b90f0e51c48d0853b04f51bfe00783cd09ae071c32c82950a16182c05186ff047658f43038859172e01f423d8471171e2e441e4862f0d3a115a37fc00f2ec20a54455807d05a711ec24b423588f621a447741298aea166c2de40a393ba58f44dc400f90e2003a020c02b005a0922007c3cd09ca0a54a36851d0a3e5d8424995450c86142c00082910aea16ac305865b001e08d4169811d014612bc25586350b32194c12a842d065e0cf41da807d2a2a008402082030ab626147458e491d663afcba28ea11c4604fc0f082e924d9028e00780a30c16551416982350a3a147c0e3829502520934257859904aa0ed403e87f51052220445388ad030e22f2094c0a303c615d4aa297610c160b4c09482950926047411a851d0a3e190c28580010522196c0b284af095618d42cc865304aa10b4197833d076a01f4a8a80210406156c4c28e4b2e8a390c70e929b1c8e391417495108253013447784af076a16642de40a3852a5d84249860b2a8a0b4c08e83cd09ca51b40518141028a3f62051d7612a8a15d4051833d0b7a166425740a3846a0f34272829528da5d84aa282910aea142c305865b02520ed4051412981460b4c28e851f00fa00842dc832f02510b4e25784ab0c6a11c432941298a3a147c32181d702ca030425784ab0c6a107432984710f9e5454101855b1cc239bc71681291d3908d6aa2973881475d842499545079a139414882950aea182c32d85bd0a921664a1e84a92a4e1dbc31c9286801f0f34272829528da5d8424983190c86142c00082910aea16ac3f695271f5e0cdc1a1802b005a56a4918811b03ae221c00780a3221a443c797907f21fa012417580d303be0b4c85840a383c6028c89d8f3f2116450402482eb01a60b4c86340a383c6028c7808f4f1e9a093406c804905d64762051c1e3040e034411a87010dfe1c7c92d8277014609340418fd4801f441c7fe914b22a23d14849911d22660124175820702e2003a3f6d15b0c16207c31c86532ec20a54a578887111211c41e684e528da147428f85ab0c861fb486d8f792162078c13b90c70e421c0c42682071e4a0cf435790e911163e5a426c84d046a031403e47ed879a139414a946d222a190c14881e3049a09dc38e86b10fda05948544889aec20a54a579010910f221c0a081451fc9221e7fe813f21a1207eaa2976109260a54285956b079a071c40f8bc92c7a3242442c1e310be414c7e29037209e0ba4126904704ee03548ed487380f601dc241481f903e484c3988d82903f1f843ef875f231a21b45de8ba916ca270440f8bb490db07c4a2c886ba3d230ea398c5910cee4aec909862d19950f3628a83cd177e071c14a850b1bea37b4643829d28b2334c9468c1c879b142c6f68295038e2efc3988c86838f14541488d1f05220a5462583cd0522071c5c148559d2e4a943c341c7852208e40e3878d020e2822424c1b51705071e28a81c68ecb0a4469446f9989608e465441bb833e06ea0e3c60b0eca194c28581c70522348414a86351a52484c3f18e5f249619fc37c88491cfe2dbc8d98b4890932f5c0e58c348df332b48d98bfa838f1d9414a851f0522142c69085750c16196c2ce9231053a194c4438639109e1be414e859d0522142c69084d9052a54bc96484ad1a52484c3f18e5f249619fc3aa81c7059a089c0f6955f10921ee45c0883f19e5213e10f928b0ab51d963b2829d0522142c6908295109e1be66898c4716fe3434314858b0ad606d437c87c8909f0a4447b850b1a420a542ba846708f6213c477879924261f8c72f924b10921ee45c08d171cfe31223b2c2910a16348414a8765052223dc23d88ef08ce142c69082950aea213c90987990fc6397c92588490f72329c8d98bf48ecb311c6528b7f1a1a2fcc8d9856b036a1d943e4484f852223dc32785752a5e119c23d88ef0f3234a4255922e90932df46228e7f1a050f361488ca887970a549648b6084a31f94348919c83ef403c9e69170837308e431686570fc21f7c38587b7231a094412983cb079a47a413581f503ee) (ReplayFast.packedGroup 6 0x192e15c84b50776458425a83bb0572261432d89e90cd231a404e865903e20e1c3258f49100e160405686712a1116ce10b82350076220414a8291001e325c62789e50b664b2c64d9683187d16ce0f88659192e0e4c2b884b50776319c8ff858706161d0c76d879c846b085c01d888107ba08b4a3585b3046a19e425a83dd092e442c5284679842e12d401d80a28b6b01b438345b3852a51b211ac217096a00ec1ee8639052a182c32d8107092e19cc2a095cd201d08b610b84b500760f7424b9312842f18e4305886d052a3214527803b11020f7424b93132c32354a01dc00f2a8a00ec6f2803b2a8a0a4468e88810aca085c01d857d0c16551431c8295190a08ec083860928b201bc3948de30ebe1c2c11a8252842f00ecaa28a4e8077003c01d8a5500760a445048881042e00ec116829d259612ee4d08a2713a64e848d59458845b220401d8a5b2d0627d2027c04f03d201f210bc03b052a278a0d8d68313b105ee808816d21e900ee01d829505222ab40b28c4b0322055483b403b8c160a5431c857d2a4200eca57865281df4e7430d403b820e085c077823b1102003c01d878d1bde14246fb858b2cde335a01dc6390c16194c2278881042e041c2be80ef0b0a59bc11d81f107ba0a44305800f0dde18e43218fff09761724ade81070f1a16142b286c90e0e1d6c3d3861b007616ccb5581af0362081c15882ef045a05ec278894d0fa112ee2c2867908ad03be1ee82910c16003c3778609110218e414a8d232612194c9e68fff0df2394c238844f0b0a159447b88f50cae10743c68d1f0a12146c690807d0c52031480891f300ae10c43f187e1072e3f1c92587b701de04ec33f92f11051085e10b860b110218e4148800f15a606446918d290aca0a749658bf719fe1624114838d0b6a1ec4348945f0975085e0838881047607c410b8ac3110706440aa94db2e11085e305857d1102041c007821711062ca414e8a94910706440aa94db2705085e31c81f10476041cb58872b0e52468437e875f0e160ad430d81af0ca6113c01d82b109e237d46f792cb0452360410b8b1e91035a7c4e0888111062ef45bb888917920a749658b511742061c5404889801e2f0c11d85850c5a52e4540488385222e0a440c6390c1621b62358652864b0104ac782c3064921ae0c895fe90cf318442ec5852cde30da42ccaa7186e061c62943ed8792571c1f643c187825b6a428c1a50385213611d86f890672f0c6f7963d1a45207ebba87e28fdb18e425647c981462d721d2c3ab074a01f20b4cc4b16ca315c61d8bdb02d2322a3d7d42722dd100e7cb8fe52162436c8688f79019a100a3cfc393070e28b23bfca5d14360e2451446ff81ae44bc854915b00a6418a347c6392add00f601e939f1a5500f601e8cf7071a33c2303c2911a6d08ae8939151221e06ec82c41c7806e00d40188f2a830b07c432181b511061f2473f878d106608ac8d0879102820a0437a8275041e1c7435893fe8147028c3ef918d030a51645c940a397260a440518cf50a12003ca2c91a1056a3594a2c91a10aca4bf46aa40a3838e2e4c303823b0145181e148800f19fa33e4690829d17e208a40f788511945028e0e38b930496003ca2c91a1014635b46b5856525fa14cc6b140a3972651643948715038e028c00786071ade0a749658c0515d2353c9b38cb48c0f2e4ca2c87290e2a46840e380a30aca357c3038cb2879b4c4c2bc860b0cb60f32303c24b053a4b2c97e85331a9a2b9c9b38c028a6718d4291c60b0cb613742bc9313092e0f3632983f107fa4aacaee8325834a13c215ac56b25f9071e00781c70c5a5b6c65a41c7801e47cc6ac40a39aa6003c5c9818503e251648d080a31a8215940e38d43053a2ffc97e82291a7a142469f82151961071e0078d410b0a59bc65840a39726003c0c280a3001e35640e38d5e846b06bc32984f1089e0ac401d41c7871a161c14e8c010aca5164395878b0d1d06161488cf481471644b6d86770c5a32d2007c0a3038e0a54285860b001e0614329861f0c6a1c2415a8c410b1608d433b42b5a6b6493c3f39213052a322211ac2950fbe46344364185ad3e003e0e383cd2c7a2704007906d038e0f34b1e8235177a2ed45bb8a8102aa4d1c0c881210309003e11a800f092e5d8211ac3cd038e0a542ba850b23ca08d415a8b651752270419291a110b90c963c38e96856b19640f8963d056a1cac43542d3847a30ea15ac6072de64a4c6314235801e0f340e38295172606ceb1e8c568147003c1e681c70a3e147432780a3018a06ccb1e8235056a216446686fe856b0f340e381b32c7a15d4bb0800f05a6028c062877f2462142c29987af0e5508d61e681c7036658f405180c5046906ce16980a3018a142c14a83cd038e06cc291832508f6207a051c64f079a139414a946d0a3a142c2ba9761001e0b4c0e386590c860004305865b014606cc0f88523064a41b41f882e318ca181c395827b046e08f42f98549130a52ec7529629056a39acb948e228c0f15ac26b830b107e570c6058c9f053a2f82291c00f052a315a192c1f1089e0c9463196f325b61cacb0e432586160c9463a89e71d2e51bc91e4325861615ac0f884d70cb21634ae0879f0f0e1d0c3ca8e970f72277c636919f08d632120d9c50b0aea0a541e6800f05a6135c0e38b5d16be2da42b481b316c2))) (q (q (ReplayFast.packedGroup 6 0x447a201d0d51e32419c3a28fda845f4f6c022822f0276098c8ee8cd6845f44d41098fac830b061420182630cf241ac78e90bf215e3f747c6808502e208ba33cd135212a3ffc7a391091f5a05f40b686788807447c9ed811f217a001e79b879d25623ac4756800721fd06ee321840303760614354826321723fcc8918f3522420ba4a1646a9a19a3eac7a1908f220a060433cc2070d51061666b8bed17aa2f9c5f28185168d06ee88b913103764402201c6790272100c88b91311f46421c13193df2a01100e06a84031f063e7c7b08fab02da014a201c2130302446c7f990f91d4e3cd4754800684570a5496483cd0c6a148ca3691fb261200f4299811f053a0a440b2803b001e190c32d933125be45fcba897190a4a15241dd80c103d2542c2018fb12282449c109822a880742a420186ff0d6f05b480846799f2242e410990c08a6719e41e68635259200ec14a82910c16196c255853323f6194c01e81310d6e1004a8585410ce51ade826946d207e1be4a3693d902ca0f7432186b706ea0d9481c8fc703c6093413b871d0e421ac4a15901b1ece222c80f46f9828205147df46b782ca190c35b81e3202e404c80d8fbd203a0354126804905d2476235bc1e307ba190c37c8fbf01ce1ada37cc1e307ba41248288fc720aa0354024867f85d25d0233cc3cd0c6a4b2401d82950c16190c32d92df0a66152498491fb0ca651b401e94492ea2542c81e93d92096221c442441599ae04845dd8d190d12291a1e6c03b095a0a440b292c9001e42a43e890f50cf2418c0be83cd082919e6098934d101e1eba1e6c03b095a43d48ad829102ca42a414a817d0cfe098c89781e7079a445433c92530fbe46349ad8a808cff05f45614679954a212456b4415abc22b7a051c295001e201c0518415218a2f641148c5a830b15c40c24415852a1f221e6c60b0af20f3427842d380520452116d467082d085e31686290c56332a0d8c4b7213d043642682d30df102ee305848f08ea51a201ed2c9052a003c30583cd28c621dc015803d091e11d4b6184150c6e52c408a405793a6283c4db927d141900f696487db0076015c256803c80af0a54148800f042d00f696483cd28c6009c05682912b5200ac14a800f0cb6182c43b80570c6e52c408a83010a4a07a403983c50c860ac44c28041255619fc17a810d10be076430f87db2a1e0f7401e822d1ef2033c3d788170362084411587d11faa4284812817301ca4e9201ed2c90cf200f405d85a902d1201e14a80a313b91f6e96483cd10ee0a54148860b0cb618d402b47438452005a377c7d1215106c63ed8deb0cee1f8c37881b1141634ac5c295a717f106c633b87df231a06c43778c3c836351640d843cda62600ec20592d309ca0a5433f82b1130a0f743a183cd0c6a12b23d8c2632a011e767ff8fe71fae3c0c7fa8fc702de014a3a2c1711dc11d0e3218744821b0a5433f82b1130a4b241ee803b0522003c30586430cb652943d892210f3a04c41e684e525a6203c31a84ad0e861f443d787ab021a42c23e8cb1d1a3a055452747b188f6511409747aba1a6455c25b91528f3b518c43b802b00ae04bc31b94b08e8b456c88a810d821a40423a1cfd5212641fc086c1e3049a043233fc4ef28d900f61dd86790e8619fc621803d23462d6a3a1cc61245a2db233fc67f0e7330ec377c62d0cee1f7c8c6935b16c919fe2c296868cf3276425c89db13da5a0c4d9422d9e023d141268f2e842f028c5ae822d188506c65b288d516a1015e1589463130a4a1a01dd06d042e06c401d8639052a0a44007860b0ca611ac02b867f0cf22d845d58a7f17664d1c14e92cb0e562d3463f8b9e8cf3003c148803b036241b410b86390c16194c23580570cfe0a5433c868915562c2c588823b053a5634549468982aa06440bb4679801e0a4401d81b120da085c31c860b0ca611ac02b867f052a19e4638467f86322dfc6858d0f15a2344c1c98191053a4b2c5f983bb0452430202bc6390c16194c235844f20da06c401d8291001e1a242b8867f1a16015c6874689975e2eac2b180568cff18e4305865308d6113c83681b100760a5400785710cfe31dc63880578b0a0e4c02b467fa0da085c0d8803b001e5164395872d0f161b3433c945b0d122c2a33cd06d042e06c433186390c16194c235831900760a542918dac842f00ec51a41b1807606c410b92c91469085e0d8803b20da285a0d8c6390c1621b40d882170145192e18685a106f916ce0d58203046b008c1244217801e08d4964803b064e085a1e5c7ab16e50c9e6d282a597525a0c65f4235a59200ec11a92cb1b5508d696495450076367c10b92c9007635d45818dab0322055414e93d3181d085e964803b052234220d8c03b052a0a440d88c472592310a0d8c295001e06c410b8b5d045b219c62d421780760a5400792c9079631dc63e9683187106c601d8295042e31540d882a518b1085e14a92c918dd06c6965829d10b22f6201dc295052200ec10b82350362310c4ee822d18a60c9c630829d17b221ac5534327801e00ec11a82950362316c1488c4310ba2202116c295007608d40d8800f18b60a4462188812596219a0d8c235052a003c6458881042e08b42d982b90c0a0e4c0d8809d064e1d1439c95c88363085c0078295110200ec11a83dd045a51ac2d9864b25960a444f681b113b5) (ReplayFast.packedGroup 6 0x335c51d8d9b18ee2ebc090823d05021c646da85091b750c960008635052a001c3058653279a0a74148800f0ce64c4c2ae81bb02ca43146d282a5975208a460741858c6a182c32d86710d0a469c24194b30f7a12ac24b830d0ab616cc2f981852b020f6c11ac0290046080a0c2c30d030a14941be82bf066e0f6c01495dc845717cc0dcc5b30ab503be30580010c6a194c01d934d00ae4c2414e8007001e167c2d286830a4a06e407792e700d906e65d38d9b197a30343a18d9881df03bc5f489d11526521c60840ef81de5ac4395924b236628e46d78b09030e35da077c9f119822afc4358cb880af000431a860b0ca60a74003803b052a0a44007865b00ae343c6238d0716fe2fcc93e82291a1a1374284851b1a420a745f99449194a07548208ad080af0a4414a8c4b00020a5414e803b0522003c077805703720f2408386090c6a182c329844f170608ac96c86f284570f2408386090c6a182c329844f04562fec96c8e7e845749f468f41b99a322e045fa927d1a2d03be304860b000218d4329844f053a00ec148800f0a12348403695451412041c68a83c90c5e0fac3b0875b0dfa1d5c0dc80ef1a3906e656c8a7915721e8c54740ef8e1a32a2036c57909ba000431a9309000e00ec14a82910c16196c19285f326662094aee4001884e03bc2c2806d00021f8490140018cae0a9403683c9000214cc30381070c120a44305875f07d6113c32986371a420f34ad940ef80021d92036c00100760a4468a40018c160a5400382a50a66181c03680ef000206e431b84270b0a0ad41e481f10c122b0c59084d91d2906e632993cd0469000615285330c0e01b4077810700020274b23803b16250006305803b00024b9c6a540ef80762ed40368533047619641528607020e182430583c90c5606e45df85790a122f0426c869d07da1c1c07741b9854a14cc3048607020e196411d806d0c5606e4305800125ce2e4a0dcc4d705720fb2036cbc90c1614cc30382a500da59346fa85790a1208ec32c81070c1216d46fd861b09b218bc0dc406d8076374a000c03b0002374c0008deb04560a942998607020e18249e1806d0eb508ae5e480018a660a9430381070c12109c000866904562ef2334d6530eba4f0a115c4270002159431582a5079214cc30486690a1208ac6f146698c16109c15285330c0e000433485852cde3382334c1f10c560f2411d8659020e182426c86690d3a3a543838cdf0c3615e40dcc1af09e20ac41f640018002109c01d9683198d000632186790a1200042728533054a181c0838609084e00ec4308bb909b22dd40dc921e8cf300ec5da853304760a9430381070f1a109c01d9683199119a626b823b0cb218bcad08e7e8c0f0a4450489c10076290c15285330c1207c452d83c90c0e294c26c8e9513e9181e21382a50a6618242b28a5b0c560f242848a51045708ec32c822a8a67109c14882951922312c2c287388a474d1c8c79202854b001c1488d09000e36ac00382a5084d0ad63159194850307c411d856b036a0ad43c68e7f23421e4414086f502e2083a213c00f084e335a11ac1070c1208ec32c83c90c5608d422b4427800e00ec14a8291001e182c9a984270c0e283c68786691a322e1c32b862d020e18241e485231a42136434e87070eb6186c0d781b51a5e15e4ada84f08a4714243c68d2e884f0a540078c8b05220a540079353000e00ec29185331776291c6f084270e52493c38587e70c3606d46ec85090a73484c6ee4533801e3804319800f000e0a4414a93530a460f2430485390fbe14cc9098df68a6714244194523975e37049ad924f23421f9c9098dbb0a120ad46da4427a6b62eea20ac3c90c66109a201c6050c122792115c4d704550f3614a8291109908d6729869c845f041c0da8fee84571a7497e41bb93be26f4503806f146d02ee0128234807b06a40e94007800e00f405d40078a660f3431a829d05220594964803b052a003c291946d000e1f4402c81bb045615ac64281b500de41e45fc82291a5508ae5bc8121176d06ee66f81211ba901665578ad5150658f45954007852a4b241e686350a46003c02c9719015e001a02cc03b04560f3434186350c16194c8fd9309053a0a54148865b09be542c02c867107e217cca2585b32392156a02cc03b04560a5496483cd0c6a148c9848533023e0a741488165001e028c117839300b226840cf955121ce05f484e419f823e260c0be81811f0901661c990c500b206444c1955121cd016654082291529001e14a92c9079a18d4291946d007a071c01d822b0d0647ec9848533053a0a440b283dd001e182c32d97190a4a01640ec81e9030a001c05e8023022a067c3de8671014622ec0dd8393045f105459989a9150a2b643318ab08377439c06a909f224a401c8a78f1500a5067e022811f130a5d140dd8139033e39cc726867f1da1067e0cf8eae837752d47438e6b16b1067e4c282ef2e8a011409c8ea30d2e067c72a8ec92e3e1b8ca2140078cb6182c148829500760f3431a9309030a4b2400785232e32016411584ab0ca6203400384012a410616957804105c1001e1e6863526120a549648523001e14940f481d92e320164a36803d038e00ec11584ab06a61a0c30586530a66047c14e829102ca0f74321865b06fa20342a8952107e217cc11b81bb27b606141178403000e)) (q (ReplayFast.packedGroup 6 0x54dc1704761808a1d8203dc07b1295255e120825e92ab0124022902e92a301d40388486929b0c1c294894b80ee121a4a4c19f2045251601681d29287411c0be908a917322e41a8438b87160e5c57a49419e2a3f4c0b78efe927f3c3c0b98fcc927701eca114937a536388476f8e1d02da387a471c8e3123524d634a8259123524ce2d2893290c316cc78a88609267511cb47492da98601ba495c9990726268a37ec6fd2a1504de42e8136924f1974a04479f8cba0534a20477f8b561dfc3cf838d1429005e8628991132e269c00b899485f30be4171492587e60d42490c16d11f524760b88f209237053c97b491981c25452486c4d709b23842485c4df00e607a405f80c10b4607f22d3c5a7044d2416465837c91fb00bc22582ae91f71d948ea942a91f30504a7448f58ac215945cd48f1827e5d02021c049008e010c7ce48c780f60712462c307246520ce019803700623be2068c83301a11d8602487609117031444580c6917f07940f08fe8826f04dc7df813b1fb922f64438ae491770c1c295932100ee22ca170c2e12d1d20ce06a883281a320cc06c80d11e4100d6019803500623bd245cc303100d0c4e1bd82f9062522ce17c92c6915b176445948ab8a8e5b52453c1e503ba42d21c8c39707222b92081c103118d225e270928691170db41e142ad80e61c94295863b0b3e141430c82ac8deb011437a48899efe060480d48818a5214840f595ec862716941bf837b06260b823a2c03701ae1d1239bc0450e6d213606a884c8f1b1e34426485d827e21723c8c1e103ca42ba3c6c0d90f1902d6040818123a202d436c822929811dc67f0840121cd1d1617792708e6f012402390448deb011c0218f688dc743240be90488d6b22043c846a58066538a15dc0a31ff5034e06980d71e4d043e43b83810dea043c7df8fe11fba3f7c7ed813b04c60bbc0ef8770821f04dc08786b50d4a0aec85c9031219a077c3a246a5a05a432c85b80e504c6077ca1c42bb8e6e1a94177953905761b8a09bc141027e04dc81548859d7a3ae42f942bb86420aeca8e4881910205fc0be8f5a91033efc0c18f5e906720cc06780d71e7520ce78d80d32181031e4198f8b018e3c6a43bc877110a2202443c393071a2b82442c0d3019a3baa440cf21018e3e4243bc0cf01ae032477745338a6613ba436d0771f32060c81c4867a04e416c7bb950320a92186003879090bf06047d3485d828a04e47e048598096036c03e484da7be4f6c7d14849827e46e40cb4833819e03247764829860e1222412c2170ced205e2c296ab042e47d2403d26507891f6e27487fb237614a23e4c1e50f451ec684f90eb02fa416a2bfc4ed0afd050e09f81428f470504a1a82768f233d747e481811f7907f60fe92b3044d1e360658f908edb14a4ac2807c8e8b098c3a24765827e065a3b0c0431ee10b7606580d11dd50ab699382dd055a10620a1c143026e40ca05bc0b70d4e52fa3aec139028e3f0a3abc0df07891d160a09437021d1d0e2bb93928e731224245841d07ba1eb49e09406886b0be421a8719829a122238bd6ff1b0d1c3617795328e0f197425646ff8a8215441a546fd84b21a5212dc4e904b617ca37cc5a905411bd602380431f111bce88f81dd22691b8e78c81df1e3902d60cb926301691aa621d88a48d0b5d24508467f83c654c233cc4c30676203a334c62b11f5181e31f84488013084c00440078b66001c0be8f748b6b087c99c45b3a0ea001c7cb459583ba0794821453ba2da3d5c190916286af3ea41ab913c8a673d941ab90048a37078c0f2910289df3ffc7b28fd71f8e3fd409d87b0897728ac8d989ce830b072c168818488af072c43d4427847e2822201c52105f6475cac843ed8c5627ca128c25129550f6e2358e7c879b158ca40435f8c124eb2192c1f123d50a968d0917d047a33aa140c4e92c3d08662b7930e83774d8490d41a387a2119420b41858166165492182190e2e14ec1af4015809600520b4c1a3037d017e07682f32e765a4c02f40a38286051c0a48fdc80df15442a4837c80db0fe424c405789de554c9ea400f99ae09b46fe400782fe5d72000c0070a12006c00080570c160a7401d8295001e01b4aa2806f1382295452989f50e86274a037c06f16ca2d445408bbd0476041c0f9888280df18d40378c891876322c3a18bda80df07c411d810728b2468422b83c91b8e220c589406d80da001e00d800100ae18d43058653089e4c2414e800700760a54148800f00de028c97392c5030a05a414094590e562c7c6c08833183a1bf49d04185977e2ed45c983c925b5028e305800f052200ec0038001053a18d4329930902ca0a5402b801b00de4f348d3848300ee52c42cf9331030a19cc2be946b015e028c47e8bbf2ed2321a037c1bb0e26113c30585250b3e4cc40c286730aba15f4152823b00de09ec4dc8bbf2de61caa152c40313ca27844ec899309ae0f243b6406fa8b201bc3948a4513f226943b483c9276506ee31a807709064b144e08a550976278a077cf7b20d2060480b401b8002015c31a8295000e182c32993cd26120a7401d8291001e0f34077807300ee146c24192e7015e059400d89bd0aca06ea00dc2a5064a05547e5801b20d10c9653f8aab05022c1a077c325000218d4984860b0ca60a74003803b052a0a4400780ef030a4b7a1e6cc131616) (q (ReplayFast.packedGroup 6 0x197423a8973113d0d46869903904c642f2188d0c91f32434c81c897521790c3e183894d0a5207aca9d42dd935626744ca8269132d02de9a6807f098202dc4e284a527f20b72070c3510afa4c4c1a6830f058d02de9a6807f00361314260835105fe12940708311053a030c05b42dd92da2682070c351264e0bfc2d5847505824c8203fc01b0cba16ac07091a700fe0c0cb8784830b4a0b7419f80a9296654220e8c1a703a10b76070807f0606120c0a785ab234e5c3c1b68481293e000424c80b79282206203fc0e109020a7416e808710e64d340008635234e19744f9896d0f1a227c09b84ab06a6126487980a900fe3ee480789bf016d0b76070848100020a7416e801a89130c34ab04349850a4aaa16ed1a7095612642d2830d060e0d2418895fa84e71264acf424393d24462087d0dd1e4e432483b88a70e19038600d84ab0b4a197434080e11256043c0a78273080a101c20088b311c61abc1a8410f81c2508400d84ab0b4a19742d5810f06061e8c34080e1003612ac087836d060612240a684ef09d204d418685a525920f7418c85ab05ba0a7412189870d6a03bc43689e102fa4ec47854243860612240a6893b284219742d586d3148a4c5c12147c58bb217bc2f688d2855b0a6c14b410f821e038400d84ab0b4a1abca10892d0cba2624070801b095616ac4bb88ba821f038400d84ab061a16ac45d82c12bbd0386340801b09560c342d2865d0b560384200810f06ca0db41d182ad1dc611e499b941a8e2738b471846959cb238d2156c401080a11ec23c860f1172257c2a3857b2a16473c34a896f048223f4027806526a1043e200840508f611e4307830d0b4a19741a88967115625dc357950b239e1a541be824121be0ab4113810e81c311e400d84ab0b4a19742d580e106ca0db41d184ef269a1c4c3d1d337067a22b4a0d47138d0211ec23c804f0a0a0a6c14e824b0c860f743d182150d6a03bc3e49712842b265c4ca8991131e269c38982148f4711ec23c804f05ad1b4e49b855b06762502277ca2d00350b7612b888a85af29144a4825781aa0b72121c5470aa60fcc2f983f111710386340860f003612ac9a68a2d053a11ec23c830d0b4a0d4c964865d0b560384043892d06fa25b43c690df055a090c2f992af07e2142427789bf135a1f144d242438486090412b9193021d0ab60398513055a02a2087c8c30a4a029c16b88e681c3006c255934d145a1a04125829d0c8616941ee865d0b56249412082572632464c070837526a2076439b80d1026e1e7452286a50f46014c175914c81c3034423d830d07ba0df44b680e10da6144c717879d148a21240874a458f3a28a494a4a2d85364b2414b4a298f3a05b450dc1731e2d285eab98852909b14fcb52478d909a1e32124d1432252454c82d8fb3019604ec00441aba95209240d5822693bb3ecc84f818320b525e64969650913b266444e89a2855b009cb2a401b855a053c2d5801b12f2197418384872e62101c4ee4a15880e24d24eec681126920a60a788289257019c0318488855b0ab400d84c109020ff432e893b0b5627cc495867107fe0fc445d942509e218ec8dd89db85024caa495c2ad0982126a3b6c94113410ab62d5801b12f20ab424084a512a201ec2d583070eda0534408892a92f30c0c262883d901e1222156c01b0b5625e42528473053a20f405780ad00e600940e882ac907b4d342d58941134225b4060883d055925e600d9421269a02bc4a088111341006e00d863512f2053c20084c109064c2424f40b582723d5c05a8fb892f3006c31a865d029e3b8c37e48899cb622240bf817d1edd25b643689db1f0e0604813401b8036130426284a512564d34408492ba2da27144b6401b8036125c2d5801b234e2834000829b269a24ac82b913f21ce2774803909d01aa25e447d88a1133e26b4aec8996925727144954a0d86060f122cac83302fa16547e38f0b0e1a41424f9c5ab09be137471c49f18002127a3bfc8bd0efe25049fc819e93d3011c4198f41227244d47fc908d03be1c324f3c1eb265527867c38f17016a409a4edc17f02fa3dda077c0ef13b605fc0be8f6a93b73e2c0c190288037276c4f0836d08ea0f74321801b0536126c4e2934d052e092c495913f200e1f248a7492b9256204640890f293c311d49a683dd0036126c4e2881880a743ac82d909f2252014c8a946e38dc64232408c811214d277684e900702da439a4edc4750955273ea6f8e4c930743ac804816d213d25264d990c8903326840cfc949033e20644c14941928243ca4e2d00f137f43cc0b690a69377144c03e49b39ff205b48464925924a0ffc1f883fd0dfe17ca492c8ad1249261e4c3898f0ade26b24c5c2572655262699b943a930f26ac4d1899f292226b2471c92d06fa238c34a49818c0209ba499c5a50cba0c4c3de80bd0a8a009ca9b9655126525ee3de80bd0a8a009cb334979a13a05f482b4977861a4ba210ac229042925d609d894a86835c5c1a04973ae2e259a188c351004e0c449a0496f86220262155d19305564ba201ed1b7007a097a155c1e7055525b64cd8389133105c60b887711df605bc7e7477182da05cc7884171a0de3c840b8877092cf15042a8834692bf15042a8834e92b70cecafe41038bde17b4081495980ce018c24148bd910e22f41c48af49297098c00442e18b4a) (ReplayFast.packedGroup 6 0x2d68ba85ab00d6213c2148431085e1dfc05a88619dca285205ac5b301691dfe2d58771086211640a7877e90bf404439c90628ee30db43b8483b92ee1faa20cc83b2a690b6698985ab10be11941e886150ce6106429f82c5004e00ac01693950a4207a416c485f8b5656e23f5d3950fd6148205ac3030b561d5c506960301ba02d2427c521272a504c3f5c1e924211e7e80787ad20c101ae03584710c72194477294a720ba2042035c06b08e218e420e865121e63b948ac879f22da451c49a94a710ba07948079061006601143d686bf0d7248d436b839703351db66f38cd116091d764d589af132e583c4ca45f18bba17c215dc13f057519fe0a0867e8e83033c93b473d8b3a1faa37ec5650e811b06496876c8c2f04fc3ae405783d6015a226c59b0c2d0f062c49450877700cc9a24069829e01a21b4c58d0d810d9e2c196ca867318fc47642d98c7e0b62035cee300d60c7e218917482cf3c5c103908080d701ac96583850c72113c0b3836d06d211341ec831f0d5e0eec1e0416788ce01ac31c846f083a206c1a985ab1dca418444f900f02ce1eb406f83390eae0cfc35f91632d9e1cf41b3887522cd0eee91f825680d716ac1dd831908de50743b8863908e2213c32e829b0dfa01aa1e0d6030781213e2579174907b05bc713428b85160592035c16500d50f064d183c1135d02d606380b48fb7196c0db89348f474b240574525938a43cc80790a70f3e14940738459032e053436b968b20c11e7e06a80d7227d046632881188f37152c2aa838282334aac12c81188d4327244db960f13690fa692e83e880d7031c85390f3201e3ee48ac8f572a521a8403547919bce224c6d941679eae403c7dc906102ce1eb23bfc0c72c0602d687980b5228d1dc606e970e8edb15442a4837e8517197c14546ada1923e64065800885d72fa460b966f17e50186875900900c2427a11bc95521c63f9c86990eb20ee0bac0738236890f0c1c32784868be317ac2f789348b6718643cd45438f2242b40f190be88e755640cd440f944a16145118a2514421584a9e43bf93ea583c50443aba14a40340b690f086271584b05430f92ce24d42a18555068d006e7aa90a502de43c200bc30d101a0d1a003c5ab00364cc400b917f000e253217cd2c321e9095e96190f2849343cc7ab816f214d001e00384010491005e12b801b266216ac4a682f904ae005a17cc01b000e100412b93310b560c1ca128725077d0b5e18395910a41095e00d92df0cba001c31a85491115001e9a680068493006c8ba40078492006c99885ab061e095c0034241abce090212bc0af0b56092400d93310e49092600d917f000e18d496f85490cba16ac12482d704ae02243d142d7867a1ab212bc01b22fe001c9fc933105f225b4af38af28493006c8bf800727f20a6c0b289c50efd08564ee88a70491018606a88fa802f006c99885ab061d001e003801b0b560184998830e800f4d3400d933100c20a7416b829b0b560c4c10a82570756001c98589c5102226ac4d38991132a26c44cb40078b560184189825700360854998829d053611cc03d840f03aa04d40b289c502ca031c0038165018e005c05a800888e7006c998806105ae0c4c18185a50b5638f42f18215053617942ea97591c5e0e0c2a286730be10c4e00d933100c20a7416b829b1c7a17842f185e50b4a19742d583130b6611cc4a8897a88e7133c2d5848f08e617c63ed82968b67508449943bf877e133a16bc01b26620a7403085ab060e14a439281e901820a6c0b2896d05ae2682213c84f0f79095e181883c84832bf457d964515ed08de0f288f8842b0c0c263883c816f4a5cbb88a1b1fad018631a801b25be15243b884e90f3e0184998917f25c219742d580b70be2000414d813710be059410a8337259a031c11b8861000f095c2d9800713c108de0b2876c842b097c06881650482075c11b8a45042a109c4e088ad04522744b2f89d490bf0a04154940a897712ec4f748539e1605cc7e348198ac2158c511479d81a229123bfc3f313411dc614d874580020a5a2f8c54d0a7e21341a584c70e89095e2f890c6818f095c0634745a34e5c3a356c4c7077502de95b80b68be3217c82340b5816a4182292c13f028a3ffa05bc651000202da1f9c00721510af649f816f02da3bda05bc0b700c21272087c1370f3a043c2ca9095213207943a240b780364b7c05b847f08fa15248bf86350cba16ac4a084cf077e0374a208818816f01844f880b6855f0abc7e7877120dd0abe157877102de3bea157c91d1fc102de00d917f269a1dfa030c01b25be4cc48bf82f90c6a19742d5860f08f611d445580b70a4a08fc0b283f30be215342a7853f057a0ff41a582af2e1e005403042bd8a9a153c29f834f10a61ab415e806180c225bc47045258036183c23a88ab0cba18d496f80b70b5645fc1f9847926621494995919287e701cca098a16816f15241f980b691574adc45584750002126a456c943218d22ae00d92df08ea11ec307854922fe18d432e94410eff16ac1dd877f22d5229e82d912904c6454a445c14f0df921b60b4855a90930c1c99047a38ca25652277c98524e21d141748ed0816f17cc1f8884c80ff05cc7a04009a1923e641a89039001242f2017c245005d006e95b801b00fe131426080b70d0213bcb98865d029e0c1c50a848689df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4962120c237007a0a3c438846f08e21454a36851f0a1608440ea824111de21f406088430836233c49188eb016606d47cd4241846e00f400084670a2a15dc2eb83b50b7a09cc0fec76f069100f600084670c7208dc2eb889f08e211bc1208745067e0d0424f8dab0c7213a428a850b0a3e175c1c38373061e00f42ce81fd0a8e16ec11386af0d4625020fec59d2bca07f41c08940870f33f4b7d8d328683119c2388237048214542858577068224f46df8db911de42ac1da87d52462492c60b91b319890d062388237068209021b9c60106e60554545826f15950d061a08601179209bc66e43738c025884967836f8ace2efa1a0c5770a1624245c58d21195e23bc9da83b50faa48c492591b317f90cfe2858a411042273453482bd11de4ed451283b50faa15dc918924b13ae46cc501433398c25bec64d430f980e5bec61642d79ac25bec70442bd8a2a5bec5314241846e000423884671b8a38345398d39131a2f4c28a88ef1c2a2d0c0c88155048235ccb7986cb22f109062bb8871076a365491893d3186508de2338003046e09046d2937304871f348be9396848300040018dfe846f000c7004175847605d436486cf23421f649444225973a5bec5df41b995d20e1c57c41a98b2215c40f8945927ee493c2e392be832f2bbcbbc8b3682e31454477894f116e48ac434413592c623ba087c853207100e601c90f4810f02ec18b406b9f72418485393f121e5018624f917480bb1adc94b4039a02205cc7ac40038b5601ac00194c50bb2150426f840f05ad00d63378498800741742d5830700d600d4a0f8419089e00e41ff83fd00064ef402e842f086610dc31f837b07e62204120405d8b560c1c0358035000600e41fe83d107fe106424d87a3026a372a001c06b00720ff423483ff0b5600d420c82bd0be2000c043896c800716ac20c806b00720ffc1fe82bd060e00d4a0f80870006014e16d864a800716ac20c806b00720ffc1fe82bd006a021c183941f08d218fc2f883d129ce000c9ca9193061e1c3477485f280073e843c68137083a07640f581e900060854356838b246e1a1c3c0842d0d6d00e601a8419268602bc2d5806b006a1064adc934306860d142f5866f052a02a4012958a806b08940d4806b006a0ff423483d107fe0f74183841929ce16ac20e8197007218fc0b881350cb619c429587eb121625b40304039826e034441983070b5610743928529009e07645228053048600e417c842d0e6e08dc087839300b900e609b80d1060e1ce401c8391037105c60cb849b00d501861ee8739117a0cfc0b88060832f06a4035803507fa0ffc20c85ab057a065c3f5830d2bbd0af6290857b05ad065e035803507fa06a4a1e8319044a0ffc183841929ce16ac31f819703d2140c9ca836f0e1a464a0cbc63f026e034420e8505148a10b417c8196835308942d58419109e01ac01a83fd07a20ffc18381a9078a1c9431f8135093506a642783fd08d20f441ff830729ce15ec8c9832f0da60b5ca4d87570c7e031c38683f31dd2217c0d485f2844b10dc035803507fe106421a843107a23ba435f41358cb619c414a85f329364cac278403987d20e4c0cb403580d6125c183806b0832539c2d5838d280600d4adc84ed1072034422c80770a52053409a9343083a0c6401c82bd044a065c51484990a02088432d87bc844b0ccc17c874106e616d4060822506810af606881350b5625b47d0876d067e065c15e8a29055e0794a7d83970f021a1a1b9d2110ee20dca1c6c839083211642d58307029a04d4adc934300d6539c20e8497063215ec1a5838d12da065c3ed879c9073106422c85ab060e01dc29495b9268601acb888a0d242215ec19b87db893219bc14a95928f03217435386b910ce04943d680ed1fad1dfe5198a2f140a583c4f74739a0ee3f9c81c92990e710cfe824908d1e823fe419f91428da711641ff853b109e0ceca4d80148d6f1adc854452583ca1bca03fc07f1ff106a652287710352477c369430f83d6262a0cbc0d107d20c3c0cb86d70db21ae492d877f1f8e1494781477f8f5a409c3c08f0a87d3034482d90eb07d2427a3b8c21b03a11d5e90883a3009d16562ca8f81030240722cac17f02fa3dc2299c53302da409c84a8f87129642121c6c30d24fd0c3e7f38f2720ee0c3c81c405d8e6e1b8c09b8595021e426c84c838d00b91a8e1c080890d451c3621484af0cba276c45746a38702023c48c43819182565201cc137070243ac8648fe721a63c9c83b90390f02079402286a30e1a1acc86e803912051d06741817d1cd11afea1f88990be517c621884371dd2529a2f5c49900d514ee1fe9606801b1eb400686be80bb012402e45258dae1b6435c925b2a1a049220cc06b081f119c000849887d304e4076926102490cfe3a087ad07260fa2187c7ad24ba54a20dcc839083102d62f581b880d73b8c0359174810f021c9fc8221242101ae82e85ab060e02d4187842f00d60cfc430833f138a1f6a19fc431083a11640a78524861f10c420e80df283a1d5c19f877106a60dacacb96cf05b33a0c74d8e6927e238fa05ad17520ba01ac05a842f0efe0b6421482490fb61014203830f0be214ec457840e8fb710b421884290b561f6c2d9883b109212ba3edc81111390b6696486150fb60b623bfc0b500d611640a7905d08621074292c8110a49) (ReplayFast.packedGroup 6 0x14969dd918f232d140e92787d928ad006e00d840100b905ee0bd90a889db3b1471d8eb51cca21fc065c0cb12e9122e46588fc88e72624057446f8c2e050c7f141df83be079488c44358bb217b4b9289848867261415886fe8133080404c43d387a648721e1c07900e20f0a0dcc887037106c60d8907688533c9c25b8f5088371ebc87a42318e0a08c220cc66b04a5101609e84048553104c90e82a929790cc606f8330881f4f5c5df4405829240aa1cbc39721863e4c867903312ea42ea198d3ef266e0cc2006c42100190ff617a85071c5d0fa6359810a8797178c208437386e637f21e2c0751b950e5e1cb80d501923e921cbd0c301963e4a1c8c6010bfe180c639422f845e29021b7c56f06dd0e362ad95092e150af650882bd14dd0e2e11382a0870f17dc9cd434186822cfa1c0c0792cfd086610c8a0e86e733b46e0435996822b7c5658269162108961128a70869315142a685bc86835bbc56e433f9cf63a4c0bf8e3a809f1e6402743338d5e02b49f7808d06fd0c9696685bc863f33d4b078cb285d7583c4fa42d7ae42035423942bdade229ca15bc9f72c1e282a139cf6504263fd211bc597046d08961128a40849b338c1368c92848315ecac54237860e149a112ca1304d2280a10cd459231e4eaa048c0dd0121081e4b6836d095d060680c8f7d030241aa0fece032d52381a0fbc14f05fe101424541cf84da099201ec5770079061e38987e880430004010417185d23b5208cc985006e5d147318045023104d600a85bc823304ec07692ec8043008423384991dc500f6a1e85bc8043119c31c800100424b2c01e8119245e1454218849520ba04d44088b02826b12544088af315c62c7cb748b1c82330a6c965829d0002119c0018dff026a36c46098d79161628ec4358d0e807b0084965829d0cba000423884670c7211bc01e8599245e0a6c2bb8429086216f4328851f02320ed4966940911de545424c80a9103625043f4403d88ce000c6d2803d00420a6c09ac0031bca0a749658cd7164604d44e38b871746061c5a941358c0209bc691403d80424b2c14e800108e2119c31c80031bfe166491785770b7a10c41da92cd093223bc40d88408043073c0b88467046e008409a8515051e00f4227850b28da0004147849f03ee4564889824d18ea08645b041cf82e204d4233846f0c7208dc01085152be6000424f828f0bae227c23886430006113c28f850b28da4f640fb914722b2444c0f28141049a19fc0e78721009e075438180c524d505c62338237004204d428a8001093e0a3c2eb84710ca251b40b88d47176231ec51f8db7013a06d47968b0f2a465624357819e82e3008431c8467046e04d428a828f0a16000424f803d0bae227c52c960d18be327442a8c98826b08dc01e8021026a05c400084671762000443884671af615dc2858dbd127211c447783b5161e330c91891e1182904d609a8021046e05c62388467081e14542bb828f0bae05c42de81fd2b3d05c61da817083b74ed48558bbe839f45648a3912d0a4a09dc023871d0e461b840ed94f5040e4f947ab82b70d5e5c9c06f878d0d2d04d611b887100420a3c23386390bae227c0008135081e12bc8068107191d04d60008a58804300f42338639046e175c44f80010042127c3a285150a1604d40e784670496190c20e82250482462c8a3900f22b207940a082770e361ae418f879e848328e450e89bd0b160c92112cd2116fe08662c58748839f00046d441358042119c11b87450a2a142c000849f007a175c00181350c0218e41258467113e11c4237864326e6451c80791590f9a07940a0827722fa1c6c39086e50e06484c6908b9523c6073c119912d018a013a09ac50b000235746f988551bf1008601e823708e2119c2bb850b0482145409a802124620ed44778931248a24ba010c1350c7208dc01e82410e8a13a42bb850b08ce175c44f847108de089401085bd0b0209cc10c82eb1699086610c83ca84e734845f981bb1949089650389d1043226f209ac237007a090428a85770a1621c432b800108ce2ec46888d7b1b7a36dc09a81f10c5215ac1da9231182a08946614241846e21c42bb803d08e2090413982d724620ed447782bd11ed0b5e1208273046e18e43a284e90aee00f423385d7113e11c423780210b7a160416b430fa8020dbc44d42d78a164dcc3e6917d242619dc69085cb0c5a478cb2f8b468043147c2bb85d7076a16e447797272a2a0084101855b065e50244a04273846e145412086010aee142c438803d08e209cc47783b50b7a1604b759372857b4dcc8c587cd244620b2139c7fd102620542c885670c39090611b85770a1600f4000847104822e245e788790c5223bc1da923116aa1cbc5bd4241846e000428a85770a1600f409a83b5246209046988e0f19ce30ac946935a8483119c22786050ad615dc1da85bd0b02000424c959f0562139c3c3878f22fa1d8caa38676826b11c409a422583960d649ad403d88ce18e411b85d7113e000401e828f1c0e0904112422f939a27b4512977914c50896000849f044a2ecc63e91911c6609ca112c51528da0b5c15e8333044a4ed43eb86cd020e065c1178191279235a215ec2bd144909ce28a8e7f1b71090623882370002119c01e8e070a2a090413988ef0532228a139c577051e0ed42de923104e62f8c5ab8c2d0562)) (q (ReplayFast.packedGroup 6 0x4f34015802300f202f40db95cd0c2619bc163880701c106de21994c90e2611441c0412980b21a0414e8683052e196c02981650aea095418281292cca55441b08311036e5894a188615046a046a188c29d294a0a5c32d8165092e10341fc80b504561c4c26e816506210e067478e7702de389205ac4df016a46ea188c0c7294a0754293831100ee4bdc740816f1c5104a6a5292c910e24f3425583810491016602981650492016409484ad294a210c257829705aa181c24b86710816103421dc52111025814a4d83a780f20152094c4ad294a210c257829705aa181c964811d00f201dc2944059895a529442184af052e0b54303841d06a6196c02981650b5615d4094887106da0d841d383652992031ca1884490baa19cc15084970816084401f821b03f2562c41d8527038e01940ec88fd01c60164077888904661c0439988750b2a438481782f12acd01660b28059032a10ea244ca79151629dcb078a868877031c35691f9109e08ccaed94ce866b175436941a782ca02da037c44b0d29014e14b806f00a619740b28683034e02bc05693ef04aa5c6ca8486711389069e0378165138a0a5c02992c90afa1a0414e868300de1974075866f066a095421d80a72e364d0c05180710d5e05942ad80b50406069c2f994f70ed910ee76e8472834b16f476e406f885e0a5a029c4af052e222c217816500a6538405780ad004a008c04589c5052e196c257867111ae1c92029c297085e12b42578165138a0a5c21786af0cde03ac1a18053052e01bc2168431000612244b68dfd1bee188c433406f80a615f4964865b014601bcb02852080df079c0d2876d0876110421f806f0be51db64b682150ed9222e094887127dd221e4e2849b067a12648c984af095a014c290406b883a0d4c035887f8932126c19e80532a7507160b491f1038921f6421811526021122303c2db0c0d21e6566960f157521b610f82a090d70dac19848699bfa335c59e960f15b1219e59e8a9b1562235456c470d8e1a34a222fc2f312fe117a430d2c92cc920f6313883c8c1718e430580210ca5217e869909502de3d1a42ed09721a5214e1e882f705fa110c2ea81a28d2b0b0430c841682e705cc79144078d2a3a22169c4b72c86428a0eac1d503ae01dc16942d58cb64f3420394af036e0b52428ce571d0605b474d484990923a6a10ac7ab0d5a085425b8fb7228a417c065912a9087176c2f485e30bda0f44ae648418c72519c22441718a8e49ca08ccec302e204621ded061225a45648a380cb1f710e063378381066e102c24b4381860a53242ba865b10820e041de8843022a01cc31f80292b16149a420c3050b72196c964832f023a573441680770c7e2102427d02702de3c2a424ce8302de38aa419c2ed05e2457239ad0a302de3d4a004c78d026e25240048982885f1e04964842e888f2124223441188920bd4208442f823a046c038952c85ab10bc48d42a385460ba439a82d48d1f18e4a52868f106511be237909090930f4441948438702532497b4841aeaa149a19cc3d1089108061008338907b188c6744773a2fa58c21cbc1e103ca077487b4195880a06541cb461783a21412288d32f0d2d04f630b813c88df408c7c290890196420a0a1c26d197d04f60a1846f027a3efa0b9c1731dfa05bc7e8417382e605b478942bb8576439417890d685770bcc17790d881470aec0518510880b051c2024511a19e05040a28fe287330bcc1cc877308bd090628889ba834b21440d28240907707ac0df405f896e017a41cc3d12d2a57a2223d4a5295e111a34dc2f30d3520ce08e811b279a04aa22fc2f308bd20b6a3681eb0af621b2408c1b50ad6083a3f5c62911a91fa66378c4b04d230ea3edc7450ced1f6637597668e0b1c1469147bd870a04a23dbc7531ead1ebe301962e8f47164c24247a18f0227123a9c75317911e7e6138dfb039633723cec1b519a51e3e6c78c6b1a862e943468d7c8f0f02b40579629004e009403a80730b2e563c2934781815a4d640574771804a008c26d811a8eaf01d405443338b361abc7ca83328ea702746af46eb8c561baa3a4c63320e1174e2c9823926be59b2297c7d70c064dd429785d2869b0ec42bb834c8e8b18b46634741a79e4edc9d38b988e734edc9ae8c8c8e5f17dc65086031c351c8e6638d9704d2373a390d3131a3d1c766d3960f197d1c6e0008dab0e1b4a8c7024705ac1e335a37fcbc52c1e2dda375c6210c5a3332326c64d1ab51b9626b95f08dc3539405b46d38bc6105a34bc5f70c8d13ee1e484fa8b9b53b427344fb8cb208ec30493ea89f352ac27e93b6889b08ec226438f8a1e01f21aac79505c71a2c85542cfa3424d3a0fad1c705c5073626c86550ac217dc311944f0b9e1f543e9924b0f161de427d84f90b62192432381dd059e0e3c1aa81490d2e1e8434d86eb03e607d413481cc854b18b411e82a52ad2173235fd1ff17911136083897082bf4b24162815e883f3b1c717844c84c31924130841e89b715ec35f43cf89b60f3c3db46cf9bce33446cf46cb8bca194a364c63310b51afe16086192b150336066875327b91ade2b1820a8d470b441b44687854a1f3233fc3c9281d19ae298920e8c9717dca46461d8c824aba11bc2370b7917c60a788b28bd718cc11e87b68b6b393c74845339d2220f473c40098a660022295d1f92191) (ReplayFast.packedGroup 6 0x19e27e93ce80cb019c0329248802f032c76e80168197003c00b89850a9217bc2a085bd29765c0c18281d90ff6032c20e80d1053a129c9b1832520ba550ca64871329ce046423740d1801e005ca5d828f095e15042a485bd0aa60db41c540cb8956005c2a0854910e24174b148194816b16640944095a94202da046c59b06da16f2035c1b90169005e06881b700d6005c772800f052a1264200865d2aca4d8c1a98707083a17a42ef844906ea0b6201fcf07206605bc810401780d606dc00780d104ba096404a828f052a005c00784e900da17cc3409363007e1abca1d896d0b020a8411a85a92ac900fe00784e900da17cc34081b126c6070c04682a10196012c11081ad095e126401f83750222102c24540cb854214ac065896d044612240b396f702de3d4c4ad8428819725b4093408d8d02003c126896d00960a843c882210222102cab281ad061a032a00bc215011a01ac0db800f01a20a3c14a84e9002e1a04341893506625b843e890a6802f4d8c35784af10d625b412696e103ee17c400b4215836e0922046c06b036e0254aa78249077a12ba035c00f052a49d40db800f01a2097412c828f052a13a40358681126a17cc0368249214e4fbcb7087d080d7003c2749363095a12bc24d843904921abc05693ef00d60234b5641d58f620bccb0840d1801e075406882150cba025414a86832876126a10dcacf2c1e2bfa10ac0d1012a003c147829503aa059424d885128761be425741b1862e126a05dc73521dd02562a785570a8e003c27480950d5e0cc499b95e500e202ec12c825d03620d0c278845d078906c62ac85570a8e0d1c0d8868107f6544a0d8c5590a9e155c257938d095902ee04a800f01760254357854f0aae0cc499b85472bca06dc0ea8215068601c43c6800f051e0a54274824b08ba252442e8fa103ca06c4126896d29ee52543c841b1930606c41698fe727d20aec1dd90ee842b01c42ac854f268622cc1be956483ab06dc4e240bb8a9e151c2ab95090ab20a3c14e838d017506deb82800e812b0254007855701a209642a78547051e0a542748681124e17cc03682488177255c1014095801e02540688259052a0974147886d0aae003c27481b703864d8c0b280bb12da049c12641c3880257aa0dbc21b054102ee0b2855726c614ac00784e90b5605c418294e7036e12c421c82a1043602ec2058337093d06de0b8830529ce16ac0b2852b0a8e003c4388365093e044c205804f0177071c3b0885f0276031c0f282a104224bd40d380bb0d59069e44482f105d21654870413b828a04ea0d2c43108650346007828f034d0256124800f051e153c2a38557012a05840799602819700fc1ba88fc80a7261415895892b2e259a007c0530522014c14d80cb09c613740e1800f0d5e15040298289053206943c084af03aa21c406841a58a9215042da80eb0349032e065829100a5060e0ef86f281970e0406540d190fe12b2065c05305aa003c206833d06221abc14c82870a7e032ca5294af12da12b4257824d0afa21fc3d584510306079c138821481970b54029865f001e50ec2c08345067a0c444a4898310ba188c068857d036e2a2406585af0306150c114953d2c8a47145e8462385aa003c18886af12da1f3c3548499110e1a54a36453f85aa014c32f840d001e0164a1d440d89360b52004c96d00110b56029829b05a90ef62cc8577066216f21a8c42d2d590b5616a853f00a6197c00786af06221e842578871061a2714a5294cb095a071403542d580a6003c18886af0f4212bc186888d03ab197c14389c5238a52940ea896d0779093616a8de6832b38a474c816f1d01049e295885f0176065435640d19bfa2cec59e8a852c722a6a065c57d08a2060c1368645156e5d9c55a400f80a6032c0688311053615f414c829110be14ac007845103062a241368561070e2ada068c40d00a60a6c18894a5049252bcb08896d00a60a4414c80c310be14ac1a9836d06ea07940688607263209340c8903921c60d440934607804a00a499f80bc8197032c1c0c29b00a509366f38645049a199c3e6917d27560e04672413b82760524819457d8afa189c3168b408afb2b1c3108aca8a87060c228826d156e2aa427c8ab488a32a345658ac90f4629da21dc4410be510ce183871886c3166c2ad83610b790e061368c9483072a745a08a870f462cfa065c053052210cc1c040bb909e02ec065908502de3cda0c0c18108763e340c1902a887705fc0be8f6c886712bc438849a881b0c4405b4381862209221a0d4b71d210c5eaa784ae86230a2402942d5965a2cbc1898b30836306c4851423589120d641a0856f090a54f4b7241b7953e29d455096351539030e0619359018105b608e80b6801f003c5584129a85216f207ac2e905e23b4a070c54303ca22fc0f0816d20f502ee7c3816f1de102d645e8b2c80b316642cd84ae80a7014c0d3805900e2047408a83d501ea02d414b8615017646ec39240bb80b201c408e8297016a04541ea94a5095e12b416a86070e4902d602c8071022a03d408e83d5294a01d414b85750c2a1e64b1284ab095e52bc31e91bb10f9016602c8053034d0166029816504920594029829700b20a74340812901c21a0c32d84970ce2102c20683f9112e10ec8dd80bb016a03d4a54831706e21412070c65b294a15f4964811b023a))) (q (q (ReplayFast.packedGroup 6 0x574c324804703ba0e540a440b1816237fc0588a5501a602c46fe85f71ab215b4591818b1a4619943e691a12706335a121cdfd0bee090c96a40b181a602c452c881914ae28642fb944f0faa1e2c1788a5b09a21294adf8a2685e3295c2fb82e9acc627d2130c5f7289e1f4c3bc86550b06098443d42358b0a08d2172c585264a598c65442dd997651fc66a420badea2b4a0e3d38319b905260a4869a8163034c26880b11aba380c2b181c7094612847038d89295a082c3f141c79c062c9c2688dd105ba381ca5687e30de2071c0fe42dd894a362414e829b19b630946938121047a02cc0aa96c88577528408a40b189a2034c24e85610162128c25082d905760b741c3918b1a490b760b282d51a52578484f42d9964a0c4c59442bb851e0aea16acd5f0712362a15dc29920ba0aec81d80b70c320b4e1e280ae85774d8c15d40b18ac2134405884a5053605941558b2515c62bcc2fb830b0712513c875909f0faa05bca6e42ab85560a7408a94a10577030c4b642ab89d204541fc82aa8163086c7028b291ba617dca2787cd0fae1b44366810f29420aec0a9896d19ba02c49de8121109e0622087cb29022a374c594922119ba0484ac4810e857704143a98178855700dc32e868104b217ca069c49d01a60aac52a42b78c5a2c8c691964b1b090aae48b8e0119ae062c111824d8c6e5b0a111cdf71646348c909918f2705034e24e8917093a034c8368222846b19f4116c7df0d16515a111ca5b04362962069c49d20da034a0eaccdb1bf24dfc61241c79aba2f1cad396fc81a7127426884b30446528430783dd038e059411684d10c8612d44b6961103aa1ec49de83750542034c11087370ca610140c18637084611820e3c49d09a2088c1ee84b520ba12cca5081c7045b2ca40efc21b164d071e321896d2c2207543d886af06ea0a64069828f0c0e101442f883b2632077c0e3873708c1088e24e87590bc65b0a10dd4570f9a45f48f996530e89085605b93bd12d907de7da90ec83eb2b44b078abe83c3515c3e6917d23e6487c1f641c3824e01720dcc585243e19dc3158ac0836f4094784816f206d06c658a8cd716762c2caec8ad8835b2b7caec8aca834f2adc5a0826d15950696575838915f50656a2786010bee28f20c3c6211491045605b93bd0229051ea2b8a1e82832bf41c48aec826b1774365412995fa2c6454f8ac90c622ce207acaef01ea2c42093d3bd02060fca08ac96d020704c4a68813281eb2cdcb7d8b4281d345dc0fa40d98606214a055c621107902664bb82aa80cb183c1164063856e379a01bc0371dc5014e1d484b3099900de02980651dce00dc03180d909ba014c26f85210a9215042de957f00a6152426f84dd0a4215042de970300ee0a548e0854900a6137c26e85210a8216f4b818073002e0a54a5294c901320a443898993134a263cb1e8996806f0364031810300a6005c2a485410b7a531cabf97031cba5d1c07480ab00e601dc75280f520ba03acba18037051e4d8c2a485410b7a014cb81807329920264468871302220b7204cc36d2a3100de4c28037294a0a5c08a829913a6008c05e8713246e101a031c09901b2014c03185e10bce0c1c0d29731249203ac039935510c20db482e87c48207014c76e409980a6018c18392490bde1fec06c81a50aa25cc482e8103052e03ac14c95570131018e06c8053002e152426e854109be14842de80eb0a92150402984df09ba14842de970303d610d403140d981b2130c77340d980a65cc2035c62f2e6d014e77197230042014c0a78401024e01aa010c46b004101ae183848280a75cbcb9180d9098e050428f80210a92154c2f7854104be0004a5d805300d611ec09a8227052e0a249a6833f09d901ae263849880a700042f0972301b2131c0a0851f0042014c2a485e70a824174094847b026a03ac9a6806a82530c0c263898505621ba48d3849f02523b1ca8c4141ae46008426e84df1c7207ac0a040d9ae46051c06c4141828221ca0a3c54909ba150426f81eb0b7a38e2094c5e10bce120c4ac814d0f89036618385490a8216f407480d9296604a4010848302830f7402986430bc217b42f785d9110a3954764971d0f9104a6b8a972300a6137c27084b508d61304b2a8ea5130a00dc7498ec51ca205042774127ae46130477340d99d9a3a3406c8e88822f0c2c1b440f581ea2612074c1171d3e078475040ab824e3b04747406b830e1f12031c98505623a14b8f89bc80a7014cb91814f00d60c0c03180210155014e029812901d601aa055c48308023b8a035cee72e46018c01097230156051c4c282b10aa215041a5814f060e018c2a494a10906100429980e90d8212c42de9723000e1b0403185532e2a169c66b819500d60644743406b80d63b620cac4df1bae30a46c68b2d05ca382a0a3d723029e0c1c031814702cf00842414147828e5c8c031811126d625e20a3d72300c6261415894af279a59444b393bd0d8102ae0558129a0ba24da055d72300c604a4305906d015612644b94129ae46018c25586af0d8102aeb9180630a9215049de86c10b7a5c6c9fe80ab139e008c03594f90e25014e1a080530b69049e0a481471d15045e74f8eb280c73b9c2f085d91dc61304329401f803e018c08b411995f6086c55e40cb834e032a068c0272a49032e07781811112079409d803725e9) (ReplayFast.packedGroup 6 0x2c424e410f85d6295a058c0b1021e002452d837d0d0904560a08a58816302c42058115021f0024087837d14b105060c38a5502821f7c8f9410f8012296400480b120da102c0878a5b0436062c2858345042e4e2c30189e282831a2c52b91811431040e9d3814681a7296c52c82f114a9002624e800901a6128c26840d381a61342070cb1315862c8459182611649034e058800901a60e340b284a5264e10241fb840b020603841cd80b6820718ec2cf91bb0a0a0a7498d40e1871a102c01b81650cba1a0c05b872508e5034e14d8008805b37f40698cd88013134482e80b101c2002410a849c80131274070905d0162102c08184a1053200b48eb80b7277a02b4057802300e2595c0968008820712cc15880b681c3417407080b10206069c24e8037081621444c180b7015e252403a807303be1284434848911ea16b40d28141045215fc294953d1542168caf241df9652077c43441a7893a102c08ac10f052d040e07080b120ba045424e840b051e252442e82990316069cb6d81031511045624e906d1652077c0c540e189a2127405880e1022a059410ac40b05420aac10a42b18b364ef4b1483fd1019045608a849c8557009c05680b683ab046c08e802b03a9045607080b105560ac408a84a11c0e0a6416e802d8a1a141c31f82c505ea00b4b8642dd9b122f1c6128cdb23c237e208ac40907ee102c259831305ba0452189c0370cbe15cc283808d1c5e1904b5685f30ab2091437342b1855602c407082b10a1641b428a8e071bbe0a3c33d87e31cbe2f1c64791851be50b7690494628557038416e906d09420c4c14782ab09f232ec081878285575b741554313894249e41898e0485bb02c4205905d02290aae5e287af19190856a06923081c302c4070849d042a102c0fe810f20da381c15585851bfd0aae6e88d270a46323a10ac4d120ba00dc32f840907ee102c08a8215050a10ea070c0e109a1090e1218d5883ab01e416140e181c202c424e840b081200dc0b2821510a202dc08a8441287e04b403880ae821f4da42f2805704bd038605880e109a1011e66c88db198e011c16e40e1893a062c0708d5f19660a3cb31860318ad038620582b1051e4e9c3ea8747104603842508c651b16251c65d40e18436043a058c2ab14b20aac4d082ab14320aac07080b103aa0a6c1ddca570bee28244e0826f13e907562b684d1094a1454285947705364dbc14e81d50faa492c25d8a53148627d4086818513a50aae15583bb164d0e56ad78d2685570e5407080b109a212742529477053605941558ae2873702bc03a807301690e56070829b0776038414e839b09a20e5454a8b250bee19ac56943bb81c202c4268849d28ee0a6c0b284a505550e6e1c680e0872b1294579438d893a0e2e30789148623562409340e189a2038452c80b101c21274188837c8703296c52b85f7144e52ac3ef868b25aa28621beca5b068a0e1c52b43458ade15b44dc4311a0da0c44836834514b10da6398921314550d1628a8a1d0a160a3c14c89d314b6164c41287df0d16075685586650c062792070c0e103aa02c426884a1068a2ca4593834b964a0d1e27c8af2868b134493c84a1068a0d1c70186211aba36242c8830b178e15c48ca8d272dfa07bc33d87e31816570c6f985071bf10d1e1a384f90e821f348be878319750d1e6ad8347246215cc6c38591178a37c426b90ab0faa596c14c8d24868f15b46c385910616308c5e281ef068e4bcc2df85c123050d1e3ea87cd1c6e45f42e3867a868b134493c84a11c0a381c189c5f71b16357c2b6830b0cca1f543e691a117920d14613829906250d160f78c0b2b865af218dc4532b6204140b940e181c21272105c4f9070e29f42b88ae082071f7c345873881c3075405880e102ca134425988ff09a2040c0fe831b04162c9218dc4b30b360c6c9de80ad2c52203404586ed07150c6e18d8155170634942b7838686371d0478b9099213e1f34190917d23424f8c67a41039c0e040c3e691a117920c4e694935b19b9040e8558103177e15c46b441038cca42ac2fb8e1281c30c4c59380b103aa0c6c82e828f0626134425983530b5612d41a4946d068a4ef408187810f1a03bcb5689dd11124f6409e80e10dda0bbc37a839a868b35747018df319b6323c5e3809d1e510c4e26884b303aa02c418d828f2526157418986eb070e1574646938926e90c4e3978312863700dc32f84d10966166c2b985070c32526c278808d0a2e0c6c0b483490ab50c6e30c865f27da08fc0de861d12090c4e949855d0cca1f5472f8bc91bea39fc64841d583aa18e4b61849c83ab127405881d506350c462598313052d04a60948b4283ab02c4188850b0532381c61881d486230c4424e4341904a484c2c98a98867f5bec6ed87b91c210c966a18d511ada32dc6b48d49082a1d9c855431181620c4418dc29709a20c4c259431782260542189c59b00ca147408988df02e20a8439e80b921be089a188c0b10a161454147829928da595c1888d5f1966355460091b121550c4618883170f9a45f418943178c2242ac6434313a42620942c98c1e862315b432a890d1bf637d46488bc9184e1e7c0da92592156163c0f790f906364832181c7051c01077652b831314b505262fb8ca92cc634a2069cd250d0e515a023c5f7289e1f4c3bc87d50f161584b22887b06ce)) (q (ReplayFast.packedGroup 6 0x51c0d2408f87c2023c5218a550fe2040a1f0c08f14b5058e0ee8a54811f023c0b182d91645058e047800907c212741c296c315c62c8c31b856d102d023e00484c30576556c91087f7011e058c079803885770aec17c43f781ba4b921f6cdd31652337409081c32ab648843a98f0887c30f8400443e39b3a378458d8ccf1a365b5c923938287c3130c6e98b2919ba048483192210387049c0e194a1036d00de01b942e838b00dc0e2422b806e08aa1b0c03706c10f7e01b882c87b700dc97b425b806e096a198c03706610a2e01b828a878b00dc21343bd806e57921cdc03728810a0601b8280871b00dcad14005806e0012034c03700d1024601b8090870f00dc4574363806e1fba1afc037113d0d2e01b9522868b00dcaa74317806e2192174c03706c50b9601b950a859f00dca1f427d806e50ea120c0372555080601b91be83ff00dc42b41fb806e156a0f1c0370be5077e85490f500724b949b195f8825700dc32f863920e61ecc0c584ff0482156c09581fb03fe08020c5d1ed2569061e18b88ee830b199496787cd059e2fba058d2d5289a17dc5594009801212340588a59146a061452c84d10946290c14d8a092bb227d20c2c185091a28d45048a5b0c022e544fa418594b6123451a8601030a289c2c8818714ae52ac3ef868b25e627020c3c9f5091a28d43009663235e062c3f196810a16492c4e991b314a506162688a5b091a28d4300818505d229520c2c4a1026b21c425940b1830e02c400484d1026a2c9c1ca84a31ba212946c48d27164e0a7461281e319b504d6268827d026a0594251848d05ca0c0c0c28ca903be3362181cd351649061639d818485cb1c8c68a41858c0257646928d2326da1584986413584fa134425184a526de0a7439d8185158632a466b813517d506160c28ad32bb22c4a0c2c1851b9a306409a8d14830b04341e495d91a46312c67f8bf70ac206143648d2109ae142468f427d89a212345818d0902aa12342528d750946365c6848b03053a303c65f81e3816607cc1414187853602c20bac4150ed61ee209ac561111d02c609a818703fa05d40048187016204d473e8d891c061884b1887e10e1612347018da90bf6336c1479671191d06ee3c1921319de52b470b4135816218e4321818702ea1074004848d096a4df41ed8da912ba25845938c8f1b12041c3048135072a349c11d934704fa592c394818d031e17243af870b06be0fac417861b03c61dd209acd890b22323c6d4865f19b646bc3f0870b178e08e430d81b528ce04d40058df2830f061c0ba81bb05ca0d2a17acb251a6a2c0a172ce7d0161086e1818dfc8377061c0ba80b1001206ec26841db8cce1f348be878303b6335a0ddc48d0942086cb40855f034e06ec17293c72db10b9660f8507070e159c60e41bba4261f7c34592f316a206ec5bb421b8abe086c17285610b0a515c99287cd2c263492172cdfd09f2361216ec2dd060600b210dc18b2cc6513c3e6917d03b752b466c41a79b4e3364316821a830f05d4058800924f212349be83db030e076c0d396810a162ab45698a950fd62c820edc1db056f5a0415041db821a076c30082dd056e335a16ec56105c9076e6d28c6f128e32fa0c3d37d091a061c0d385152d02142ca3683912cae2b0c5818aad15022c7c54a8b210c5a06d492c81cb0ba60f7c87d41a796462b0c46c8b02830f0f6c9be848d030e062c28a96810a16069c0ed87d30f9a1c2c8be82dd26e219ec3148cd485bb36046328cbb1742135c0da83e324b1069e6ba8c0f1b4632fc8f08ba8830f05043e6917d243e47cc9098cbf187633542e5810710c614243ce8b7682eb381c004848d02ea061c6d58e05034e3804a2787d30e160b7417a8c9085bb36ac147870c834f00240ba8e05091a36ac0d38c9105ba0c4e3e9870b05eb59cc66e42dd891a061c158d2f31791069e5949681184e12346d58bc90ade223cb80417581620024246937d0c7205d42b085671c0214546fa41759b5632440838601165225a44b2864326ea1f543e987cd1cbe1c2c8d09467026a194c0d3860d1a5237d4af0882f270605d427381452dc6063c93741a79922197c0058df51cfe2f22058c0090162069a155c55f05562c8c5928b030e9e2c4a155c2151bfa3694b158dcc842b157c3ec41a7891a069c10a8da91ba22c9c70183c908a60aac6ff9681184a164c3348cda855752b4b1687e0842b12342af87d9042a373c6e69681176a58e460c4215891a157c315821504364cbc3e5421b978a4e249da42158abe58bc5d441df88a60f820d3ce0709a212cc24681871b56374c59481a710e238020d3ce05289e1f4c3b4936d19b9061e2fb86011b8502c600484d1096621c400480b1030e069c7038dd11bfe323c5938d270b0a148a0d3d3690c3e381c6ff8b271a4e16148ca8bc6830f49e4246828f0316381c6d48dd1191e336c2c283c90c1208e48d793870fc237e43a485091be502c6004848d030e069c0588e01191637345918d230a4614dc29687c2834f4e049b4861f034a069c1118cd6834f08b48f941a59b56374c66e95d91a51061e004848d0316051e14780b18ac202c42c281410f9a45f4b2987da8283513ca26860118dd02c66d58c911ba63374b5d937504721b243e995e309ae37ec2848df480131274004814101620eec52c40b1922e02c20a0c29b0163) (ReplayFast.packedGroup 6 0x12442478cf51706312c692809d020e1a343108d1f0c261e1c05984c32462141c5fb8d210cf607bc26c87e3107e5a4467f411d9a1231bc5d48d451b4e055411d8621035214946ba9675181d046e6948dab2bc22f243a981f124aa1c22081c2910059036690495792b1d02ce059802902363c02059d58b03aa3c0202dc02d0922123c02d8291016605940008671052a19bc07580b7023a046c01580292b1e56ea02dc05b052202ce52d800114ae295450494ad0fbe463414a89e328b2270202dc0010922123c14881650166016c5718d5b1ab233d4310960f0205016e05984d10002086c06c805b0c42583c56181038b0a46545bb405b8b0a158c0008b2500b6373c5e284a1232a07c46c385c727ed03660008d251a1252b43f187e10e8e1de43e58b831a2a47fc2508cfe816700046b8800106e6134406c85631b5634a432c95e1016612845e482d51b1607c473891fd0b0e0c2c8d240d980023812059c6591ba6114c73a844d0e11016e15a8bc4805b00b400480470206016c05984c3245e178c2ea83b107521664a3b83b72662197414e92cd01b20fcc9b18133004600a4015917b093a105c1628573040607ea06cc9ad134e265c4cf899b133226544c8865509b216340f9856d06161f7410440b380b6040c023802d0012130c0a380b309860a749988a570256274a059c4c32662197431a9473016603641d7818b0f65051e14e9331028e052496683f3135a269c4ca89a91356115c4c84149a6624b2c17c89ad134e26544d4899f04c226aa0a3d47326de4b341f989ad1352265c4c882931325036626a80d9093904ae5298a5513ea115c52c410382ca016e14d802c808f016c0238009098600b414e812b077251dc14d83b1015e2c9c0b292cd020504ae261829d259a4cc414d8165164e0fcc9b1812b067a02da095c49d09aa0fcc9b180d90262175441c40d9a6c604c409680d9260502ce45281312cee002ca58405b808e0024261802d053a4b3402d80b3077251dc14d83b1015e04ac59285f715e62b8c56981418cd62a52095c165020702541f940b389860a749668103091a0ebc19e933105360594059863d0dc20f5a059d331012a02ca081c4c3053a4cc424e84d5259a0a6c0b281030c7a490491282f72569040e09880b387e6038202dc02d26de0ab2023c009098600b4998829d0536011c6fc8cdb1a4e2c9c61295af2cd1011e016800909860a6c0b292cb28e60e7c1d4933105760382016c02d14b200b4004804709860e7c1d9833d164e43d47ac816f03bd011e081804700b600b40048385164e35746c4830b1c0618840fe835d01665bf2081c103008e016c0168009070a0ea424e8ecb1aba37fc2b196ab0f4e45f40dd4119920e3a5a023c009020641b426193770c72111c24e839f07660cbc1d783b106760cf40234103801200b46e88b270986336c090905d0386123419e805d29ca06da02dc02d1c0d015e98587f6805b015c004802d07620ea402d849d20da0e0202dc057001200b41d8849d0752130c836905d0256016c081817b26c60be427c8118820741741d4828f02f6529417c834680b741b41ee841d07620ea42d584b51ab6361c592856d020634940aa853127ee41d485081f103e6063c02d87770462422a081c3a91b0e0ec46ad828f19b2040c646412b876238146af8b290bee15b40958d290cca1f348d081c682570ea46c583b11abe0c2c2b68385051e324430887d50e8e1d4c194405780ae002401683b1093a0ec4095837c812f23049048165012e0a3401b412b87620ea41dc84c320ba04ac1f681410e2e164427c8dcf164a32342918d2482830edc1dc84e901d602dc1fc811304b20e3c320884903c504ae2dc85bb0cbe0a1c1e2803722f604cc1f98b2904162c92058cabf16022c243188a92811f29345208a032bb2284a02bc009005a0ec4261849d070a0ea41d8850b00ae023c285821700ae0ec41d4838501620c24945917b026641741f98b1315e61a8c59041038c2213f49b840b18bae00dc1438296811f374c6c58c911abe37ec18586110b1a0b44948405787720ec40c39369294217942f1825f00ae1d62016c0090986023c016848d073e0cbc19d833d0162040c52a8a5b144e295c0ca86210ee61f32081c0090986023c016848d065e0cec19e80b1020604ac2af81da825738046488e051b560c4c0a04103873e157c1c281030abe0a3c16e82f4820738046c585610b0e520ca2740b1870a4ddc0588a5514b615840a097750fa902c61d983af26ee1a3c1cf8047816e04ac0b2402d893a00b4047906d02c500b624e8009011e41b4081802d028e090c261804715e62b8c05886b70fa9051e081808f20da090c01681030012130c047906d008e2c94561828f2c1e0522023c4d5028e0be49b180d9121e02da016c0090986023c83683d107ba040c25a802d04860d4c20e80472d4e33644a38c8c805b023c1a98009098641b408184b5051e086c1e883dd083a00b40a4960f008f011c6594103820612720a3c3f7254e1fda081c08f00120e146af8e01020641b470241038bee0d9c96a8dfb0faa3b2c3a386bf1b15023e00484c3011e12341cf8103055605d45918da51b9a36140a38cd682eb0e142b085852b3216c20a3c59107921954aec91af02ea348c3f08df7051e142464587491bdd040e6d58dd302064b4470241039c02)))) (q (q (q (ReplayFast.packedGroup 6 0x28ea043c5990cba185496482950aea078c44b80870455034e96492d305220a540698cf5172606cc6aa40d388c611d424792d32592034c14882952a5e038416987b7089e11d424792d32592034c14882952a5e03d416996d3081e2f1207acd231ab22f0c64586631bdd03860038dfd19ae348c5e18c8b049e37ba069d52f08c6034c0038a5481a711d452b8a5b25a654bc2278a5527ae2942060c63926d211c447740b59fca3d8c0bf8fd4815700b400d8463089e023c330849d2d021bec2cb80c10bee02ac323932f016903060d38e04816b17dc66e8dfb184e46cc3ca868b056102c60b290a901275784694407b82e2089a02bc4c10059006e047802d0036024c03d84c10536015c0588215164502c65888e01163650645a0407b8126006c01684c1011e123420080b500f6417433080b1165102d614d934d0cc2034c3fb93bd0071024e049801b005a1304047934d02ca02d417c830300b502d633080f506b2001c0d84093803600b4260808f091a100404981650cc202c60bd8114812705949a682f9165201ee99880e0803700b4047807b0036024c330849d0dd61bec2c0828f07ea582202bc9510532015a049c29b16520a644a884c100ad006e01684c100f6023c246828900360304375844f164a17dc288401b85362ca414d81270036296a03dc02d098e1304047866100f612342008165016a040c0498147245e4cc42f280b10ff60a5a0a3cb4115de2b7c2fb856d2bc20612049d34d07e60a8499880b100e6024a081c29d165203d60b280c1a69a0be205ac44f269a19d415086eb2462157405a8b250bee523a05ac16505f101ee047802d0982131c05a807b01820d6499880b08183130407a895100af4d3402b4093818202f4013809305c103d614e8102816b19d415086612d02127202bc05705f102c618380b4811f00b4235934d01ea023c23a80b1028e001c6d58561000e113c32a86012d7605bc58d89af0c660a3c55b810704720fac3b1852e82df113c14794af14b65aec300816f1906041cb19937482df18cc0908c91020e390442d4147816203d4016846b000e3372058c02d08d603d423a844f016223646cb8147160502c665f8601289e1f348be80b0828f1614b3185c30cd103d601e802d011e0a6c23a846b19ae0a647008da51b9a113c1e48c211646164c33440b1aca6331a047c03d005a1304058933108ea11ac04780f5007a00b423584c101624cc423a816f07c605d401684c108d6144c0a388cc82eb06b45884147a6620a849a68637028d05be235934d266218dc1508513119a051c11681b8828f168c17c87f72b52088405c88450a0903d6330803d005a02c423a846b036200b4235934d09824cc431b847f08fa0a8428988cd01ea05941f940f58b46088442c80b90a0a211401595a927f60172058c03d005a11d423584c1269a02c400381650cc20be40d840b1807a00b423a846b011e02c466b82231c0102c611a8102811f023c0f089fd141e291caec8a3a807b142c01e4069a7520a2a01ec02d098255ac23f847d08ea11ac26385d706921454328864f00d20e6c0b7828905320a3c142836f072209049578665078e1dbcb7687d5249602c401e93f907e6051a058c36f072219943e6917d0fa6195407a80b1198a31f46dc87491b3902c60ba80b115e103d61b783910cca1f348be87d5249619840bb80f5045e0c9419f878e82ef0d040bac31100ba0da20b7c02d098255ac15b802d08ea198424e414999b6380c1348d26828f2bcc58987b91641047e2b685671aa9040e6d58cdd1792260469440958002295a02dc71d1a1100b6016848f0206016c5048a35023e0004016405b805a040c248848f012a00b402d8103007e123c0a38b03060651dc589850b28e614545908af3163e1ee43028569057217320a3c02d00b6040c01f816f029200fca3b8165091e000439181550cb2123c14a814708a61fa473a844c828f32340a38bc4829300b402d810302ca00fc2488575029205bca3b8d15052a0004625810d19523494083860904da1c3c18d416fa8ee123c6848d97052a00046378cbf1b4e189c9c181210e521c549d14163820a02da0a4c5992c5100fe01f8a09091e28d4000811fad8a295a01fc491091e00fc04accf51a8a0004326403f807e123c5818001060500fe2478491007e02540aa8295023e09a43f48b77028f02740f89254823f00040aa8c8d19b2041c9c1872d0d9a5b9c0bc4095997e00046d38627052a1fa49a387290e2a4e8c08f81211b2e128c31e92cb088a134499896ae807f348c68482951896041c0008d250bf632a4086826d007e33fc5c191e723fd00fe6548165094a4b2c0938d15012a0484229803e825709a44fe411d986e09a462e411b959a2aec1348aea81670004543405b805a016c08180b31412296c2488a190aea0a5400089e314ae27040d48621144e23541d49696816702cc247849115c62a042b8809d15a607c458181650aea0a540008aad020e182411d868d11e62c7c0d786132bde1e1c0ea80b68167123c248811b0aea1244247829500020474059812b18ae356c11d86212c96235469d9675180104ae0aa812b020e4d1c39686cd02f2027437f412b82aa16ac45a8b65116232348cc809d0ae207c40bb86210e56063c0c691950e8e1bc429a8593065608348c482b3263902ce00082950aea) (ReplayFast.packedGroup 6 0x44824814d02ce14ea008c035228a01441ee8129001600340088481083a017a008c035228a0bfc8a3804d00a20f74094800b001a01244398727226a3fe404080112232474ca9483190fea0b0c2848944810303b404186bb0d8a057202fc0830d8d0126076812900161074024812480a30144026c0cf01920132028d147006a4514028800d1d7a017c03fd3fb00461d5c1b1405f806a4514028840102a6002c02f40498d72012202fc52b1339014600589211ff1013608b8f4080931b5c8e84035806a002c4d04035a292113c0069147009214ac00b9467006901268a3914900160034024908d13664d8c824801701d6450c02f841d084244f402680f707f24eba026d36320921abc7d491490016003425b82f300be1f4420e84ad095618d41a98317019a0c643c04049a28e00343c98101002e00d60bb860f0069007e12c81e28023098c09c93e0801b451c048800d20920134227802c801b451c006914309864522006c049228a0bcc03f8fa9001a43240059147096a00b4028801f227a0f74210801129ad0126024914680ff451c02580490059003686480d7228e04e400584b51d763adc7fc80e5001a3d0403f819929e21b5c36c86dd0d4e1ae492d86b10e7e533ca758109079218cc11c87b50c121a7434f87a90eb602047d4804b005a113c1f382ef0642029436f839d0aca573a040c0a110de545c040831d064638dc04f400da28e0034048d145009313048a4400d9ff2432406b800b228e113c17986af005a3ea4028913d06ae0032015c6a11399002e005905d0dc5002e8a4800b00564d8c4a4879300fd00ae0158033a0ba4232015c12b005610fc89e8441083a05fc7d480bf023205fc7d4914505da012475e8105228e00cc0c984b7012223c2019d14505da451c073810502523af422d803301230f940489142817f44d40ec81830a3606840e982210a025272019c0d700665cf2048c36d09860bf4048402b8266002e0959145025200ac01180e301e203e44a4908d02fe3ea4062800b06ee0db41ba9143227a12dc02480bf02623fe48a28ebd00f201c405e8221043e060c9d283dd10960f9205fd14505e60d4c0788ff901c600ac75e841d0882128422d82cf19a20f741f28de707321834164400b81f242340bf8fa901e225247fc80fd01f6038c011802b025645140268ebd017e01d403880dd228612dc1798131083a110422d914707ba0f9401682c700161b3a095c7cf2291031606280d7017e0db48a14129827204fc8248119a6c63fe208bc6af1f51025e11483c0807b168490881fb03d20742004c117003a04a401e846b1432000424e811900120ee40a88097015e53944a041198752132208bc03d08d604ac09a84a102521474285851528ee11ac2eb838509865d8493c813d10820b34941803703da045c08c8dfb1c0e37d46c5858d0ada1b9208cc15b1b0204646c1415b861616441ad874d24a247bc29e87551bd9045e6d18dab1aea18a408b4151807a11ac28e863926d2147c47281290a1621040a8959b05bd04f609a84c3007a147c472846b0a3a0ee42dc85bb003a145409482cb0bae052c1c696172c0628d209ac03d08d605e2094c6392d8500f600e891128ee14543ff896b0a16253c4a988551251007639d83b1003a18e43278134803b00f409483b12a8a00740044135826a1342094c03d0a3e147423f88590ca2175c0c5846b0e76142caa2813d0df621c42ce84b32cfa006c3fb8128827b1cec01e851f0a3a11fc42c846b076248ec259891f00a2579a034c04d12d900f61d8803d091a0d241a6403daa8a190c01e873b07620024268801f10160ec40258877009a04f491d83190b5612d4259897d083a05ba01ec5150e22142c2eb844f08d6193c328835f098248bc20f80692d0200f2034c06900b900f6aa292790a2a142c4e98173007a056c40188150ffa20842e8890082e728045398a4b146218c4533416f82e6117c157415b903a200c40a881310021ff42ff816e801300242694085810a039436b86d90d4e1ae436186b129de1eb40ad8109280e18cc27d41a5894605e20c7d40116a1063600790a883170b3c93441878ca617d48fb418588d6001a0bcc02d0999011e260804682ef0a2c0bac6350fd905c61678132828f001c9b7412b805a134a093c02d0995040e11d81f12e1103d6316961a81c318e430783d103c5009ea9792e709220ec437d86130e22567c2cb95270602009c2938073015100fe000829b01ea051c093817101c200fc081829526264b2409540e181a6001c0708dfc820705c40ba8353024e040c31d80f50536000432d803f052a4c4c095861509a613541ed82a882eb040c0b89475144d05c607a8a55138202540a38a43053a274c1148147000e293c22a9144828f040c99884a325960a744e980f5053600045048a5714aa289c4d089f5149e09a40a38563242a1e94adf41038206294a0b7c4d90c5e19fc3dc4147946a4b2450c40f5820603d4529952f0aea166432d863b26620a7404382550a1e12ac1b083650c2d03d60008103024e03d414a8507025704ac4f589c92c7a2982095c12b13f209a451b412b825609a44ec963d136904ae4ef963d1379049e14d8a08822b07cc31781cb0ded040e14a829b053a274c504809513ea099413689e2810f0a6c31e92cb07a2021a07aca6513f609a451c40e18256)) (q (ReplayFast.packedGroup 6 0xd1401280a90e4a53cca9284ad06f5010e160857b0c32526c021806f860a0e8c0314043858215ecafb86af232606f412580110c32526c913830d07ba01bc03a82e7060e0bec28c933701460decab0807f0f1a010c00b89d30016060c352827280df0b042bd95f7232606f400886192936489c03180a700de01a400c864f050100662bd95f70d5e0c3401d942106a20cca008c0fd092615ec30c82c1293603fc18283a300c6044c008865f052d00468c983050af61864160949b0746018c08981e702d20afc0a5833d0802124c913830d07be0ba40089507052e0a241f989a1030602ec7ac883321ea418c00c90a882130c3432e85a507bd03fe16091930af61864a4d95f701fe097402a40ff80e2044c3b880a881fb15ec30c82c129360c341a792390e86037c05483052e4e0094294847b2bba044c20940f58dba0672078c63907a20fbc18b94a481df5214979407f83ae522403f40e781de039c52c82f101f9039e0788a5b01de296407a8657144e0c2c2c380e70ac6480498a8a510faa1d1c3c583290b6e270410295c30a12294a07ac0f5146903f60788a5a81eb03c452d906d01de289c073856301ea292c40f92ba81eb289c07380f5148503e62848a6281eb4aec46e87e281e303c407a80f780620e2a07aca57144e039c07a85872d9503d60778a5881e303bc18c849d144e039c8b6829d13a64b3496089a081df00fc0008a57144e161c07383cd0fc652ac52d40eba63e475c19c40e78712289a072c085099d038e5218a570bee199c3e691a101c627dc9ad89c281c71f4c3bc85f7235902e61ea824703c5020e063802c80f7020c1d680b90e7a437c03d40dd8c7a48bc06bc295001d033e3f194ac819b41b425540cb954a583c55140c781a64f32060c0dd078902fe00d84d280b732fc05a8da9175215bc05f8d0900b636ac19680c0816b02d4062ca35018a0a5463740c5817e3424581816502aa050c84a40c1853a303a05fc299181e0a6c6d58291051e36a46378ba90c0615bc07a8cbe816b00046d3405b84f236a465f805b172a0c9c2ff85151b41027e05a809f01570a6c52d409f815602fc0608621013e17ec22786470f821efc345917d262a2864b4096d913a502fe05f8a58818311ac05f80ab0c42027c2fd8463089e191c52c8a550f821a2c0ca40bf852202d605596c7013d02ae2358a56814b00fc52d40a1944600fc512409f88c628d200ac2db0029012eb40808d084900be025802e80af012c02b4097809605e2048c04b024d011e0258046811f012c0d2408d809602aa043c04b0181006e025801a805b012c01640858096023a037c04b00dd001602580048107012c4774081809623a203fc04b11ad01f602588c880d3012c2254063809601f2030c565012d017e2c381cc8097012c41b4003800612b202cd173271e45a2028c2130015012e4be804b00d100be07f802f02c100f6868904b02fa424a00ac63f0b424844aeb81e9002a11b402883a506920de200ac307242207a431f85a12bae00f4b44814d00fa00541bd80b9108d005601e9689029a016422c863f0b42575c183921103d201f41d68015272a1e6c30c803280b3168490881e9007a5a240a6865100b200543cd803280b30de42aa834a807b0f4401e802108b100f621583d10bb6168401e837926f6151402c403d9f1e0f442ed803d266a16ec02cd2d700c100f62f492110b4256ec407830d0af60e0c0fd821d00790146183921103d218fc2d095d708d63b2c971846d272a0e9403e837906f60a9c2a280b9108e50142ed84f0809f5acc333404983e2140c13d403b8af65642001c003092600ec0008041007e012452b8a5514b652b43f1878b28b62862020c001002d00ee01d84af053a021a01dc05905220f4430a803b087a0d941b882950aea196c918822a8077129c001829107a2185432d803b03c60384100844100b215d42d5849307ba196c14a8017077a02343ae876105420d8406380ef030208440fc80cb03ca04ec119883b08161c0435a86b30216501caae80e7202900ee32d8575011a016400184930c2a0ef425385e500760a540078291008216ac1e883dd00a2112423294e708d21ad402780ef018e04dc4f383970542084411981ab0e02038c1f440518bca0b3c0d582a08083179425383d10082017c028800e80bf0f443ae805188ce145428e972d02bd013630a962480071854b12804d05221854001934b0002005c9b180490eba081cb704003809a0a442338003002e37f425c8a6d0432271a026c6150c7a4b24989804d08ce005c01f404da6964d8c1e884108093000401f8a5f0522018a022c3f326c602d201bc295006b0a6c00781650ddd00ce0c58437269900c6233800680230c140388751006e0f0c33c836b03f500362ea83ca801743240198035228a003475e8153228e002c295807f1365002e02883dd006a4514005805f2091002e01a9145060e01340089147006a4514005800d1d7a3adc1b18ff90d5e3ea43b280851141004602883dd006a45140068f410022053c9b19049010201242414011a26a002c7fc8f4102520134018808320920144008913923a654a41599505008a039c35986bd0d320c541358122810701441ee8035228a017e006814d00be059c040c035060e451202fc035228a0034b66914880233d048a3805107ba00d48a2800d05fe) (ReplayFast.packedGroup 6 0xa4404a80010142029c02d8269007e0a7461d8beb016607cc92a809d16ed029e01f848f022902861488095053a347c6258bf72626015c654810d266209b49268d2080ef0a4403b80a1052a029c05a8ca9016a03042488720818302d401f8001001e4cc414e8d2118962fdc04a826d122502d69648095016a09a402d40b5807e4b240008cd30c264b9c0b280b30319029e01f8cf5052a029c6aa800125a6003c998829d1966355c09282651801029e14a80950002016c13480a7262630dc08d8b710476041c0aa81f111063344041810b1fad029eb68809481430a4400080a71ae201dc0538d6925a60a5405386610142000409340a780ee029c96482910002089405a86131be902d605a800125ce1b3c14a8bc903e2324411d810711062ca2053c077052234cc67e861325ce0a541488a1302ca2b7c04980011a5a003c0c8907480ef0a4403b8d2919ea0a542728135053a2fdc6918c4b24fa2e0a03bc2910002034c01f8077014e4b24060849102ca02cc85340c1807e0a542728001001e4cc429040b382aa0bd2053c29518ae00fc04a80a7049e2e4a053cb71157605540594077807e139404a80010cb60a542ba859901ba095418281351a96047401a800f08aa4cc491785270182175403b893b014e07dc55d8aa704da455208ec295012a0004a97805b04d20474b268b70826b00fc2cc8255060a0a54000865b25921cec00793310a4e417403b833102d9049e00780b1852202c2069cd5f25921c6a059c23b1cfe07c4b1f40958002295c04a829100020a540688165016612440c640b3812a0a4414a81650002034464692c92626016c0838fd300ea52940cf80b315b620ac59a40958002295c1488001012a0a540078126812b04d40008291052a123c06992d3191a025408a813b02ca034467d8d67105606d4082907d118e0f4a09ac291026a00046924135826a04da09dc001022a2e6209bc001178904d60008a57026a000404e829500b632340f8827901a2495209ac0011ab5039e50c80e714a904b618f8d5a8063126c018849880df029403792e8825711ac04b4129a6c62712093c16501a242a2092cc57196609b46ad4117851225b207bc00108ea007424e40f1805a134a075c01b099d0296160857b25d20d3c182941c809b013452c80eb014903a60f38116809b03c402680f713a501364e0804d14aa03a452b82290b9d03de0758a5b053e03a41dd40f1809a29540748a570bee03ac52d89c10b12274c14f812713e903ae0268a55138203a452b858501d6161431086770fc61e2c14c86fd13a503ae09489c081d3013452a89c1006203c452d80eb024603a44fa8a55243e296a078c04d01ee2952075ca270b0e0494527824d08ea294c4fa966f141203ac4548a4281d7183c31c80f101d504962b2812514a2000452c85ff0b0e524c31689f4824b14249888a5281d329440008a5905c61f7a026c871006203a40268a5881d304945138577006204ac52b801d0a1641b452980e9148612a4914412b944e049452d85912c6a2702094ca092cde27d2092c9c1007e296404381288063124c0928a5914b62704018812994ae17dc4fa829b024f09bc5044031892629640928a5b0c6a270414e808713a629542c482290062061a092c9f50c5a049c0928a091382121432f85850b26162c2c88a5513a6294c51385772501049e2498a58824b124c52c82a513e9048e2848010823f027c2664117aafa141208ac319052a045408b4119adc2134c58e41178216092208ad589085e2712063c295018e134a081c1f102061a4c408410b85220592084c19715150336108828f0542021e04385150536347c65480011a4e0a745fb83550a164fca043c0870c6a48bc28a829d000204240858d5d184a37446f98cdb2d62129c25180cd0e5636246f4805b0e8e2a5a085c109010e145414e811f0216016c0668cc71b92306411e85ff17b9042e0438515023e042431a922f053a180433287d50f9a1d1c8d0810b1832307425384a31812306cb008c008217021c28a811f021255d4b588c3b0032331a084c109022a045c11e85c5053a021c084810b0ada19943e68beb234209fc4fa41178212021c31a8515053a045408f8117183a17fc0c7411783e64a1444d87290bfe51846694115853a00046128cdb000204542858df8821732cc60081150a16355a084c0870536145414e800115862b4c11e810915da2a440858ae6819b18d491784a709460332085c5ff2cc104260008b27053a145414d8ac315a608f408485ff163d04262b6889b03e62a52043c5990aee16f41da8635003a48bc438829b000212ac043829681ff19642f540dda8ee0372036c05700d902e632f80b8802b0054a3f40fd898e00b207dc14505ad001603e800481b711e423d806281a32c940aa8d248177123416092e90af6526c04040a7825a04c41ec80fb070d028e14a842e80ff0e5459340758d5e0922021d6a11a450066010937680230c3430c82c1244e004402185e9082e0c1c03a8ec70742145419986af00325ab4054842d01a101d600886190582010c2f48417060e19742a5857b2936489c186852929e611ec03780632bee036c256837e8087010c03c80710af61864160949b00ea14a4008847b00c901d676393370689010e008857b0c320b04a4d9227232601bcafb86af008605a415f84db0212))) (q (q (ReplayFast.packedGroup 6 0x11c021804b05362ca2025cb130bee59aa021c031008e2c942fb83190086012c96a805b0faa397c47f9659163d012e1d480752d31010e02189a08063011c571803100ce01ec250804a80f72c945948621076217dc579808d09a6113ca3d94aa80cf2ca45928621076217dc00d84d3089e191cb6087be80631cec57140138026290a015c013148600c452d8013148618e40158a0900ce2ddc0f880ad19ae15842c291ea80cf2824028c7832d0a1f7a018c02126dd00ae0638052802703140158067014e035c018805100264aec3bf402b814e0144009802a8063270404e80a70752031406b862b00f617dc97987d30ef200c434b40c5814e014400980c4814f02cc4e08a5501ae18ac2c2848480a3027406b80510752033204ec01301b2027406880a71412034cb4180ac81b3282406980d101ae5a343a589fc81af004c52d40d381a2293c00980b1138e27343f985850ac2594c01b87e307265202068c0d101a6035c05889c90bfe14545df40d781a603440098a0901b2145406b85ff013a5a3405640d993fe5a3453840d794c65a3466940d381a2004c06980b116ee27244e6862d0a2a0dbc9c540d3941207c4068801301a602745388a030a2a08f418740d3ad1a02b406984fd25e503460098a0905d6296a066c41d1412014c31b851506d21f7c8c6868b019a02c49ad80ac819b42ac669935b177d01ee1d48a5700a3014c32780f0802727d4504829d13a6004c0598561083a01440668a5680a3282405985f704de2702009c0b300260a744e9401381a229544fa89a100f62824028815902ae20144048a570bee002cb3d81210c6608f432c87290e5a1c541e786d526ae099c0e4821304e2004c07a818880a326840f9878905061ca438a805126ad034650484b5083a295403d80e2819b051c06b407b8c6a014e05980531486006404a4053810e034428a8a630ace282406689d32156021c2858a690b3a10743ea87d32496014c3dc91fb00f628ca066c0cd01af55d44f140d19412034406987df0d1642ac28a8cd281a718ac33d40d1a4a61f7c8c6868b26b6145406883dd177e5dac01b40d1977e19b44de4061a32201843ea40cf89d200ca024c23d00910306060805a8197565cb0140c9801e45d2063c0cd2d39014e501823d14820f2404e860101fe578c26b80f914d10026004805301e100060009706818b000415e40c180020522036c00100d902d60008a6e8167000452c40b18002272a056c0011401029e0008a6a8147000424c40a18002380a04ec00114e5026e0008dfe812b000414b40838002125203fc001093501de0008b11156e04245a140758002126c24e8463005901ce592805b053634d2023c001164d010e5798047053600e4023933125ba51dc25a81652152010c000807f083a20d44188ad3152a2c84413805f155a00640684047807204ac5928047165100e682e8038808f000427c8b268073000420e8041008e00e483090a701da01d47dc84b521e60324a6781392a5501060008039008e00fe03a819e807300040238128806b186401a4003854a2b0a000c001000500de02089b8806b464c15f80e8804f17f4a298e7e8003000433a8034800300fc0008095013a01dc14880370072347c01380f11a46113c9eb402785222e0ca978295004e016c625868d19e900e604a80370c4200fc03b8039177e2c7c8cc924f0fce52b4b188def2d22360201cc03f013a01cc041829102ca250402b803880e702740008095006e028c1488165007e0284039809b022a2e4c0138bc2814700c49eb40a1800201cc14a81151916009c62b40738522000404e8077092200b40578073043615d411b4083818e0a54041409b8ad607c42fc81b50476516439587290de21c2c10782530136058a04ec0fd052200fc0b289c50146092203bc2952626020c02b84910c264b4c2bc803f01b24f9c056805c8063113c078400788c6001a00fc4e9003d003e0188003807e0a44001800f000204b401b400fa5920a440078095006e224c0c8805b2d26027425e400f80060a4404a803710f24b2469a81f4800700fc04a8291052a00dc00180cb00ee09b4000800f22b501de5618003852a000c03b8037012a4eac3ef918d007e4d1c61d4077807e0a440018cab052a0004007938480070a4414a80370cea000404a960f00ee313413687d10006059484940778522025401b960f0f061f9434880a106320a4403b40a1806e025401f8191097e09443de96fe813b00dc04a877b22fa4eaa03bc095006e19d4000821b19ea0e4c06785632eea00da020c04d137900fe04a803705220efa01bc03514b600d40588037006a01dc1488001007e000e00186ce807f015c08a400382ca000a01bc291052a000425a8165006a024c0c64035807e00d403b8291006e32a45bb809d052a30ec0818ac2806f01dc08a80010142123c01b8041016601dc14e9331012a0a540534041814201dc08a848f008102ce03b81150142123c00080d7006a0a445c1829d17ee4cc469091b30f2a1e1473f82951895028601a8077022a0c641488095092e031402b826926620a745fb96791a4100d614a803f014201dc1488001006a02cc6548ac30d122dda059c0a10002003c14e9331006a01dc1488095021a029c6258d2117ee09b492640a7814e53645568a95039e2c82053cb651782073c5a840a180ee) (ReplayFast.packedGroup 6 0x3c965804d0069005602b80150195006e14495a9012a00bc12f4015aac6015c9b1881b00050046094803e801f0044007805b28321c8a008c00305360304007805b04d232ec007805b0bf60044b49877d0d9d004620e865d096a0a743e384a30b3e025c00880cf002a307c44a889100bd00562b0829b2aea1fa2008c7f725f60be2007cbc501420a6c692804919b100360b28000800b0a6c00180270cba059404a8013000213a402b868102e200fa000cee90002025c0018005008a04141f98001269a033c010809e800b00149b18042800b1abc000800d01fa2504002800101fa047a006c0050d5e000404880b7013d0016357800d001e004404a80030002024414c84cf003622b401e80b713c602b4002826d006202d2008c00f00024d34048400f801a0254007800101fa095c001400d801a1abc4a0828f0025003e14c8010801b000c17c8001019e00b2000c00100864d8c0bd40018002010c006936322ea004c527809509d201fc05183d1082e0cdc20d400d8002025427480431dd200ca000c04326c60004098813300e2008c054805d0191000614c828f22ea003c0239175001e3ba40008043001a01fc9b180150d5e02da00ac3d1002a1a54012906d0039010e17c8002805300a40a38042808f012c06180468097000c02394a50fed011e82e817a805700ac04a4021812a0a240bd4009802e000c2ef85e90e0e0024010844906ea1eea01dc0650145002625780390965001e0098639007500164e982290161000e00180090cba0a6c002800701fa26840b2809704921a0c198400780060024002808f017e011a002c005000600240c2800700e5001600280038012000c021c29b0129000e001804300960a3c56f404b84f2000c0218acb008e2a2c0f893cf0f9a468404987888087010c0148b2515860a7402385f7152a0a6c0278ad28087010c14d80470ac20a745698a95065a2b0a021c04705b2010c0a3800880872c74023856100124dbc965844f0d562bca004cb290007000c0238ad315860a6454a921b0fbe1a2c9e78a808007000c0234005808e0024002403b80a6001201ac5ab01cd00c607b80048053021c0024027a8ee0012012cf95000900762d58520802304c40998071004d0016008829b19ae38043c184fd0009004600287cd234229546918cd727062c8a006c3ff00650016006805b013642ac9d38def000a3562006ccd7001a380404d860126ca4f42006ccd705360a7404d86011842013c6914005801a0074002919303d60b04008848d2eb2104c23a8477118a020404c4011800a007400880250a9a15548c981eb037e05a4006857b00522954abc84ab075500a6014800f04fa07fc255805c804b464c0f5801d037e00a40128011001a0014052800f2af212ac02e86af015201c409783f316450046186801d232607ac00885a1006100360068123001a464c0f5803b0a521684186801d0063071432f8094801b0014018801d232607ac160861906320f7415f957d001a00ec29484f3006a12a48b49165054652844148058806b18ec2cf80348077464c0f5801d074d00368c981eb003a00c400283a7091a464c0f582c10a5200ec006814f00a900ee246919303d606fc01282c1006a026442683b3015100c65e1801d1916026c2b78031232600740f38509000a00eca0b829b095237dc04d86030ade464489791690faa1f3427b84f5249645f4a4980431bc100ee04d86030a12001401d87950fbe245c02185391bc1010e04d80431b2601ac6c840438f724aec70c403b8c064cea018c509003a001404d80311a42314468c8b871a0a1ee430180ee80631424082801d000a464c0d7809b0062322c2b78105232606bc301823b083100c604d8b6b179a2e8c5dd86030476094c92b87b8803b00ec2468005003a379404d8dfd0bee4edc3e98779235a373200ec031000a00ec246865d003a3ba2018c03123260a0401d803107e24da201dd193037a07ac160857b007616cc20985e907aa01a4183807d25d20d3c06f808b01b6018c4628477238a0f0a01dd193037a07ac30c8111022601f405d806e80630b04018825d232500c630f809b066a113c327864b1bf900168c981eb05821864018865f000a08fc3cb80e100950016018865f0582001431c94f30a1247b4172400580620f448c981eb058218640218417000a18fc1d38528800b0b041e886190086105ca52865f25f202e40f1833900f2091401d84ff0009010e32f83d1232607ac30c88c50c7e4cac0f14031812a0f4416091930062010c31c825b29e5010e021919303d60b0430c804b8a5209740d140438062464c1e8863f050100c697585550062029400780430a12005c7744043a5d6155401880a5001e177c1e891930af618640218403118a005c2214043a3260b0412e94f280631074160831907ba004416d84f31dae0a8c7674027804602f200ec12309510026013801d0c8612d42d58009010e002c04290f301aa45640f280fb028a4f3c0cd87cd0db61b748be871f0e0609d413b82330496486c28a80768013190c48b800901fa015c0728b2480132c9423a8008804f2c94023804300622bcc1d48b130c4a012c540801b051e0464556844f004e23fc58f404b95a60ea4b7a8b29094a03aa018c0430062011c59285f71626012c033966b1651019e56985f7053a0502025cb250062)) (q (ReplayFast.packedGroup 3 0x2c9b18009000201b4003809502ea007a003d05d00164d8c000828f0532003ca57800100da000c3fc800712d90026000865d0011003e01484ac80174174000800310a202dc357896d0f9e002c1a1803a8017020c057860f00e20d2a003c3750185001605989f5000e2824002828f13c5001600287830fbe1a2c8c889c0800f0144002c00b14b6001452780ab000e282400992cb053a000c4e98a2714ae27d427585f72d8e09bc01b400b801e004c14c89d3001608a44e0400f801e00ac14c800f005602ac4e9800f016600644f1860300c2598c5bb400f801e0a6c0ee80b2801f2824007810f14b5003e50480b32596) (q (ReplayFast.packedGroup 2 0x580c04486af022e1e4c00d80952866040495c958903820a040389455090d0036003800b0002015c07980392442000c006923f022d0036910800302d6206a005c0070002010400140098006001c07e8009012e00540084009800e13140004007800e005c000c00d05120002003d05d000e00440014007a0ba) (ReplayFast.packedGroup 0 0x140038009000200e402b80030016230491080f1001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29805 : (runProg 6 (evenMask 217) (s29805,get4 s29805 0) p29805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h79 h86 h91 h94 h95 h96 h109 h116 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u95 (R u94 Z1633 94) 95) 96)
  have u88 := (R u96 (R u95 (R u94 Z1634 94) 95) 96)
  have u80 := (R u96 (R u95 (R u94 Z1635 94) 95) 96)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29805 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4012 u78 78),Z7147,(R u1 Z4 1)⟩,⟨(R u117 Z1069 117),(R (R Z4811 u78 78) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2175,(R (R Z5250 u45 45) u109 109),Z2175,Z2175⟩,⟨(R u57 Z2952 57),(R (R Z5834 u45 45) u109 109),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4192,(R (R Z7319 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R Z1472 u30 30),(R (R (R (R Z4913 u45 45) u79 79) u86 86) u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2289,Z5386,Z2289,Z2289⟩,⟨(R u95 Z3256 95),(R (R Z6290 u64 64) u128 128),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u65 Z431 65),Z4410,(R Z7506 u88 88),(R u65 Z431 65)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z5012 u79 79),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u116 Z2646 116),Z5535,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3547,(R Z6745 u47 47),Z3547,Z3547⟩⟩,⟨⟨Z710,Z4702,Z710,Z710⟩,⟨Z2028,(R Z5106 u86 86),Z2028,Z2028⟩,⟨Z2806,(R (R Z5726 u45 45) u109 109),Z2806,Z2806⟩,⟨Z3761,Z6925,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4048 u78 78),Z7183,(R u65 Z26 65)⟩,⟨(R u95 Z1172 95),(R Z4846 u78 78),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2198,(R (R Z5288 u45 45) u109 109),Z2198,Z2198⟩,⟨(R u57 Z3000 57),(R Z5970 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z250,Z4250,(R Z7389 u47 47),Z250⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),(R Z4936 u79 79),(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨Z2432,Z5416,Z2432,Z2432⟩,⟨Z3373,(R Z6358 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z512,Z4530,Z7606,Z512⟩,⟨Z1937,(R (R (R Z5031 u45 45) u79 79) u109 109),Z1937,Z1937⟩,⟨(R u116 Z2713 116),(R (R Z5561 u45 45) u109 109),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3585,(R Z6787 u80 80),Z3585,Z3585⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4743 u45 45) u78 78) u79 79) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2059,(R (R (R Z5140 u45 45) u86 86) u109 109),Z2059,Z2059⟩,⟨(R u117 Z2844 117),(R (R Z5762 u45 45) u109 109),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3806,(R (R Z6970 u64 64) u128 128),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z88,(R Z4116 u79 79),(R Z7215 u88 88),Z88⟩,⟨(R u121 Z1270 121),(R Z4867 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2234,(R Z5322 u91 91),Z2234,Z2234⟩,⟨(R Z3050 u91 91),Z6101,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R Z332 u79 79),Z4290,(R (R Z7428 u80 80) u88 88),(R Z332 u79 79)⟩,⟨Z1755,(R (R Z4957 u79 79) u91 91),Z1755,Z1755⟩,⟨Z2481,(R Z5466 u91 91),Z2481,Z2481⟩,⟨Z3428,(R Z6514 u92 92),Z3428,Z3428⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4590 u45 45) u109 109),(R (R Z7675 u47 47) u88 88),(R u4 Z560 4)⟩,⟨Z1967,(R Z5055 u79 79),Z1967,Z1967⟩,⟨(R u117 Z2738 117),Z5659,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3651,(R (R (R Z6828 u64 64) u88 88) u128 128),Z3651,Z3651⟩⟩,⟨⟨(R Z913 u86 86),(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2080,(R (R (R Z5167 u45 45) u86 86) u109 109),Z2080,Z2080⟩,⟨(R u57 Z2916 57),Z5785,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3859,(R Z7042 u92 92),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4155 u86 86),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1343,(R Z4891 u78 78),Z1343,Z1343⟩,⟨Z2268,Z5362,Z2268,Z2268⟩,⟨Z3158,Z6178,Z3158,Z3158⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),(R Z4350 u91 91),(R Z7469 u80 80),(R (R Z384 u80 80) u88 88)⟩,⟨Z1815,(R Z4991 u79 79),Z1815,Z1815⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5489 u91 91),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,(R (R (R Z6697 u46 46) u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4643 u45 45) u109 109),(R (R Z7807 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨Z2005,(R Z5078 u86 86),Z2005,Z2005⟩,⟨(R u53 Z2755 53),Z5692,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3712,Z6895,Z3712,Z3712⟩⟩,⟨⟨(R u4 Z982 4),(R Z4790 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2140,Z5203,Z2140,Z2140⟩,⟨(R u121 Z2936 121),Z5813,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3883,(R Z7076 u80 80),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4019 u45 45) u78 78) u109 109),(R (R Z7162 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z1092,(R (R (R Z4818 u45 45) u78 78) u109 109),Z1092,Z1092⟩,⟨Z2179,(R (R Z5260 u45 45) u109 109),Z2179,Z2179⟩,⟨(R u57 Z2956 57),Z5842,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4205,(R (R Z7339 u46 46) u88 88),(R u65 Z206 65)⟩,⟨(R u95 (R u94 Z1476 94) 95),(R (R Z4919 u79 79) u86 86),(R u95 (R u94 Z1476 94) 95),(R u95 (R u94 Z1476 94) 95)⟩,⟨Z2293,(R (R Z5392 u45 45) u109 109),Z2293,Z2293⟩,⟨Z3325,(R (R Z6302 u80 80) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z461,Z4420,(R (R (R Z7521 u64 64) u92 92) u128 128),Z461⟩,⟨Z1871,(R Z5016 u79 79),Z1871,Z1871⟩,⟨(R u116 Z2694 116),(R (R Z5543 u45 45) u109 109),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3564,(R Z6761 u47 47),Z3564,Z3564⟩⟩,⟨⟨(R (R Z730 u31 31) u47 47),Z4718,(R (R Z730 u31 31) u47 47),(R (R Z730 u31 31) u47 47)⟩,⟨Z2033,(R Z5113 u86 86),Z2033,Z2033⟩,⟨(R u53 Z2810 53),(R (R Z5730 u45 45) u109 109),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3776,(R Z6933 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4060 u79 79),(R (R Z7190 u80 80) u88 88),(R u65 Z31 65)⟩,⟨Z1186,(R Z4852 u78 78),Z1186,Z1186⟩,⟨Z2216,Z5294,Z2216,Z2216⟩,⟨(R u57 Z3010 57),(R (R Z6026 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4258,(R (R (R Z7396 u47 47) u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨(R u65 Z1694 65),(R Z4941 u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2448 u109 109),(R (R (R Z5423 u45 45) u91 91) u109 109),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3384,Z6427,Z3384,Z3384⟩⟩,⟨⟨Z518,(R (R Z4560 u45 45) u109 109),(R (R Z7622 u64 64) u128 128),Z518⟩,⟨(R Z1948 u46 46),(R (R (R Z5035 u45 45) u79 79) u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u116 Z2717 116),(R (R Z5565 u45 45) u109 109),(R u116 Z2717 116),(R u116 Z2717 116)⟩,⟨Z3593,(R Z6795 u92 92),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4747 u78 78) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2064,(R (R (R Z5149 u45 45) u86 86) u109 109),Z2064,Z2064⟩,⟨(R u117 Z2848 117),(R (R Z5766 u45 45) u109 109),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3827,(R (R (R Z6981 u64 64) u88 88) u128 128),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4125 u86 86),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1282 u91 91),(R Z4873 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2239,Z5331,Z2239,Z2239⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z6126 u92 92),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4302,(R (R (R (R Z7433 u64 64) u80 80) u88 88) u128 128),(R u4 Z339 4)⟩,⟨Z1763,(R (R Z4964 u79 79) u91 91),Z1763,Z1763⟩,⟨(R Z2501 u128 128),(R Z5475 u91 91),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3451,(R (R (R Z6530 u64 64) u92 92) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4625 u45 45) u109 109),(R (R (R (R Z7686 u47 47) u64 64) u88 88) u128 128),(R u4 Z566 4)⟩,⟨Z1972,(R Z5059 u86 86),Z1972,Z1972⟩,⟨(R u117 Z2742 117),Z5671,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3677,Z6857,Z3677,Z3677⟩⟩,⟨⟨Z928,(R (R Z4765 u78 78) u86 86),Z928,Z928⟩,⟨(R u57 Z2086 57),(R (R (R Z5171 u45 45) u86 86) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2921 57),(R (R Z5790 u45 45) u109 109),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3866,(R Z7053 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4160 u45 45) u86 86) u109 109),(R (R Z7295 u80 80) u88 88),(R u68 Z164 68)⟩,⟨(R Z1367 u31 31),(R Z4897 u78 78),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2272,Z5369,Z2272,Z2272⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z6232 u64 64) u128 128),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4366 u91 91),(R (R Z7476 u47 47) u80 80),(R u1 Z395 1)⟩,⟨(R u4 Z1822 4),(R Z4998 u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2582 u52 52),(R Z5502 u91 91),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3503,(R (R (R Z6708 u47 47) u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4647 u45 45) u109 109),(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨Z2010,(R Z5083 u86 86),Z2010,Z2010⟩,⟨(R u53 Z2759 53),Z5697,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3719,Z6904,Z3719,Z3719⟩⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),(R Z4795 u78 78),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R Z2158 u46 46),(R Z5212 u91 91),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2940 121),(R (R Z5821 u45 45) u109 109),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R (R Z3976 u78 78) u79 79),(R Z7084 u92 92),(R (R Z3976 u78 78) u79 79),(R (R Z3976 u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4026 u78 78),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z1129,(R Z4824 u78 78),Z1129,Z1129⟩,⟨Z2183,Z5270,Z2183,Z2183⟩,⟨(R u121 Z2976 121),Z5856,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4221 u45 45) u109 109),(R (R Z7349 u46 46) u92 92),(R u65 Z213 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z4925 u79 79),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2388,(R (R Z5396 u45 45) u109 109),Z2388,Z2388⟩,⟨Z3337,(R (R Z6334 u46 46) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z476,(R (R Z4484 u45 45) u109 109),(R (R Z7560 u64 64) u128 128),Z476⟩,⟨(R u117 Z1907 117),(R Z5020 u79 79),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u116 Z2700 116),Z5549,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3570,Z6773,Z3570,Z3570⟩⟩,⟨⟨Z762,(R (R Z4734 u78 78) u79 79),Z762,Z762⟩,⟨Z2042,(R Z5129 u86 86),Z2042,Z2042⟩,⟨(R u53 Z2820 53),Z5743,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3783,(R Z6940 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4089 u45 45) u79 79) u109 109),(R Z7196 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1206 u32 32),(R Z4857 u78 78),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2222,Z5305,Z2222,Z2222⟩,⟨(R u57 Z3014 57),Z6038,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z281,(R (R Z4281 u45 45) u109 109),(R (R Z7408 u47 47) u80 80),Z281⟩,⟨Z1712,(R Z4948 u79 79),Z1712,Z1712⟩,⟨(R Z2452 u79 79),(R Z5443 u91 91),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3413,(R (R Z6447 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4572,(R (R Z7637 u88 88) u92 92),(R (R Z544 u79 79) u91 91)⟩,⟨Z1954,(R Z5041 u79 79),Z1954,Z1954⟩,⟨(R u53 Z2724 53),Z5575,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3613,(R (R Z6805 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z875,(R (R Z4751 u78 78) u86 86),Z875,Z875⟩,⟨Z2070,(R Z5155 u86 86),Z2070,Z2070⟩,⟨(R (R Z2880 u52 52) u64 64),Z5770,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩,⟨Z3831,(R Z7024 u47 47),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4130 u86 86) u91 91),(R (R Z7271 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1311 u30 30),(R (R (R Z4877 u45 45) u78 78) u109 109),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2243,Z5336,Z2243,Z2243⟩,⟨(R u116 Z3092 116),(R Z6158 u47 47),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4314 u91 91),(R (R (R Z7441 u47 47) u80 80) u92 92),(R u4 Z346 4)⟩,⟨Z1782,(R Z4969 u79 79),Z1782,Z1782⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R (R Z5481 u45 45) u91 91) u109 109),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3460,Z6630,Z3460,Z3460⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z4629 u45 45) u109 109),(R (R Z7720 u47 47) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1976,(R (R (R Z5065 u45 45) u86 86) u109 109),Z1976,Z1976⟩,⟨(R u117 Z2747 117),Z5679,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3686,(R (R Z6873 u64 64) u128 128),Z3686,Z3686⟩⟩,⟨⟨(R Z964 u91 91),(R Z4774 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u121 Z2112 121),(R Z5186 u86 86),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2928 57),(R (R Z5794 u45 45) u109 109),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3875,Z7063,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4170 u86 86),(R Z7302 u80 80),(R u68 Z168 68)⟩,⟨Z1404,(R Z4902 u78 78),Z1404,Z1404⟩,⟨Z2278,Z5375,Z2278,Z2278⟩,⟨(R u94 Z3204 94),Z6269,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4389 u45 45) u109 109),(R (R (R Z7483 u46 46) u47 47) u80 80),(R u65 Z415 65)⟩,⟨(R u4 Z1833 4),(R Z5002 u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2611,Z5521,Z2611,Z2611⟩,⟨Z3531,(R (R Z6730 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z657,Z4652,(R (R (R Z7845 u46 46) u64 64) u128 128),Z657⟩,⟨Z2014,(R (R Z5090 u86 86) u91 91),Z2014,Z2014⟩,⟨(R u53 Z2763 53),Z5706,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3726,Z6910,Z3726,Z3726⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z4803 u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2163,Z5223,Z2163,Z2163⟩,⟨(R u121 Z2944 121),(R (R Z5825 u45 45) u109 109),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R Z3984 u78 78),(R (R Z7094 u64 64) u128 128),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4038 u78 78),(R Z7177 u92 92),(R u65 Z22 65)⟩,⟨(R Z1155 u31 31),(R (R (R Z4841 u45 45) u78 78) u109 109),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2187,(R (R Z5277 u45 45) u109 109),Z2187,Z2187⟩,⟨(R u121 Z2980 121),Z5865,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z225,Z4230,(R (R Z7376 u64 64) u128 128),Z225⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z4932 u79 79),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R (R Z2397 u78 78) u109 109),Z5406,(R (R Z2397 u78 78) u109 109),(R (R Z2397 u78 78) u109 109)⟩,⟨Z3353,(R (R (R Z6346 u64 64) u80 80) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z490,Z4506,(R (R (R Z7577 u64 64) u88 88) u128 128),Z490⟩,⟨Z1924,(R Z5027 u79 79),Z1924,Z1924⟩,⟨(R u116 Z2706 116),Z5555,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3579,(R Z6780 u80 80),Z3579,Z3579⟩⟩,⟨⟨Z780,(R (R Z4739 u78 78) u79 79),Z780,Z780⟩,⟨Z2052,(R Z5135 u86 86),Z2052,Z2052⟩,⟨(R u117 Z2834 117),Z5756,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3789,(R (R (R Z6945 u64 64) u80 80) u128 128),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4093 u79 79),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1239 57),(R Z4863 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2226,(R Z5317 u91 91),Z2226,Z2226⟩,⟨(R u121 Z3028 121),Z6074,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z317,Z4285,(R Z7417 u80 80),Z317⟩,⟨Z1729,(R (R Z4952 u79 79) u91 91),Z1729,Z1729⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5454 u91 91),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3422,(R (R (R Z6490 u64 64) u88 88) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z551 4),Z4584,(R (R (R Z7666 u64 64) u88 88) u128 128),(R u4 Z551 4)⟩,⟨Z1963,(R Z5049 u79 79),Z1963,Z1963⟩,⟨(R u53 Z2732 53),Z5586,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3641,(R Z6821 u88 88),Z3641,Z3641⟩⟩,⟨⟨Z887,(R (R Z4756 u78 78) u86 86),Z887,Z887⟩,⟨Z2076,(R Z5160 u86 86),Z2076,Z2076⟩,⟨(R u116 Z2891 116),Z5778,(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3839,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4144 u86 86),(R Z7280 u47 47),(R u4 Z151 4)⟩,⟨(R u94 Z1320 94),(R (R (R Z4881 u45 45) u78 78) u109 109),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2263,Z5356,Z2263,Z2263⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6170,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4334 u91 91),(R Z7463 u80 80),(R u4 Z353 4)⟩,⟨Z1805,(R Z4975 u79 79),Z1805,Z1805⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z5485 u45 45) u91 91) u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3470,(R Z6658 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z613,(R (R Z4637 u45 45) u109 109),(R (R (R (R Z7729 u46 46) u64 64) u92 92) u128 128),Z613⟩,⟨Z1990,(R (R Z5073 u86 86) u91 91),Z1990,Z1990⟩,⟨(R u117 Z2751 117),(R (R Z5683 u45 45) u109 109),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3696,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3696,Z3696⟩⟩,⟨⟨Z970,(R (R Z4784 u78 78) u91 91),Z970,Z970⟩,⟨(R u121 Z2125 121),Z5196,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),Z5803,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3879,(R Z7068 u80 80),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4184 u86 86),(R Z7308 u88 88),(R u68 Z172 68)⟩,⟨Z1447,(R (R Z4907 u79 79) u86 86),Z1447,Z1447⟩,⟨Z2282,Z5379,Z2282,Z2282⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z6278 u46 46),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4394,Z7495,(R u65 Z424 65)⟩,⟨(R u68 Z1853 68),(R Z5008 u79 79),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2634 u52 52),Z5528,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3538,Z6740,Z3538,Z3538⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4682,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z2024,(R (R Z5095 u86 86) u91 91),Z2024,Z2024⟩,⟨(R u117 Z2784 117),Z5713,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3756,(R Z6917 u80 80),Z3756,Z3756⟩⟩,⟨⟨(R u117 Z1062 117),(R (R Z4807 u78 78) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2169,Z5228,Z2169,Z2169⟩,⟨(R u57 Z2948 57),(R (R Z5830 u45 45) u109 109),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z3994 u78 78),(R (R (R Z7117 u64 64) u88 88) u128 128),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4016 u78 78),(R Z7148 u46 46),(R u1 Z5 1)⟩,⟨(R Z1070 u86 86),(R (R Z4812 u78 78) u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2176,Z5252,Z2176,Z2176⟩,⟨(R u57 Z2953 57),(R (R Z5835 u45 45) u109 109),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4194 u91 91),(R Z7328 u46 46),(R u1 Z180 1)⟩,⟨(R Z1473 u31 31),(R (R Z4914 u79 79) u86 86),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2290,Z5389,Z2290,Z2290⟩,⟨(R u95 Z3257 95),(R (R Z6292 u64 64) u128 128),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z436,Z4414,(R (R (R Z7511 u64 64) u88 88) u128 128),Z436⟩,⟨(R u68 Z1862 68),(R (R (R Z5013 u45 45) u79 79) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u116 Z2649 116),Z5536,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3548,(R (R Z6747 u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨Z716,Z4706,Z716,Z716⟩,⟨Z2029,(R (R (R Z5107 u45 45) u86 86) u109 109),Z2029,Z2029⟩,⟨(R u53 Z2807 53),(R (R Z5727 u45 45) u109 109),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3762,Z6926,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4050 u79 79) u86 86),(R Z7184 u46 46),(R u65 Z28 65)⟩,⟨(R u95 Z1173 95),(R Z4847 u78 78),(R u95 Z1173 95),(R u95 Z1173 95)⟩,⟨(R Z2210 u47 47),(R (R Z5289 u45 45) u109 109),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3001 57),(R Z5986 u92 92),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z251,Z4252,(R (R Z7391 u64 64) u128 128),Z251⟩,⟨(R u1 Z1663 1),(R (R Z4937 u79 79) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2433,(R Z5419 u91 91),Z2433,Z2433⟩,⟨Z3375,(R (R Z6398 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z514,Z4552,Z7612,Z514⟩,⟨Z1940,(R (R (R Z5032 u45 45) u79 79) u109 109),Z1940,Z1940⟩,⟨(R u116 Z2714 116),(R (R Z5562 u45 45) u109 109),(R u116 Z2714 116),(R u116 Z2714 116)⟩,⟨Z3586,(R Z6788 u80 80),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4744 u78 78) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2060,(R Z5144 u86 86),Z2060,Z2060⟩,⟨(R u117 Z2845 117),(R (R Z5763 u45 45) u109 109),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3808,(R Z6976 u88 88),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4118 u79 79),(R Z7216 u92 92),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z4868 u45 45) u78 78) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,Z5328,Z2236,Z2236⟩,⟨Z3052,Z6102,Z3052,Z3052⟩⟩,⟨⟨(R Z333 u79 79),Z4294,(R (R Z7429 u80 80) u88 88),(R Z333 u79 79)⟩,⟨Z1760,(R (R (R (R Z4958 u45 45) u79 79) u91 91) u109 109),Z1760,Z1760⟩,⟨Z2482,(R Z5471 u91 91),Z2482,Z2482⟩,⟨Z3441,(R (R Z6518 u46 46) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R u4 Z561 4),Z4598,(R (R (R Z7677 u64 64) u88 88) u128 128),(R u4 Z561 4)⟩,⟨Z1968,(R Z5056 u79 79),Z1968,Z1968⟩,⟨(R u117 Z2739 117),Z5662,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3671,(R Z6833 u92 92),Z3671,Z3671⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4761 u78 78) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2081,(R (R (R Z5168 u45 45) u86 86) u109 109),Z2081,Z2081⟩,⟨(R u57 Z2917 57),Z5787,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3860,Z7048,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4157 u45 45) u86 86) u109 109),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1349,(R Z4893 u78 78),Z1349,Z1349⟩,⟨Z2269,Z5363,Z2269,Z2269⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6218 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z387,(R Z4354 u91 91),(R (R (R Z7473 u64 64) u80 80) u128 128),Z387⟩,⟨Z1816,(R (R (R Z4994 u45 45) u79 79) u109 109),Z1816,Z1816⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5492 u91 91),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3495,(R (R (R Z6698 u46 46) u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4644 u45 45) u109 109),(R (R (R Z7814 u46 46) u64 64) u128 128),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z2007,(R Z5079 u86 86),Z2007,Z2007⟩,⟨(R u53 Z2756 53),Z5693,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3713,(R Z6898 u47 47),Z3713,Z3713⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4791 u45 45) u78 78) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2145,Z5207,Z2145,Z2145⟩,⟨(R u121 Z2937 121),(R (R Z5817 u45 45) u109 109),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3884,(R Z7077 u80 80),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4020 u45 45) u78 78) u109 109),(R (R Z7166 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z1098 u30 30),(R Z4819 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2180,Z5266,Z2180,Z2180⟩,⟨(R u121 Z2973 121),Z5843,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4206,(R (R Z7340 u47 47) u88 88),(R u65 Z207 65)⟩,⟨(R u94 Z1479 94),(R (R Z4920 u79 79) u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2294,(R (R Z5393 u45 45) u109 109),Z2294,Z2294⟩,⟨Z3331,(R (R Z6306 u80 80) u92 92),Z3331,Z3331⟩⟩,⟨⟨Z462,Z4474,(R Z7542 u46 46),Z462⟩,⟨(R u53 Z1874 53),(R Z5017 u79 79),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u116 Z2697 116),Z5544,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3566,(R (R Z6763 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R (R Z731 u31 31) u47 47),Z4722,(R (R Z731 u31 31) u47 47),(R (R Z731 u31 31) u47 47)⟩,⟨Z2036,(R Z5114 u86 86),Z2036,Z2036⟩,⟨(R u53 Z2817 53),(R (R Z5731 u45 45) u109 109),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3778,(R (R Z6934 u80 80) u88 88),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4066 u79 79),(R (R Z7191 u80 80) u92 92),(R u65 Z32 65)⟩,⟨Z1195,(R Z4854 u78 78),Z1195,Z1195⟩,⟨Z2219,Z5301,Z2219,Z2219⟩,⟨(R u57 Z3011 57),(R (R Z6028 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4268,(R Z7398 u80 80),(R Z277 u86 86)⟩,⟨(R u65 Z1698 65),(R Z4942 u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5424 u91 91),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3385,(R Z6438 u47 47),Z3385,Z3385⟩⟩,⟨⟨Z523,Z4562,(R (R Z7626 u64 64) u128 128),Z523⟩,⟨(R Z1949 u46 46),(R Z5036 u79 79),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u116 Z2718 116),Z5568,(R u116 Z2718 116),(R u116 Z2718 116)⟩,⟨Z3594,Z6798,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4748 u78 78) u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2065,(R Z5150 u86 86),Z2065,Z2065⟩,⟨Z2859,(R (R Z5767 u45 45) u109 109),Z2859,Z2859⟩,⟨Z3828,(R Z6986 u92 92),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4126 u86 86),(R (R Z7245 u47 47) u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1288,(R Z4874 u78 78),Z1288,Z1288⟩,⟨Z2240,(R (R Z5332 u45 45) u109 109),Z2240,Z2240⟩,⟨(R Z3075 u64 64),Z6142,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4306,(R (R Z7436 u80 80) u92 92),(R u4 Z340 4)⟩,⟨Z1764,(R (R Z4965 u79 79) u91 91),Z1764,Z1764⟩,⟨(R Z2502 u80 80),(R Z5476 u91 91),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3455,(R (R Z6625 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4626 u45 45) u109 109),(R (R Z7715 u47 47) u92 92),(R u68 Z574 68)⟩,⟨Z1973,(R Z5061 u86 86),Z1973,Z1973⟩,⟨(R u117 Z2743 117),(R (R Z5672 u45 45) u109 109),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3680,(R Z6859 u46 46),Z3680,Z3680⟩⟩,⟨⟨Z935,(R (R Z4766 u78 78) u86 86),Z935,Z935⟩,⟨(R u57 Z2091 57),(R Z5177 u86 86),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2922 57),(R (R Z5791 u45 45) u109 109),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3868,(R Z7056 u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4161 u86 86),(R (R Z7296 u80 80) u92 92),(R u68 Z165 68)⟩,⟨Z1396,(R Z4899 u78 78),Z1396,Z1396⟩,⟨Z2274,Z5372,Z2274,Z2274⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6234 u80 80),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4368 u91 91),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u1 Z396 1)⟩,⟨(R u4 Z1825 4),(R Z4999 u79 79),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2585,(R Z5504 u91 91),Z2585,Z2585⟩,⟨Z3505,(R Z6716 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4648 u45 45) u109 109),(R (R Z7837 u46 46) u47 47),(R (R Z651 u79 79) u109 109)⟩,⟨Z2011,(R Z5084 u86 86),Z2011,Z2011⟩,⟨(R u53 Z2760 53),Z5698,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3721,(R Z6905 u88 88),Z3721,Z3721⟩⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),(R Z4796 u78 78),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R Z2159 u46 46),(R (R (R Z5214 u45 45) u91 91) u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2941 121),(R (R Z5822 u45 45) u109 109),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R (R Z3977 u78 78) u86 86),Z7087,(R (R Z3977 u78 78) u86 86),(R (R Z3977 u78 78) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4028 u78 78),(R Z7173 u80 80),(R u1 Z18 1)⟩,⟨Z1135,(R Z4825 u78 78),Z1135,Z1135⟩,⟨Z2184,Z5273,Z2184,Z2184⟩,⟨(R u121 Z2977 121),Z5861,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4222 u45 45) u109 109),(R (R Z7350 u47 47) u92 92),(R u65 Z214 65)⟩,⟨(R u94 Z1533 94),(R Z4927 u79 79),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2391,Z5401,Z2391,Z2391⟩,⟨Z3341,(R (R Z6338 u47 47) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z482,Z4490,(R (R (R Z7563 u46 46) u64 64) u128 128),Z482⟩,⟨(R u117 Z1909 117),(R (R (R Z5021 u45 45) u79 79) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u116 Z2701 116),Z5550,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3574,Z6774,Z3574,Z3574⟩⟩,⟨⟨Z767,(R (R Z4735 u78 78) u79 79),Z767,Z767⟩,⟨Z2044,(R (R (R Z5130 u45 45) u86 86) u109 109),Z2044,Z2044⟩,⟨(R u53 Z2821 53),Z5749,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3784,(R Z6941 u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4090 u45 45) u79 79) u109 109),(R Z7197 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1207 u32 32),(R Z4858 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2223,Z5312,Z2223,Z2223⟩,⟨(R u57 Z3015 57),Z6040,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z301,(R (R Z4282 u45 45) u109 109),(R (R (R Z7410 u64 64) u80 80) u128 128),Z301⟩,⟨Z1723,(R Z4949 u79 79),Z1723,Z1723⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R (R Z5446 u45 45) u91 91) u109 109),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3415,(R (R Z6450 u88 88) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4574,(R (R (R Z7640 u47 47) u88 88) u92 92),(R (R Z545 u79 79) u91 91)⟩,⟨Z1955,(R Z5043 u79 79),Z1955,Z1955⟩,⟨(R u53 Z2725 53),Z5576,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3620,(R Z6806 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z879,(R (R Z4752 u78 78) u86 86),Z879,Z879⟩,⟨Z2071,(R Z5156 u86 86),Z2071,Z2071⟩,⟨(R (R Z2881 u52 52) u64 64),Z5773,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩,⟨Z3833,(R (R Z7026 u64 64) u128 128),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4134 u86 86),(R Z7275 u47 47),(R u4 Z148 4)⟩,⟨(R Z1313 u30 30),(R (R (R Z4878 u45 45) u78 78) u109 109),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2245,Z5352,Z2245,Z2245⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z6165 u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4322 u91 91),(R (R (R (R Z7443 u64 64) u80 80) u92 92) u128 128),(R u4 Z347 4)⟩,⟨Z1787,(R (R (R Z4971 u45 45) u79 79) u109 109),Z1787,Z1787⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R (R Z5482 u45 45) u91 91) u109 109),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3462,Z6634,Z3462,Z3462⟩⟩,⟨⟨Z599,(R (R Z4632 u45 45) u109 109),(R (R (R Z7722 u64 64) u92 92) u128 128),Z599⟩,⟨Z1977,(R Z5069 u86 86),Z1977,Z1977⟩,⟨(R u117 Z2748 117),(R (R Z5680 u45 45) u109 109),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3689,(R (R Z6877 u64 64) u128 128),Z3689,Z3689⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4776 u45 45) u78 78) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 Z2117 121),(R Z5192 u86 86),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2929 57),(R (R Z5795 u45 45) u109 109),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3876,(R Z7064 u46 46),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4173 u86 86),(R (R Z7303 u46 46) u80 80),(R u68 Z169 68)⟩,⟨(R Z1415 u32 32),(R Z4903 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2279,Z5376,Z2279,Z2279⟩,⟨(R Z3205 u128 128),Z6270,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4390 u45 45) u109 109),(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),(R u65 Z418 65)⟩,⟨(R u4 Z1836 4),(R (R (R Z5004 u45 45) u79 79) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2613,Z5523,Z2613,Z2613⟩,⟨Z3533,(R Z6733 u80 80),Z3533,Z3533⟩⟩,⟨⟨Z663,Z4657,(R (R (R Z7847 u47 47) u64 64) u128 128),Z663⟩,⟨Z2018,(R (R Z5092 u86 86) u91 91),Z2018,Z2018⟩,⟨(R u117 Z2780 117),Z5707,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3727,(R Z6913 u46 46),Z3727,Z3727⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z4804 u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2164,Z5225,Z2164,Z2164⟩,⟨(R u121 Z2945 121),(R (R Z5826 u45 45) u109 109),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R Z3986 u78 78),Z7101,(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4042 u78 78),Z7180,(R u65 Z23 65)⟩,⟨(R u95 Z1166 95),(R Z4842 u78 78),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨Z2188,(R (R Z5285 u45 45) u109 109),Z2188,Z2188⟩,⟨(R u121 Z2981 121),Z5872,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z228,Z4234,(R (R Z7382 u64 64) u128 128),Z228⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z4933 u79 79),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R (R Z2398 u78 78) u109 109),Z5407,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3355,(R (R (R Z6348 u64 64) u80 80) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R Z491 u78 78),Z4510,(R Z7582 u92 92),(R Z491 u78 78)⟩,⟨Z1925,(R Z5028 u79 79),Z1925,Z1925⟩,⟨(R u116 Z2707 116),Z5558,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3581,(R (R Z6781 u80 80) u88 88),Z3581,Z3581⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4740 u78 78) u79 79),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2055,(R Z5136 u86 86),Z2055,Z2055⟩,⟨(R u117 Z2835 117),Z5757,(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3792,Z6946,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4095 u79 79),Z7202,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1242 57),(R Z4864 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2228,(R (R (R Z5319 u45 45) u91 91) u109 109),Z2228,Z2228⟩,⟨(R u121 Z3036 121),(R Z6090 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z323,Z4286,(R Z7418 u80 80),Z323⟩,⟨Z1734,(R (R Z4954 u79 79) u91 91),Z1734,Z1734⟩,⟨(R (R Z2476 u46 46) u47 47),(R (R (R Z5456 u45 45) u91 91) u109 109),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3424,(R (R (R Z6491 u64 64) u88 88) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z554 4),Z4586,(R (R Z7670 u47 47) u88 88),(R u4 Z554 4)⟩,⟨Z1964,(R Z5052 u79 79),Z1964,Z1964⟩,⟨(R u53 Z2735 53),(R (R Z5655 u45 45) u109 109),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3644,(R Z6823 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z888,(R (R Z4757 u78 78) u86 86),Z888,Z888⟩,⟨Z2077,(R Z5161 u86 86),Z2077,Z2077⟩,⟨(R u116 Z2897 116),Z5779,(R u116 Z2897 116),(R u116 Z2897 116)⟩,⟨Z3840,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4150 u86 86),(R (R Z7282 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1322,(R (R (R Z4882 u45 45) u78 78) u109 109),Z1322,Z1322⟩,⟨Z2264,Z5359,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6172,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4337 u45 45) u91 91) u109 109),(R (R Z7465 u47 47) u80 80),(R u68 Z361 68)⟩,⟨Z1808,(R Z4976 u79 79),Z1808,Z1808⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R (R Z5486 u45 45) u91 91) u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3471,(R (R Z6669 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨Z620,(R (R Z4638 u45 45) u109 109),(R (R (R (R Z7731 u47 47) u64 64) u92 92) u128 128),Z620⟩,⟨(R Z1998 u47 47),(R Z5074 u86 86),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2752 117),(R (R Z5684 u45 45) u109 109),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3707,Z6884,Z3707,Z3707⟩⟩,⟨⟨(R u4 Z973 4),(R Z4785 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2131 u109 109),(R (R Z5200 u45 45) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2933 121),Z5806,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3880,(R Z7069 u80 80),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4186 u86 86),(R Z7309 u92 92),(R u68 Z173 68)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z4909 u79 79) u86 86),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2284,Z5380,Z2284,Z2284⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z6282 u47 47),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4398,Z7496,(R u65 Z427 65)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5009 u79 79),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R Z2635 u52 52),Z5529,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3539,Z6742,Z3539,Z3539⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4686,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z2025,(R (R Z5100 u86 86) u91 91),Z2025,Z2025⟩,⟨(R u117 Z2785 117),Z5715,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3758,(R Z6920 u88 88),Z3758,Z3758⟩⟩,⟨⟨(R u117 Z1064 117),(R (R Z4808 u78 78) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2171,Z5229,Z2171,Z2171⟩,⟨(R u57 Z2949 57),(R (R Z5831 u45 45) u109 109),(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨(R Z4005 u78 78),(R Z7123 u92 92),(R Z4005 u78 78),(R Z4005 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4017 u45 45) u78 78) u109 109),(R (R Z7157 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z1079,(R Z4815 u78 78),Z1079,Z1079⟩,⟨Z2177,Z5254,Z2177,Z2177⟩,⟨(R u57 Z2954 57),(R (R Z5836 u45 45) u109 109),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4197,(R (R Z7331 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u95 (R u94 Z1474 94) 95),(R (R Z4917 u79 79) u86 86),(R u95 (R u94 Z1474 94) 95),(R u95 (R u94 Z1474 94) 95)⟩,⟨Z2291,(R (R Z5390 u45 45) u109 109),Z2291,Z2291⟩,⟨(R Z3258 u128 128),(R Z6294 u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z440,Z4417,(R Z7516 u92 92),Z440⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z5014 u79 79),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨Z2665,Z5538,Z2665,Z2665⟩,⟨Z3550,(R Z6749 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R (R Z728 u31 31) u47 47),Z4708,(R (R Z728 u31 31) u47 47),(R (R Z728 u31 31) u47 47)⟩,⟨Z2030,(R Z5108 u86 86),Z2030,Z2030⟩,⟨(R u53 Z2808 53),(R (R Z5728 u45 45) u109 109),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3763,(R Z6928 u46 46),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4057 u79 79),(R Z7185 u47 47),(R u65 Z29 65)⟩,⟨(R u95 Z1175 95),(R Z4848 u78 78),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R Z2212 u47 47),(R (R Z5290 u45 45) u109 109),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3002 57),Z6010,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z254,(R Z4254 u91 91),(R (R Z7392 u46 46) u47 47),Z254⟩,⟨(R u65 Z1689 65),(R Z4938 u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2435,(R Z5421 u91 91),Z2435,Z2435⟩,⟨Z3376,Z6422,Z3376,Z3376⟩⟩,⟨⟨Z515,(R (R Z4557 u45 45) u109 109),(R Z7619 u46 46),Z515⟩,⟨(R Z1945 u46 46),(R (R (R Z5033 u45 45) u79 79) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u116 Z2715 116),(R (R Z5563 u45 45) u109 109),(R u116 Z2715 116),(R u116 Z2715 116)⟩,⟨Z3589,(R (R Z6790 u47 47) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4745 u78 78) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2061,(R Z5147 u86 86),Z2061,Z2061⟩,⟨(R u117 Z2846 117),(R (R Z5764 u45 45) u109 109),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3823,(R Z6977 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4120 u79 79),Z7220,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1279 121),(R Z4870 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,Z5329,Z2237,Z2237⟩,⟨Z3068,Z6106,Z3068,Z3068⟩⟩,⟨⟨Z334,Z4297,(R (R (R Z7430 u46 46) u80 80) u88 88),Z334⟩,⟨Z1761,(R (R Z4960 u79 79) u91 91),Z1761,Z1761⟩,⟨Z2485,(R Z5472 u91 91),Z2485,Z2485⟩,⟨Z3443,(R (R Z6522 u47 47) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4621 u45 45) u109 109),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u4 Z563 4)⟩,⟨Z1970,(R Z5057 u86 86),Z1970,Z1970⟩,⟨(R u117 Z2740 117),(R (R Z5664 u45 45) u109 109),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3674,(R (R Z6836 u47 47) u92 92),Z3674,Z3674⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z4763 u78 78) u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2082,(R (R (R Z5169 u45 45) u86 86) u109 109),Z2082,Z2082⟩,⟨(R u57 Z2918 57),Z5788,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3861,(R Z7050 u47 47),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4158 u45 45) u86 86) u109 109),(R Z7293 u80 80),(R u68 Z162 68)⟩,⟨(R Z1363 u31 31),(R Z4895 u78 78),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2270,(R (R Z5365 u45 45) u109 109),Z2270,Z2270⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6222 u47 47),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4358 u91 91),(R Z7474 u80 80),(R u1 Z389 1)⟩,⟨Z1817,(R Z4995 u79 79),Z1817,Z1817⟩,⟨Z2560,(R Z5493 u91 91),Z2560,Z2560⟩,⟨Z3498,(R (R (R Z6700 u46 46) u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4645 u45 45) u109 109),(R (R (R Z7816 u47 47) u64 64) u128 128),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z2008,(R (R (R Z5080 u45 45) u86 86) u109 109),Z2008,Z2008⟩,⟨(R u53 Z2757 53),Z5694,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3716,(R (R Z6900 u64 64) u128 128),Z3716,Z3716⟩⟩,⟨⟨(R u4 Z987 4),(R Z4793 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2151,(R Z5208 u91 91),Z2151,Z2151⟩,⟨(R u121 Z2938 121),(R (R Z5819 u45 45) u109 109),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3885,(R (R Z7079 u47 47) u80 80),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4022 u78 78),(R (R Z7167 u46 46) u47 47),(R u1 Z14 1)⟩,⟨(R Z1100 u30 30),(R Z4820 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2181,Z5268,Z2181,Z2181⟩,⟨(R u121 Z2974 121),Z5852,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4214,(R (R (R Z7342 u64 64) u88 88) u128 128),(R u65 Z208 65)⟩,⟨(R u95 Z1487 95),(R (R Z4922 u79 79) u91 91),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2385,(R (R Z5394 u45 45) u109 109),Z2385,Z2385⟩,⟨Z3333,(R Z6326 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z464,(R (R Z4481 u45 45) u109 109),(R Z7549 u47 47),Z464⟩,⟨(R u117 Z1900 117),(R Z5018 u79 79),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 Z2698 116),Z5545,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3568,(R Z6767 u88 88),Z3568,Z3568⟩⟩,⟨⟨Z759,Z4732,Z759,Z759⟩,⟨Z2038,(R Z5127 u86 86),Z2038,Z2038⟩,⟨(R u53 Z2818 53),Z5734,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3780,(R (R Z6935 u80 80) u92 92),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4080 u79 79),(R Z7194 u80 80),(R u65 Z33 65)⟩,⟨Z1198,(R Z4855 u78 78),Z1198,Z1198⟩,⟨Z2220,Z5302,Z2220,Z2220⟩,⟨(R u57 Z3012 57),Z6034,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4272,(R (R Z7399 u80 80) u88 88),(R (R Z279 u78 78) u86 86)⟩,⟨(R u65 Z1700 65),(R (R (R Z4944 u45 45) u79 79) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z5425 u91 91),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3386,(R (R Z6445 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4566,(R (R (R Z7629 u46 46) u64 64) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1950 u46 46),(R Z5038 u79 79),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2721 53),Z5571,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3595,(R Z6802 u46 46),Z3595,Z3595⟩⟩,⟨⟨Z859,(R (R Z4749 u78 78) u79 79),Z859,Z859⟩,⟨Z2066,(R Z5152 u86 86),Z2066,Z2066⟩,⟨Z2869,Z5768,Z2869,Z2869⟩,⟨Z3829,(R (R (R Z6991 u64 64) u92 92) u128 128),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4128 u86 86),(R (R (R Z7247 u64 64) u92 92) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1302,(R Z4875 u78 78),Z1302,Z1302⟩,⟨Z2241,Z5333,Z2241,Z2241⟩,⟨(R (R Z3078 u52 52) u64 64),Z6146,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4310,(R (R Z7438 u80 80) u92 92),(R u4 Z341 4)⟩,⟨Z1765,(R Z4967 u79 79),Z1765,Z1765⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5478 u91 91),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3456,(R (R Z6626 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4627 u45 45) u109 109),(R (R (R Z7717 u64 64) u92 92) u128 128),(R u68 Z581 68)⟩,⟨Z1974,(R Z5063 u86 86),Z1974,Z1974⟩,⟨(R u117 Z2744 117),Z5674,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3683,(R Z6866 u47 47),Z3683,Z3683⟩⟩,⟨⟨Z938,(R (R Z4767 u78 78) u86 86),Z938,Z938⟩,⟨(R u57 Z2093 57),(R Z5183 u86 86),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2926 57),(R (R Z5792 u45 45) u109 109),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3873,(R Z7057 u92 92),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4165 u86 86),(R Z7299 u80 80),(R u68 Z166 68)⟩,⟨Z1398,(R Z4900 u78 78),Z1398,Z1398⟩,⟨Z2275,Z5373,Z2275,Z2275⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z6236 u80 80),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4374,(R (R Z7480 u47 47) u80 80),(R u1 Z398 1)⟩,⟨(R u4 Z1827 4),(R Z5000 u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2598 116),(R Z5505 u91 91),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3527,(R Z6719 u88 88),Z3527,Z3527⟩⟩,⟨⟨Z653,Z4649,(R (R (R Z7839 u46 46) u64 64) u128 128),Z653⟩,⟨Z2012,(R Z5087 u86 86),Z2012,Z2012⟩,⟨(R u53 Z2761 53),Z5701,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3722,(R Z6906 u92 92),Z3722,Z3722⟩⟩,⟨⟨Z1023,(R Z4798 u78 78),Z1023,Z1023⟩,⟨(R Z2161 u46 46),(R Z5216 u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2942 121),(R (R Z5823 u45 45) u109 109),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R (R Z3978 u78 78) u86 86),Z7090,(R (R Z3978 u78 78) u86 86),(R (R Z3978 u78 78) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4032 u78 78),Z7174,(R u65 Z20 65)⟩,⟨(R Z1151 u31 31),(R Z4838 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2185,Z5275,Z2185,Z2185⟩,⟨(R u121 Z2978 121),Z5862,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4223 u45 45) u109 109),(R (R (R Z7352 u64 64) u92 92) u128 128),(R u65 Z218 65)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R (R (R Z4929 u45 45) u79 79) u109 109),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R Z2395 u109 109),Z5402,(R Z2395 u109 109),(R Z2395 u109 109)⟩,⟨Z3351,(R (R Z6340 u47 47) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z487 u78 78),Z4498,(R (R (R Z7565 u47 47) u64 64) u128 128),(R Z487 u78 78)⟩,⟨(R u117 Z1913 117),(R Z5025 u79 79),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u116 Z2703 116),(R (R Z5551 u45 45) u109 109),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3575,(R Z6775 u46 46),Z3575,Z3575⟩⟩,⟨⟨Z771,(R (R (R Z4736 u78 78) u79 79) u91 91),Z771,Z771⟩,⟨Z2046,(R Z5131 u86 86),Z2046,Z2046⟩,⟨(R u53 Z2822 53),Z5752,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3786,(R (R Z6942 u46 46) u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4091 u45 45) u79 79) u109 109),(R (R Z7198 u46 46) u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1208 u32 32),(R (R (R Z4860 u45 45) u78 78) u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2224,(R Z5313 u91 91),Z2224,Z2224⟩,⟨(R u121 Z3026 121),(R Z6042 u80 80),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z302,(R (R Z4283 u45 45) u109 109),(R (R Z7412 u80 80) u92 92),Z302⟩,⟨Z1724,(R Z4950 u79 79),Z1724,Z1724⟩,⟨Z2454,(R Z5450 u91 91),Z2454,Z2454⟩,⟨Z3417,(R (R Z6482 u47 47) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z546,Z4578,(R (R (R (R Z7642 u64 64) u88 88) u92 92) u128 128),Z546⟩,⟨Z1959,(R Z5044 u79 79),Z1959,Z1959⟩,⟨(R u53 Z2728 53),Z5582,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3633,Z6812,Z3633,Z3633⟩⟩,⟨⟨Z882,(R (R (R Z4753 u78 78) u86 86) u91 91),Z882,Z882⟩,⟨Z2072,(R (R (R Z5157 u45 45) u86 86) u109 109),Z2072,Z2072⟩,⟨(R Z2882 u52 52),Z5775,(R Z2882 u52 52),(R Z2882 u52 52)⟩,⟨Z3835,(R Z7028 u47 47),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4141 u86 86),(R (R Z7277 u64 64) u128 128),(R u4 Z149 4)⟩,⟨(R Z1314 u30 30),(R (R (R Z4879 u45 45) u78 78) u109 109),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2248,Z5353,Z2248,Z2248⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6166 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4326 u91 91),(R Z7461 u80 80),(R u4 Z351 4)⟩,⟨Z1789,(R Z4972 u79 79),Z1789,Z1789⟩,⟨Z2507,(R (R (R Z5483 u45 45) u91 91) u109 109),Z2507,Z2507⟩,⟨Z3465,(R Z6638 u46 46),Z3465,Z3465⟩⟩,⟨⟨Z602,(R (R Z4633 u45 45) u109 109),(R (R Z7724 u47 47) u92 92),Z602⟩,⟨Z1978,(R Z5071 u86 86),Z1978,Z1978⟩,⟨(R u117 Z2749 117),(R (R Z5681 u45 45) u109 109),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3691,(R (R Z6878 u46 46) u47 47),Z3691,Z3691⟩⟩,⟨⟨(R Z968 u91 91),(R Z4782 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u121 Z2119 121),(R Z5193 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2930 121),Z5796,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3877,(R Z7065 u47 47),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4178 u86 86),(R (R Z7304 u47 47) u80 80),(R u68 Z170 68)⟩,⟨(R Z1419 u32 32),(R (R Z4904 u79 79) u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2280,Z5377,Z2280,Z2280⟩,⟨Z3211,Z6273,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4391 u45 45) u109 109),(R (R (R (R Z7487 u47 47) u64 64) u80 80) u128 128),(R u65 Z421 65)⟩,⟨(R u68 Z1848 68),(R Z5005 u79 79),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2632,(R (R Z5524 u45 45) u109 109),Z2632,Z2632⟩,⟨Z3534,Z6734,Z3534,Z3534⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4674,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R (R Z675 u30 30) u46 46)⟩,⟨Z2021,(R (R Z5093 u86 86) u91 91),Z2021,Z2021⟩,⟨(R u117 Z2781 117),(R (R Z5709 u45 45) u109 109),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3729,(R Z6914 u47 47),Z3729,Z3729⟩⟩,⟨⟨(R u53 Z1041 53),(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2166,Z5226,Z2166,Z2166⟩,⟨Z2946,(R (R Z5827 u45 45) u109 109),Z2946,Z2946⟩,⟨(R Z3988 u78 78),(R (R Z7106 u64 64) u128 128),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4044 u78 78),Z7181,(R u65 Z24 65)⟩,⟨Z1167,(R Z4843 u78 78),Z1167,Z1167⟩,⟨Z2189,(R (R Z5286 u45 45) u109 109),Z2189,Z2189⟩,⟨(R u121 Z2982 121),Z5958,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z248,Z4238,(R Z7384 u46 46),Z248⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z4934 u79 79),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R (R Z2399 u78 78) u109 109),Z5410,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3357,Z6350,Z3357,Z3357⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4521 u45 45) u109 109),(R (R Z7585 u47 47) u92 92),(R Z492 u78 78)⟩,⟨Z1928,(R (R (R Z5029 u45 45) u79 79) u109 109),Z1928,Z1928⟩,⟨(R u116 Z2709 116),(R (R Z5559 u45 45) u109 109),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3582,(R (R Z6782 u80 80) u92 92),Z3582,Z3582⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4741 u78 78) u79 79),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2056,(R Z5137 u86 86),Z2056,Z2056⟩,⟨(R u117 Z2836 117),Z5760,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3801,Z6964,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4097 u79 79),(R Z7212 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1248 57),(R Z4865 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2232,(R Z5320 u91 91),Z2232,Z2232⟩,⟨(R u121 Z3037 121),(R Z6092 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z328 u79 79),Z4288,(R (R (R Z7422 u64 64) u80 80) u128 128),(R Z328 u79 79)⟩,⟨Z1743,(R (R Z4955 u79 79) u91 91),Z1743,Z1743⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5464 u91 91),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3425,(R (R (R Z6492 u64 64) u88 88) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u4 Z555 4),Z4588,(R (R (R Z7672 u64 64) u88 88) u128 128),(R u4 Z555 4)⟩,⟨Z1965,(R Z5053 u79 79),Z1965,Z1965⟩,⟨(R u53 Z2736 53),Z5657,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3645,(R (R Z6825 u46 46) u88 88),Z3645,Z3645⟩⟩,⟨⟨Z899,(R (R Z4758 u78 78) u86 86),Z899,Z899⟩,⟨Z2078,(R (R (R Z5165 u45 45) u86 86) u109 109),Z2078,Z2078⟩,⟨(R (R Z2909 u88 88) u128 128),Z5781,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,⟨Z3854,Z7037,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4152 u86 86),(R Z7284 u47 47),(R u4 Z158 4)⟩,⟨(R u94 Z1331 94),(R Z4885 u78 78),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2265,Z5360,Z2265,Z2265⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6174 u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4338 u45 45) u91 91) u109 109),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u68 Z367 68)⟩,⟨Z1813,(R Z4977 u79 79),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z5487 u45 45) u91 91) u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3472,(R (R Z6685 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4641 u45 45) u109 109),(R (R Z7802 u64 64) u128 128),(R Z621 u45 45)⟩,⟨(R Z2001 u47 47),(R Z5076 u86 86),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2753,(R (R Z5685 u45 45) u109 109),Z2753,Z2753⟩,⟨Z3708,Z6885,Z3708,Z3708⟩⟩,⟨⟨(R u4 Z976 4),(R Z4787 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2136,Z5201,Z2136,Z2136⟩,⟨(R u121 Z2934 121),Z5807,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3881,(R (R Z7071 u80 80) u92 92),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4188 u86 86),(R Z7316 u46 46),(R u68 Z174 68)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z4910 u79 79) u86 86),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2285,Z5381,Z2285,Z2285⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z6284 u47 47),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4402,(R Z7498 u47 47),(R u65 Z428 65)⟩,⟨(R u68 Z1857 68),(R Z5010 u79 79),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2639,Z5531,Z2639,Z2639⟩,⟨Z3540,Z6743,Z3540,Z3540⟩⟩,⟨⟨Z706,Z4690,Z706,Z706⟩,⟨Z2026,(R Z5104 u86 86),Z2026,Z2026⟩,⟨(R u117 Z2787 117),Z5716,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3759,(R Z6921 u92 92),Z3759,Z3759⟩⟩,⟨⟨(R u117 Z1065 117),(R (R Z4809 u78 78) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2173,Z5234,Z2173,Z2173⟩,⟨(R u57 Z2950 57),(R (R Z5832 u45 45) u109 109),(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨(R Z4008 u78 78),(R (R Z7125 u47 47) u92 92),(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4018 u45 45) u78 78) u109 109),(R Z7159 u46 46),(R u1 Z9 1)⟩,⟨Z1088,(R Z4816 u78 78),Z1088,Z1088⟩,⟨Z2178,Z5257,Z2178,Z2178⟩,⟨(R u57 Z2955 57),(R (R Z5837 u45 45) u109 109),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4198,(R Z7337 u88 88),(R u65 Z202 65)⟩,⟨(R u95 (R u94 Z1475 94) 95),(R (R Z4918 u79 79) u86 86),(R u95 (R u94 Z1475 94) 95),(R u95 (R u94 Z1475 94) 95)⟩,⟨Z2292,(R (R Z5391 u45 45) u109 109),Z2292,Z2292⟩,⟨Z3323,(R Z6298 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z459,Z4418,(R (R Z7519 u47 47) u92 92),Z459⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z5015 u79 79),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u116 Z2693 116),Z5542,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3563,Z6759,Z3563,Z3563⟩⟩,⟨⟨(R (R Z729 u31 31) u47 47),Z4714,(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨Z2032,(R Z5111 u86 86),Z2032,Z2032⟩,⟨(R u53 Z2809 53),(R (R Z5729 u45 45) u109 109),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3775,(R (R Z6931 u64 64) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4058 u79 79),(R (R Z7187 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z1178 u88 88),(R (R (R Z4851 u45 45) u78 78) u109 109),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨(R Z2215 u47 47),(R (R Z5291 u45 45) u109 109),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3003 57),(R Z6014 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z258,(R Z4256 u91 91),(R (R (R Z7394 u46 46) u64 64) u128 128),Z258⟩,⟨(R u65 Z1692 65),(R Z4940 u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2444,(R Z5422 u91 91),Z2444,Z2444⟩,⟨Z3382,Z6425,Z3382,Z3382⟩⟩,⟨⟨Z517,(R (R Z4558 u45 45) u109 109),(R Z7620 u47 47),Z517⟩,⟨(R Z1946 u46 46),(R (R (R Z5034 u45 45) u79 79) u109 109),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u116 Z2716 116),(R (R Z5564 u45 45) u109 109),(R u116 Z2716 116),(R u116 Z2716 116)⟩,⟨Z3591,(R (R (R Z6792 u64 64) u80 80) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4746 u78 78) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2062,(R Z5148 u86 86),Z2062,Z2062⟩,⟨(R u117 Z2847 117),(R (R Z5765 u45 45) u109 109),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3826,(R (R Z6979 u47 47) u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4122 u86 86),(R (R Z7235 u47 47) u88 88),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1280 121),(R Z4872 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,Z5330,Z2238,Z2238⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z6110 u80 80),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4298,(R (R (R Z7431 u47 47) u80 80) u88 88),(R u4 Z335 4)⟩,⟨Z1762,(R (R Z4963 u79 79) u91 91),Z1762,Z1762⟩,⟨Z2491,(R (R (R Z5473 u45 45) u91 91) u109 109),Z2491,Z2491⟩,⟨Z3445,(R (R (R Z6529 u64 64) u92 92) u128 128),Z3445,Z3445⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4622 u45 45) u109 109),(R (R (R (R Z7684 u46 46) u64 64) u88 88) u128 128),(R u4 Z564 4)⟩,⟨Z1971,(R (R Z5058 u86 86) u91 91),Z1971,Z1971⟩,⟨(R u117 Z2741 117),Z5670,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3675,(R (R (R Z6838 u64 64) u92 92) u128 128),Z3675,Z3675⟩⟩,⟨⟨Z917,(R (R Z4764 u78 78) u86 86),Z917,Z917⟩,⟨Z2083,(R (R (R Z5170 u45 45) u86 86) u109 109),Z2083,Z2083⟩,⟨(R u57 Z2920 57),(R (R Z5789 u45 45) u109 109),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3864,(R (R Z7052 u64 64) u128 128),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4159 u45 45) u86 86) u109 109),(R Z7294 u80 80),(R u68 Z163 68)⟩,⟨(R Z1364 u31 31),(R Z4896 u78 78),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2271,Z5367,Z2271,Z2271⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z6229 u64 64) u128 128),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4362 u91 91),(R (R Z7475 u46 46) u80 80),(R u1 Z392 1)⟩,⟨Z1818,(R Z4996 u79 79),Z1818,Z1818⟩,⟨(R Z2581 u52 52),(R Z5497 u91 91),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3501,(R (R (R Z6706 u47 47) u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4646 u45 45) u109 109),(R (R (R Z7829 u46 46) u64 64) u128 128),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z2009,(R Z5081 u86 86),Z2009,Z2009⟩,⟨(R u53 Z2758 53),Z5695,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3718,Z6901,Z3718,Z3718⟩⟩,⟨⟨(R u68 Z999 68),(R Z4794 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2157 u46 46),(R Z5210 u91 91),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2939 121),(R (R Z5820 u45 45) u109 109),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3886,(R (R (R Z7081 u64 64) u80 80) u128 128),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4025 u78 78),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R Z1101 u30 30),(R Z4822 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2182,(R (R Z5269 u45 45) u109 109),Z2182,Z2182⟩,⟨(R u121 Z2975 121),Z5855,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4218,(R Z7347 u92 92),(R u65 Z212 65)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z4923 u79 79),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2386,(R (R Z5395 u45 45) u109 109),Z2386,Z2386⟩,⟨Z3335,(R Z6330 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z466,(R (R Z4482 u45 45) u109 109),(R Z7554 u47 47),Z466⟩,⟨(R u117 Z1903 117),(R Z5019 u79 79),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2699 116),Z5547,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3569,(R Z6768 u92 92),Z3569,Z3569⟩⟩,⟨⟨Z760,(R (R (R Z4733 u78 78) u79 79) u86 86),Z760,Z760⟩,⟨Z2040,(R Z5128 u86 86),Z2040,Z2040⟩,⟨(R u53 Z2819 53),Z5742,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3782,(R Z6938 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4082 u79 79),(R Z7195 u80 80),(R u65 Z34 65)⟩,⟨(R Z1203 u32 32),(R Z4856 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2221,Z5303,Z2221,Z2221⟩,⟨(R u57 Z3013 57),Z6036,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4274,(R (R Z7400 u80 80) u92 92),(R (R Z280 u78 78) u86 86)⟩,⟨Z1706,(R Z4945 u79 79),Z1706,Z1706⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z5430 u91 91),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3390,(R (R Z6446 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R Z543 u91 91),Z4568,(R (R (R Z7631 u47 47) u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1952,(R Z5040 u79 79),Z1952,Z1952⟩,⟨(R u53 Z2722 53),Z5573,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3596,(R Z6803 u47 47),Z3596,Z3596⟩⟩,⟨⟨Z864,(R (R Z4750 u78 78) u79 79),Z864,Z864⟩,⟨Z2067,(R Z5153 u86 86),Z2067,Z2067⟩,⟨Z2875,Z5769,Z2875,Z2875⟩,⟨Z3830,(R (R Z7021 u64 64) u128 128),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4129 u86 86) u91 91),(R Z7269 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1310 u30 30),(R (R (R Z4876 u45 45) u78 78) u109 109),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2242,Z5334,Z2242,Z2242⟩,⟨(R u116 Z3086 116),(R Z6154 u46 46),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u4 Z345 4),Z4312,(R (R Z7439 u80 80) u92 92),(R u4 Z345 4)⟩,⟨Z1771,(R Z4968 u79 79),Z1771,Z1771⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z5480 u91 91),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3458,(R (R Z6628 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4628 u45 45) u109 109),(R (R Z7719 u46 46) u92 92),(R u68 Z587 68)⟩,⟨Z1975,(R Z5064 u86 86),Z1975,Z1975⟩,⟨(R u117 Z2745 117),Z5676,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3684,(R Z6871 u47 47),Z3684,Z3684⟩⟩,⟨⟨Z942,(R Z4773 u78 78),Z942,Z942⟩,⟨(R u57 Z2097 57),(R Z5185 u86 86),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2927 57),(R (R Z5793 u45 45) u109 109),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3874,Z7062,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4166 u86 86),(R Z7301 u80 80),(R u68 Z167 68)⟩,⟨Z1403,(R Z4901 u78 78),Z1403,Z1403⟩,⟨Z2276,(R (R Z5374 u45 45) u109 109),Z2276,Z2276⟩,⟨(R u94 Z3203 94),Z6238,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u1 Z402 1),Z4382,(R (R (R Z7482 u64 64) u80 80) u128 128),(R u1 Z402 1)⟩,⟨(R u4 Z1831 4),(R Z5001 u79 79),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2602 116),(R Z5506 u91 91),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3530,Z6725,Z3530,Z3530⟩⟩,⟨⟨Z654,Z4650,(R (R (R Z7841 u47 47) u64 64) u128 128),Z654⟩,⟨Z2013,(R (R Z5088 u86 86) u91 91),Z2013,Z2013⟩,⟨(R u53 Z2762 53),Z5704,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3725,Z6909,Z3725,Z3725⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z4802 u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2162 u46 46),(R Z5221 u91 91),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2943 121),(R (R Z5824 u45 45) u109 109),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R Z3982 u78 78),(R Z7091 u46 46),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4033 u78 78),(R Z7176 u88 88),(R u65 Z21 65)⟩,⟨(R Z1153 u31 31),(R Z4839 u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2186,Z5276,Z2186,Z2186⟩,⟨(R u121 Z2979 121),Z5864,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4225,(R Z7373 u46 46),(R u65 Z219 65)⟩,⟨(R u94 (R (R Z1551 u78 78) u86 86) 94),(R Z4930 u79 79),(R u94 (R (R Z1551 u78 78) u86 86) 94),(R u94 (R (R Z1551 u78 78) u86 86) 94)⟩,⟨(R (R Z2396 u78 78) u109 109),Z5404,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3352,(R (R (R Z6345 u64 64) u80 80) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R Z488 u78 78),Z4502,(R Z7572 u88 88),(R Z488 u78 78)⟩,⟨(R Z1919 u109 109),(R Z5026 u79 79),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2704 116),Z5553,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3577,(R (R Z6778 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4737 u78 78) u79 79),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z2047,(R Z5133 u86 86),Z2047,Z2047⟩,⟨(R u117 Z2833 117),(R (R Z5753 u45 45) u109 109),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3787,(R (R Z6943 u47 47) u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4092 u45 45) u79 79) u109 109),(R (R Z7199 u47 47) u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1235,(R Z4862 u78 78),Z1235,Z1235⟩,⟨Z2225,(R Z5315 u91 91),Z2225,Z2225⟩,⟨(R u121 Z3027 121),(R Z6044 u80 80),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z303,(R (R Z4284 u45 45) u109 109),(R Z7415 u80 80),Z303⟩,⟨Z1726,(R Z4951 u79 79),Z1726,Z1726⟩,⟨Z2472,(R Z5453 u91 91),Z2472,Z2472⟩,⟨Z3418,(R (R (R Z6489 u64 64) u88 88) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z548 4),Z4582,(R (R Z7663 u46 46) u88 88),(R u4 Z548 4)⟩,⟨Z1961,(R Z5046 u79 79),Z1961,Z1961⟩,⟨(R u53 Z2729 53),Z5583,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3637,(R (R Z6817 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨Z885,(R (R Z4754 u78 78) u86 86),Z885,Z885⟩,⟨Z2073,(R Z5158 u86 86),Z2073,Z2073⟩,⟨(R Z2883 u64 64),Z5777,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3837,(R (R Z7030 u64 64) u128 128),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4142 u86 86),(R Z7279 u46 46),(R u4 Z150 4)⟩,⟨(R u94 Z1319 94),(R (R (R Z4880 u45 45) u78 78) u109 109),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2254,(R (R Z5355 u45 45) u109 109),Z2254,Z2254⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6168 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4330 u91 91),(R Z7462 u80 80),(R u4 Z352 4)⟩,⟨Z1803,(R Z4973 u79 79),Z1803,Z1803⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z5484 u45 45) u91 91) u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3469,(R (R Z6652 u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨Z611,(R (R Z4634 u45 45) u109 109),(R (R (R Z7726 u64 64) u92 92) u128 128),Z611⟩,⟨Z1984,(R Z5072 u86 86),Z1984,Z1984⟩,⟨(R u117 Z2750 117),(R (R Z5682 u45 45) u109 109),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3692,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3692,Z3692⟩⟩,⟨⟨(R Z969 u91 91),(R Z4783 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2123 121),Z5194,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2931 121),Z5798,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3878,(R (R Z7067 u64 64) u128 128),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4182 u86 86),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u68 Z171 68)⟩,⟨(R Z1420 u32 32),(R (R (R Z4906 u79 79) u86 86) u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2281,Z5378,Z2281,Z2281⟩,⟨(R (R Z3232 u47 47) u64 64),Z6274,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4392 u45 45) u109 109),(R Z7490 u92 92),(R u65 Z422 65)⟩,⟨(R u68 Z1851 68),(R Z5007 u79 79),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2633,Z5525,Z2633,Z2633⟩,⟨Z3536,(R Z6737 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4678,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z2023,(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),Z2023,Z2023⟩,⟨(R u117 Z2782 117),Z5712,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3730,(R (R Z6916 u64 64) u128 128),Z3730,Z3730⟩⟩,⟨⟨(R u53 Z1043 53),(R (R Z4806 u78 78) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2167,(R (R Z5227 u45 45) u109 109),Z2167,Z2167⟩,⟨(R u57 Z2947 57),(R (R Z5828 u45 45) u109 109),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z3990 u78 78) u91 91),(R (R Z7114 u46 46) u88 88),(R (R Z3990 u78 78) u91 91),(R (R Z3990 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4046 u78 78),Z7182,(R u65 Z25 65)⟩,⟨(R u95 Z1169 95),(R Z4845 u78 78),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2191,(R (R Z5287 u45 45) u109 109),Z2191,Z2191⟩,⟨Z2999,Z5966,Z2999,Z2999⟩⟩,⟨⟨Z249,Z4242,(R (R Z7387 u64 64) u128 128),Z249⟩,⟨(R u95 Z1594 95),(R Z4935 u79 79),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R Z2400 u78 78),Z5411,(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3359,(R Z6354 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z493,(R (R Z4524 u45 45) u109 109),(R (R (R Z7587 u64 64) u92 92) u128 128),Z493⟩,⟨Z1931,(R (R (R Z5030 u45 45) u79 79) u109 109),Z1931,Z1931⟩,⟨(R u116 Z2710 116),(R (R Z5560 u45 45) u109 109),(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3583,(R Z6785 u80 80),Z3583,Z3583⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4742 u78 78) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2058,(R Z5138 u86 86),Z2058,Z2058⟩,⟨(R u117 Z2843 117),(R (R Z5761 u45 45) u109 109),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3803,Z6965,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4098 u79 79),(R (R Z7214 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1268 121),(R Z4866 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,(R Z5321 u91 91),Z2233,Z2233⟩,⟨(R u121 Z3039 121),(R (R Z6100 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z329 u79 79),Z4289,(R (R (R Z7423 u80 80) u88 88) u92 92),(R Z329 u79 79)⟩,⟨Z1744,(R (R Z4956 u79 79) u91 91),Z1744,Z1744⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z5465 u45 45) u91 91) u109 109),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3427,(R Z6506 u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4589 u45 45) u109 109),(R (R Z7674 u46 46) u88 88),(R u4 Z557 4)⟩,⟨Z1966,(R Z5054 u79 79),Z1966,Z1966⟩,⟨(R u117 Z2737 117),Z5658,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3647,(R (R Z6826 u47 47) u88 88),Z3647,Z3647⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4759 u78 78) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2079,(R (R (R Z5166 u45 45) u86 86) u109 109),Z2079,Z2079⟩,⟨(R u57 Z2914 57),Z5782,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3858,(R Z7038 u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4154 u86 86),(R (R Z7286 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R Z1338 u92 92),(R Z4888 u78 78),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2267,Z5361,Z2267,Z2267⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6176 u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4346 u91 91),(R Z7468 u80 80),(R u68 Z373 68)⟩,⟨Z1814,(R Z4978 u79 79),Z1814,Z1814⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5488 u91 91),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3475,(R (R Z6686 u64 64) u128 128),Z3475,Z3475⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4642 u45 45) u109 109),(R Z7804 u46 46),(R Z625 u45 45)⟩,⟨(R Z2003 u47 47),(R Z5077 u86 86),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2754 53),(R (R Z5686 u45 45) u109 109),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3710,(R Z6886 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u4 Z978 4),(R Z4789 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2138,Z5202,Z2138,Z2138⟩,⟨(R u121 Z2935 121),Z5809,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3882,(R Z7074 u80 80),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z175,Z4190,(R Z7317 u47 47),Z175⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z4911 u79 79) u86 86),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2287,(R (R Z5382 u45 45) u109 109),Z2287,Z2287⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R Z6289 u64 64) u128 128),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u65 Z430 65),Z4406,(R (R Z7500 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u68 Z1859 68),(R Z5011 u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u116 Z2645 116),(R (R Z5534 u45 45) u109 109),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3546,(R Z6744 u46 46),Z3546,Z3546⟩⟩,⟨⟨Z707,Z4692,Z707,Z707⟩,⟨Z2027,(R Z5105 u86 86),Z2027,Z2027⟩,⟨(R Z2805 u86 86),(R (R Z5725 u45 45) u109 109),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3760,Z6924,Z3760,Z3760⟩⟩,⟨⟨(R u117 Z1067 117),(R (R Z4810 u78 78) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2174,Z5247,Z2174,Z2174⟩,⟨(R u57 Z2951 57),(R (R Z5833 u45 45) u109 109),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R Z4010 u78 78),(R (R (R Z7127 u64 64) u92 92) u128 128),(R Z4010 u78 78),(R Z4010 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29805 ok29805)
