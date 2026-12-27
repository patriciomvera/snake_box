import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s38745 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211535) (lf 7231979437793722482700) (lf 90117)) (node (lf 53328528793617) (lf 15436144742) (lf 53328528793617) (lf 53328528793617)) (node (lf 94905178124557991190806554) (lf 9150620975343705309214) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 9298122895628379537484) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793767374980) (lf 3342661) (lf 990876590349172756) (lf 7379454317793767374980)) (node (lf 7046766629) (lf 1035951068523839584) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115943860034904068) (lf 9297996778346138517550) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136905372803301) (lf 8855464093750886432854) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1204243) (lf 3416479) (lf 6493974574551758274586) (lf 1204243)) (node (lf 34637904994319) (lf 927843783054671900) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832738507) (lf 1144013269855010868) (lf 14832738507) (lf 14832738507)) (node (lf 8523735119) (lf 120956211978260) (lf 8523735119) (lf 8523735119))) (node (node (lf 32437673631771) (lf 963864887183458348) (lf 101166881374256) (lf 32437673631771)) (node (lf 33538930286629) (lf 783713202218582046) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973401623) (lf 131955086458956) (lf 5973401623) (lf 5973401623)) (node (lf 8523800663) (lf 1044959921273897028) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597575) (lf 3244315) (lf 5682272792713718054926) (lf 1597575)) (node (lf 2617548835) (lf 927853682350473292) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860077) (lf 9371756731943835041836) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731139018789) (lf 1144027563506171982) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 42333143932939) (lf 3539285) (lf 91269397528596) (lf 42333143932939)) (node (lf 3959791659) (lf 1144040758115811430) (lf 3959791659) (lf 3959791659)) (node (lf 118211393151171) (lf 9150503890549486485550) (lf 118211393151171) (lf 118211393151171)) (node (lf 892971) (lf 9298240000213807661152) (lf 892971) (lf 892971))) (node (node (lf 46732801187861) (lf 8926167047) (lf 118757591285786) (lf 46732801187861)) (node (lf 105015105904783) (lf 963882476215304220) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893197967) (lf 12482936890) (lf 13893197967) (lf 13893197967)) (node (lf 13577312605488510992432) (lf 1022420479841370138) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 33537051025421) (lf 12080021509) (lf 14765457464) (lf 33537051025421)) (node (lf 134702859493557) (lf 9371783745845017919518) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287348809) (lf 15435874388) (lf 53332287348809) (lf 53332287348809)) (node (lf 1121530463204868280) (lf 78074720927756) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1613957) (lf 3375405) (lf 990879888481452046) (lf 1613957)) (node (lf 125905692565667) (lf 1026933973664432206) (lf 125905692565667) (lf 125905692565667)) (node (lf 138551150149804) (lf 7896125292435443646508) (lf 138551150149804) (lf 138551150149804)) (node (lf 108203214782563847118798886) (lf 9298239990318203011150) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 43433863553039) (lf 3391845) (lf 107762072190996) (lf 43433863553039)) (node (lf 33538124898341) (lf 963857187447488540) (lf 33538124898341) (lf 33538124898341)) (node (lf 13490512069) (lf 9298167915131978907694) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 1022395190134030348) (lf 1663147) (lf 1663147))) (node (node (lf 118207768879251) (lf 783713205641134110) (lf 7969840204539308245024) (lf 118207768879251)) (node (lf 11216124826914660876304) (lf 126450682986524) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101173905) (lf 7896134307331279798330) (lf 15101173905) (lf 15101173905)) (node (lf 811059) (lf 1022413883442593828) (lf 811059) (lf 811059))) (node (node (lf 2214846487) (lf 12483338298) (lf 127556100358206) (lf 2214846487)) (node (lf 12819308695) (lf 8855355976573503766558) (lf 12819308695) (lf 12819308695)) (node (lf 1117015867454570696) (lf 138553498501216) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104597409980) (lf 5903651734897633214476) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 79791760605869320014184452) (lf 3211577) (lf 107761669537806) (lf 79791760605869320014184452)) (node (lf 127004935774371) (lf 139647037456468) (lf 127004935774371) (lf 127004935774371)) (node (lf 1144019321196232862) (lf 9371981911925203976236) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500754985) (lf 1080989262411497556) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1140973581) (lf 3457393) (lf 990879889018322966) (lf 1140973581)) (node (lf 130304007577765) (lf 11677319196) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 117659824472116) (lf 13893214411) (lf 13893214411)) (node (lf 16175177901) (lf 1022398488803180558) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972893717) (lf 1008893186875850782) (lf 6789194542823244169252) (lf 5972893717)) (node (lf 3959840803) (lf 1117018059967332380) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 8855446063959214129210) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 1044959919931719728) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014166282395) (lf 13825531982) (lf 105014166282395) (lf 105014166282395)) (node (lf 12416622761) (lf 1144001175227105310) (lf 12416622761) (lf 12416622761)) (node (lf 16980386013) (lf 139654889193596) (lf 16980386013) (lf 16980386013)) (node (lf 3326211) (lf 6789140486433576091660) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548875) (lf 3178773) (lf 7305793435686459179020) (lf 548875)) (node (lf 87046200935750735069642768) (lf 16107233392) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 103916399583387) (lf 9298239963929923944478) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890961569) (lf 9150593979034708475980) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1812062219) (lf 3260743) (lf 6789122476433113088020) (lf 1812062219)) (node (lf 11342766245) (lf 1135030260460388448) (lf 11342766245) (lf 11342766245)) (node (lf 1026930679425286276) (lf 117659421818926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899561) (lf 9371981935014948159574) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812127763) (lf 3539325) (lf 7305631313796454940698) (lf 1812127763)) (node (lf 91277957943849737030778894) (lf 13690830876) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13758931085) (lf 8855446060660679245876) (lf 13758931085) (lf 13758931085)) (node (lf 17114734831) (lf 1022401787874983958) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671579283) (lf 11678031918) (lf 990896383437815856) (lf 10671579283)) (node (lf 93091568025198314593337380) (lf 8486285987109820284958) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748119) (lf 13825114190) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164312) (lf 15235334214) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1335443) (lf 3178785) (lf 7305586271203111387150) (lf 1335443)) (node (lf 12013838499) (lf 1026932874287022156) (lf 12013838499) (lf 12013838499)) (node (lf 68723570810909) (lf 9371783753541599313964) (lf 68723570810909) (lf 68723570810909)) (node (lf 134705812644037) (lf 9298122896727891165262) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 80999653353768227677749252) (lf 3211609) (lf 7969822183543728963604) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 1144046255673950320) (lf 11745468587) (lf 11745468587)) (node (lf 7896134315035445444742) (lf 8412643134799017001006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811051) (lf 8855473108646722584676) (lf 811051) (lf 811051))) (node (node (lf 83418980840616371656237060) (lf 86870344319004) (lf 90170691190816) (lf 83418980840616371656237060)) (node (lf 8781505959783715651750) (lf 1117004865827602460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071970524325265550) (lf 126456320278586) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194289) (lf 1022407286104293408) (lf 16175194289) (lf 16175194289))) (node (node (lf 33537050976269) (lf 927840488210939956) (lf 107764756545596) (lf 33537050976269)) (node (lf 103915996881045) (lf 117658348077086) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426865737) (lf 17046683732) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007675) (lf 6493920523659648335884) (lf 1007675) (lf 1007675)))) (node (node (node (lf 581639) (lf 3457327) (lf 6936714440123032567822) (lf 581639)) (node (lf 125906229469349) (lf 1117005966212005966) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216705567) (lf 8855364991469339918380) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108608413863) (lf 1008923970718318676) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723237347941498886) (lf 3539301) (lf 118757188632596) (lf 81605370723237347941498886)) (node (lf 33538393350157) (lf 1080950779503951900) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646789) (lf 9150666020136072118318) (lf 1646789) (lf 1646789)) (node (lf 8389533805) (lf 1022405085738827788) (lf 8389533805) (lf 8389533805))) (node (node (lf 10671546515) (lf 10603446277) (lf 990896382364074016) (lf 10671546515)) (node (lf 132503030849705) (lf 1026938369496236060) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080987069697327304) (lf 9298086856935755857978) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 2007251) (lf 1022435873675477028) (lf 2007251) (lf 2007251))) (node (node (lf 17044242358287) (lf 927843786880041018) (lf 118760409858116) (lf 17044242358287)) (node (lf 12819161239) (lf 927828390294700062) (lf 12819161239) (lf 12819161239)) (node (lf 9150593986187843141784) (lf 136354743648356) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2089087) (lf 7305604284502109274124) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384583) (lf 3359035) (lf 14765113358) (lf 1384583)) (node (lf 11745419427) (lf 1026938371845161046) (lf 11745419427) (lf 11745419427)) (node (lf 13624713411) (lf 7600869301964008489006) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738633) (lf 1117019159478976596) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473613) (lf 3506547) (lf 6936768487716607623190) (lf 3288473613)) (node (lf 103915460010125) (lf 1026916379263352860) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198019) (lf 136351522422836) (lf 13893198019) (lf 13893198019)) (node (lf 16980484301) (lf 1022413881966198798) (lf 16980484301) (lf 16980484301))) (node (node (lf 10268893333) (lf 1080950779503951879) (lf 104464611000356) (lf 10268893333)) (node (lf 12550840499) (lf 1144040757645852700) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369429) (lf 8486529196882861523002) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852433461) (lf 1022420481854636088) (lf 7852433461) (lf 7852433461))) (node (node (lf 87421577519247) (lf 14362001413) (lf 87421577519247) (lf 87421577519247)) (node (lf 16711622809) (lf 8855401012569777553438) (lf 16711622809) (lf 16711622809)) (node (lf 6510272591) (lf 8855365009061525962828) (lf 6510272591) (lf 6510272591)) (node (lf 3383707) (lf 6936768482219049484300) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 990910674673270796) (lf 77978150488493595035746308)) (node (lf 123705863954585) (lf 16644104312) (lf 123705863954585) (lf 123705863954585)) (node (lf 855787295844221082) (lf 9372080983420424912926) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1859683) (lf 9150621000632472748108) (lf 1859683) (lf 1859683))) (node (node (lf 13624254603) (lf 3457357) (lf 7969714097152671875092) (lf 13624254603)) (node (lf 11879653541) (lf 1035953267681312868) (lf 11879653541) (lf 11879653541)) (node (lf 56630687948871) (lf 131953073193006) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052579048063144) (lf 9372062999808240975958) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14161191059) (lf 3441023) (lf 90170288537626) (lf 14161191059)) (node (lf 105015240155303) (lf 15033171996) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793800333) (lf 8855464075059188760628) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 1022435872735952918) (lf 16040911055) (lf 16040911055))) (node (node (lf 12550627475) (lf 963865983540641799) (lf 107763951239216) (lf 12550627475)) (node (lf 103916265447603) (lf 7896017198347805163550) (lf 103916265447603) (lf 103916265447603)) (node (lf 118761685926038) (lf 126457662455886) (lf 118761685926038) (lf 118761685926038)) (node (lf 13872496542763149099064) (lf 15235481688) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1089541) (lf 3178789) (lf 5903651735997144842254) (lf 1089541)) (node (lf 1351717) (lf 1144026464464650316) (lf 1351717) (lf 1351717)) (node (lf 139100906021045) (lf 117659287601196) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229124) (lf 9371954909019137376334) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 95117487743115) (lf 3162463) (lf 7969840197942238478356) (lf 95117487743115)) (node (lf 11745452195) (lf 1144052852743716988) (lf 11745452195) (lf 11745452195)) (node (lf 8486466157489704943750) (lf 1144009971320127534) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941731) (lf 9298276031209849946212) (lf 1941731) (lf 1941731))) (node (node (lf 98966046916740) (lf 1105948) (lf 7231916398394055458848) (lf 98966046916740)) (node (lf 8781505959233624260750) (lf 1026933971449659420) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101190345) (lf 139650460008506) (lf 15101190345) (lf 15101190345)) (node (lf 1085498367919587504) (lf 1022420480244023328) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10478020867438799912972) (lf 1008905281503756340) (lf 118759872987196) (lf 10478020867438799912972)) (node (lf 9002857885867424759972) (lf 131951999451166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048137830297584074776) (lf 131955757547606) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1711436586065756220) (lf 7231790286609372577804) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1630343) (lf 3309873) (lf 6936723447322287325198) (lf 1630343)) (node (lf 8412526037914533249156) (lf 117656670355540) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325087) (lf 1116987273641623596) (lf 12819325087) (lf 12819325087)) (node (lf 1044962122311188646) (lf 1117010363385823316) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 113811198697611) (lf 3228009) (lf 5903651740395191353366) (lf 113811198697611)) (node (lf 90673421238057828838834188) (lf 810742494416699420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1908937) (lf 7600896326860307644468) (lf 1908937) (lf 1908937)) (node (lf 7315693645) (lf 1022418279878557708) (lf 7315693645) (lf 7315693645))) (node (node (lf 7895918115861830975622) (lf 918821194328277022) (lf 8560172043696106668064) (lf 7895918115861830975622)) (node (lf 797232803100295312) (lf 1135024762163740700) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1080987069697294480) (lf 1116994970223018042) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1728691) (lf 1044959919260631078) (lf 1728691) (lf 1728691))) (node (node (lf 2080595983) (lf 963872583899070522) (lf 118760544075846) (lf 2080595983)) (node (lf 104465954029718) (lf 8486430102297896402974) (lf 104465954029718) (lf 104465954029718)) (node (lf 14832722075) (lf 136354877866086) (lf 14832722075) (lf 14832722075)) (node (lf 2089198) (lf 6051252709085342334988) (lf 2089198) (lf 2089198)))) (node (node (node (lf 1384581) (lf 3506491) (lf 82473304375316) (lf 1384581)) (node (lf 8486285992611741450374) (lf 1080981567373705302) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8338874188302428700867) (lf 9371756733043346669614) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807751488355205353373736) (lf 1144050653250650196) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11879456911) (lf 3408249) (lf 103364159832086) (lf 11879456911)) (node (lf 8707709976289488486564) (lf 12080021532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663115) (lf 9371864822732938641460) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 1022405086275698708) (lf 1957999) (lf 1957999))) (node (node (lf 10805780629) (lf 1134993976576671774) (lf 8560081975002093977638) (lf 10805780629)) (node (lf 1466531) (lf 1135043453861691420) (lf 1466531) (lf 1466531)) (node (lf 12544308436063486623764) (lf 9372026955618059157562) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549861) (lf 124809335242812) (lf 16980549861) (lf 16980549861))) (node (node (lf 7010483411371519295630) (lf 15033475168) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1531963) (lf 8855446048566051340318) (lf 1531963) (lf 1531963)) (node (lf 6510207007) (lf 963882476215369804) (lf 6510207007) (lf 6510207007)) (node (lf 3260681) (lf 96766418878476) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 127552744914956) (lf 1597573)) (node (lf 123156108132504) (lf 17046683653) (lf 123156108132504) (lf 123156108132504)) (node (lf 33539064504365) (lf 8412499018511429255212) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892579) (lf 9372026965513663807564) (lf 1892579) (lf 1892579))) (node (node (lf 11476885643) (lf 3391829) (lf 6493992585651732906004) (lf 11476885643)) (node (lf 15637815465) (lf 1117019159478976517) (lf 15637815465) (lf 15637815465)) (node (lf 98531217821735768226848774) (lf 7600977388355065577518) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9150666052578913616040) (lf 9371972933313251541088) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12013756563) (lf 86870344318983) (lf 990895282449776666) (lf 12013756563)) (node (lf 131404458762415) (lf 16643981340) (lf 131404458762415) (lf 131404458762415)) (node (lf 5302214727) (lf 9372026952319524274228) (lf 5302214727) (lf 5302214727)) (node (lf 16040714415) (lf 1022405086678351898) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143888236557) (lf 1035923578652311559) (lf 14765391920) (lf 18143888236557)) (node (lf 103915996995733) (lf 8855247890182446678046) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 139651802185806) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 5903597691702104670220) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 565253) (lf 3211559) (lf 6051252710184853962766) (lf 565253)) (node (lf 88255274378863047984037892) (lf 963883578881130574) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135011022429913260) (lf 131952938975276) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003074083391570215076) (lf 9371972923417646891086) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7527046280383705464964) (lf 3473761) (lf 990896381558767636) (lf 7527046280383705464964)) (node (lf 12550758539) (lf 10603446300) (lf 12550758539) (lf 12550758539)) (node (lf 7047028807) (lf 9371909855430677545006) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 9298276032309361573990) (lf 1958091) (lf 1958091))) (node (node (lf 84023517438318590189256710) (lf 123154228576284) (lf 7969822190140798730272) (lf 84023517438318590189256710)) (node (lf 62125695688721) (lf 1135020364117164060) (lf 62125695688721) (lf 62125695688721)) (node (lf 16174932113) (lf 8412634134196832010298) (lf 16174932113) (lf 16174932113)) (node (lf 974947) (lf 1022435873407041568) (lf 974947) (lf 974947))) (node (node (lf 34636831121435) (lf 1116991671687872519) (lf 107764890763326) (lf 34636831121435)) (node (lf 9002857885867424645268) (lf 7600977379558972555294) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136903762043081) (lf 125359358771296) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664527037) (lf 81373255860236) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 204817) (lf 3424565) (lf 103363622961166) (lf 204817)) (node (lf 56628003282983) (lf 131950455947348) (lf 56628003282983) (lf 56628003282983)) (node (lf 140200551866527) (lf 9150548925446248644652) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500755045) (lf 1080987063388209236) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 84672461881366) (lf 7600842263877932630150)) (node (lf 103915460059301) (lf 1008900880973791260) (lf 103915460059301) (lf 103915460059301)) (node (lf 5167996995) (lf 9371783757939645825076) (lf 5167996995) (lf 5167996995)) (node (lf 7315497005) (lf 1022425976460066828) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825410071) (lf 86870344761374) (lf 990910676015448096) (lf 3825410071)) (node (lf 1080961229026295952) (lf 1080987063388209180) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5704933443) (lf 8855401027962940342330) (lf 5704933443) (lf 5704933443)) (node (lf 8121131109) (lf 1022424879364341808) (lf 8121131109) (lf 8121131109))) (node (node (lf 4228112407) (lf 13690830853) (lf 1044956074325377112) (lf 4228112407)) (node (lf 66524279119897) (lf 9371873817837565493278) (lf 66524279119897) (lf 66524279119897)) (node (lf 14765605018) (lf 138554572243056) (lf 14765605018) (lf 14765605018)) (node (lf 3162371) (lf 7010483400919983849484) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646737) (lf 3350935) (lf 7010456383720266088468) (lf 1646737)) (node (lf 3825541159) (lf 1135024762902249558) (lf 3825541159) (lf 3825541159)) (node (lf 55531042054213) (lf 7896044228741662457902) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789404873) (lf 9150593984532266614870) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187981) (lf 3187075) (lf 107762206408726) (lf 1187981)) (node (lf 8707709976289488437388) (lf 1026919677798285340) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1495254455082893324) (lf 1008905279020630068) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7584210991) (lf 1022420479438716948) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563942553) (lf 11543814188) (lf 103365233573926) (lf 14563942553)) (node (lf 1482805) (lf 6641611579735509680158) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 117661435084876) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 1044959920871243838) (lf 8523817079) (lf 8523817079))) (node (node (lf 855771900802154638) (lf 15301910628) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 94905178124558541550665770) (lf 8855464062964560855070) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523538463) (lf 8265105227498765598796) (lf 8523538463) (lf 8523538463)) (node (lf 3195149) (lf 7231970430594467725324) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90119) (lf 3244303) (lf 990896381021896716) (lf 90119)) (node (lf 53328528777241) (lf 16107044869) (lf 53328528777241) (lf 53328528777241)) (node (lf 105016045559979) (lf 9298194927933650157598) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288929) (lf 9371909871923351961676) (lf 6510288929) (lf 6510288929))) (node (node (lf 1138699) (lf 3162439) (lf 8559982885914686996500) (lf 1138699)) (node (lf 3825606697) (lf 1080987064797626464) (lf 3825606697) (lf 3825606697)) (node (lf 125907840311491) (lf 112161863598126) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789388489) (lf 9150611998930776129622) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1543675923) (lf 3441021) (lf 6936696432321592819738) (lf 1543675923)) (node (lf 34637770743823) (lf 963872580610506780) (lf 34637770743823) (lf 34637770743823)) (node (lf 13758980237) (lf 8265105214304626065460) (lf 13758980237) (lf 13758980237)) (node (lf 8523735087) (lf 124809334915092) (lf 8523735087) (lf 8523735087))) (node (node (lf 10404098780955983101962) (lf 1008900883457245228) (lf 7010609521500759752752) (lf 10404098780955983101962)) (node (lf 33538930286613) (lf 7895990176750040891422) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 136353133035596) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798679) (lf 15235317828) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1204363) (lf 3277083) (lf 5903633721598635327502) (lf 1204363)) (node (lf 3422855203) (lf 963882479369502796) (lf 3422855203) (lf 3422855203)) (node (lf 68723570860061) (lf 102266124582956) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076773038304280644) (lf 8265105228598277226574) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 42333143965709) (lf 3359063) (lf 6936768486617095995412) (lf 42333143965709)) (node (lf 3959808043) (lf 1117024657037197319) (lf 3959808043) (lf 3959808043)) (node (lf 127007486173379) (lf 9371864819434403758126) (lf 127007486173379) (lf 127007486173379)) (node (lf 909411) (lf 9372026976508780085344) (lf 909411) (lf 909411))) (node (node (lf 83417800140907063963435012) (lf 117656670355463) (lf 14765211674) (lf 83417800140907063963435012)) (node (lf 105015105872015) (lf 1008918473160097820) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040714439) (lf 117660227125306) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792662171696) (lf 124809334964250) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 18143888187405) (lf 12080685108) (lf 127555697705016) (lf 18143888187405)) (node (lf 101716973625493) (lf 112160789856286) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 16107044948) (lf 66526963769431) (lf 66526963769431)) (node (lf 136904768684216) (lf 5682263784414951669772) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 122887) (lf 3440941) (lf 8560009904213916385294) (lf 122887)) (node (lf 125906229436579) (lf 1035941172919189582) (lf 125906229436579) (lf 125906229436579)) (node (lf 1564735) (lf 8855355984270085161004) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 9372026966613175435342) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 43433863667727) (lf 3424613) (lf 990900779605344276) (lf 43433863667727)) (node (lf 24741897609229) (lf 1008893184392282140) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646791) (lf 8855464071760653877294) (lf 1646791) (lf 1646791)) (node (lf 1071986468854513834) (lf 1022398488668962828) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10671562903) (lf 810734803271188510) (lf 990895282852429856) (lf 10671562903)) (node (lf 97318524526761) (lf 136347495596060) (lf 97318524526761) (lf 97318524526761)) (node (lf 16174915729) (lf 8412643141396086767674) (lf 16174915729) (lf 16174915729)) (node (lf 679987) (lf 1022418281489170468) (lf 679987) (lf 679987))) (node (node (lf 34636831121423) (lf 12483354682) (lf 8560181070686570725444) (lf 34636831121423)) (node (lf 12416508055) (lf 9150503881753393463326) (lf 12416508055) (lf 12416508055)) (node (lf 1008925627905540248) (lf 139653010145376) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 139104597278908) (lf 6493947545257412608012) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 1106053) (lf 3227961) (lf 108861181181966) (lf 1106053)) (node (lf 11745435815) (lf 1008923973201428566) (lf 11745435815) (lf 11745435815)) (node (lf 1597507) (lf 9372026947921477763116) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 1117018059967332436) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731791) (lf 3482023) (lf 8560009908611962896406) (lf 2214731791)) (node (lf 103915728511117) (lf 927837185984806940) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980291) (lf 123157382692916) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 1022399588314824718) (lf 16980484325) (lf 16980484325))) (node (node (lf 3825475609) (lf 1026907585385365534) (lf 96768029491236) (lf 3825475609)) (node (lf 3959840787) (lf 1144039658134208540) (lf 3959840787) (lf 3959840787)) (node (lf 1728707) (lf 9150593969139103825978) (lf 1728707) (lf 1728707)) (node (lf 8389566517) (lf 11811971120) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357582479) (lf 688133) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622745) (lf 8265105202209998159902) (lf 12416622745) (lf 12416622745)) (node (lf 16980353229) (lf 927853679062138956) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 7010501415318493364236) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 3195157) (lf 990899679556829196) (lf 286739)) (node (lf 10625756950164884652056) (lf 16643981317) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 105015911276699) (lf 9372026940224896368670) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304993) (lf 8855464088253328293964) (lf 15101304993) (lf 15101304993))) (node (node (lf 9597722763) (lf 3293511) (lf 6936696429023057936404) (lf 9597722763)) (node (lf 11879653543) (lf 1144037459580928096) (lf 11879653543) (lf 11879653543)) (node (lf 1026932878448541828) (lf 123156980039726) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803273) (lf 9150666042126304673878) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10134659219) (lf 3359103) (lf 7969714100451206758426) (lf 10134659219)) (node (lf 97318524510375) (lf 13825064988) (lf 97318524510375) (lf 97318524510375)) (node (lf 15906611405) (lf 9298167918430513791028) (lf 15906611405) (lf 15906611405)) (node (lf 16175194319) (lf 1022405086409916438) (lf 16175194319) (lf 16175194319))) (node (node (lf 102815008776331) (lf 11678048302) (lf 104465416306736) (lf 102815008776331)) (node (lf 93091568025198314593337364) (lf 9150368773764572102686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 117661569302606) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164280) (lf 124809335472216) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597587) (lf 3211553) (lf 7969669057857863204878) (lf 1597587)) (node (lf 11476983971) (lf 1035940073407561804) (lf 11476983971) (lf 11476983971)) (node (lf 68723570745373) (lf 112161729380396) (lf 68723570745373) (lf 68723570745373)) (node (lf 134705812644005) (lf 9371909873022863589454) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 81000833945388945089052676) (lf 3227993) (lf 101165002326036) (lf 81000833945388945089052676)) (node (lf 11611234467) (lf 1144046255808168048) (lf 11611234467) (lf 11611234467)) (node (lf 8486430125394151096454) (lf 9150512897748741242926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 9298194966416557129828) (lf 614443) (lf 614443))) (node (node (lf 810731505810817156) (lf 102263507337244) (lf 6936723457217891975200) (lf 810731505810817156)) (node (lf 8781442908838841073806) (lf 1144026463994478620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101190349) (lf 131953878499386) (lf 15101190349) (lf 15101190349)) (node (lf 16175177961) (lf 1022408385615937568) (lf 16175177961) (lf 16175177961))) (node (node (lf 10478020867438799962132) (lf 98964972666932) (lf 7969885255928744820796) (lf 10478020867438799962132)) (node (lf 134702859460773) (lf 123155906297886) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526426865689) (lf 123159664394326) (lf 66526426865689) (lf 66526426865689)) (node (lf 2072701) (lf 6789068428839538032652) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1171591) (lf 3211569) (lf 7305649321597894688782) (lf 1171591)) (node (lf 125906229502117) (lf 1135020364721520718) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216607263) (lf 9371873825534146887724) (lf 69823216607263) (lf 69823216607263)) (node (lf 131407143297191) (lf 1026938369496236116) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 96217938927759) (lf 3359079) (lf 1044956069761974292) (lf 96217938927759)) (node (lf 33538124849165) (lf 1116979577059786780) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270277) (lf 9372026949020989390894) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 1022407284762116108) (lf 7584194637) (lf 7584194637))) (node (node (lf 118208171532435) (lf 10604290078) (lf 8560145022098342395936) (lf 118208171532435)) (node (lf 132503030849681) (lf 1035945568885194780) (lf 132503030849681) (lf 132503030849681)) (node (lf 1008919579920498832) (lf 9371873833230728282170) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2007219) (lf 124809335046180) (lf 2007219) (lf 2007219))) (node (node (lf 34636696870935) (lf 102263507550266) (lf 1044956072983199812) (lf 34636696870935)) (node (lf 104465954128038) (lf 7896134291938117009438) (lf 104465954128038) (lf 104465954128038)) (node (lf 1117015867454455960) (lf 138553766936676) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8523800639) (lf 7969687071156861091852) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1646727) (lf 3391803) (lf 127552879132686) (lf 1646727)) (node (lf 127005338427555) (lf 1035945570965700694) (lf 127005338427555) (lf 127005338427555)) (node (lf 14161584323) (lf 8264952088618760306734) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738601) (lf 1144040757645852756) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288604689) (lf 3539315) (lf 96767089967126) (lf 3288604689)) (node (lf 130304812884133) (lf 1035923578652311580) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695947) (lf 138550545711156) (lf 1695947) (lf 1695947)) (node (lf 16980484269) (lf 1044959917650018318) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805780631) (lf 1080950781048127518) (lf 107763145932836) (lf 10805780631)) (node (lf 12148170915) (lf 1117024657037197340) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 8855464078357723643962) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980582645) (lf 124809335210040) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014032031895) (lf 14362386518) (lf 105014032031895) (lf 105014032031895)) (node (lf 136901614280873) (lf 9150548917749667250206) (lf 136901614280873) (lf 136901614280873)) (node (lf 8523620439) (lf 9150512914241415659596) (lf 8523620439) (lf 8523620439)) (node (lf 3178761) (lf 7231916387398939181068) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 118756651761676) (lf 1138821)) (node (lf 123705863954577) (lf 16912449541) (lf 123705863954577) (lf 123705863954577)) (node (lf 846779546229620890) (lf 95669054717996) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 827491) (lf 9298194953222417596492) (lf 827491) (lf 827491))) (node (node (lf 10403045515) (lf 3490125) (lf 990879888884105236) (lf 10403045515)) (node (lf 12416524453) (lf 1117018059967332359) (lf 12416524453) (lf 12416524453)) (node (lf 98530627489893313900199942) (lf 136351119769646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8855486620552901755048) (lf 9372081014206750490710) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403111059) (lf 3473791) (lf 91269800181786) (lf 10403111059)) (node (lf 97318524477583) (lf 15301640220) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629901) (lf 9150611980239078457396) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911023) (lf 124809334931478) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550627467) (lf 963865986829303854) (lf 8560181059691454447664) (lf 12550627467)) (node (lf 101716973740197) (lf 8264952079822667284510) (lf 101716973740197) (lf 101716973740197)) (node (lf 972895731106496662) (lf 131955220676686) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905641238745) (lf 127558584336488) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 106501) (lf 3195173) (lf 7010456380421731205134) (lf 106501)) (node (lf 55528894275619) (lf 1144026464598868044) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021037) (lf 123156845821996) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229092) (lf 8486529207877977800782) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 112711552835723) (lf 3244383) (lf 990895282047123476) (lf 112711552835723)) (node (lf 12550791339) (lf 1144052852877934716) (lf 12550791339) (lf 12550791339)) (node (lf 1646665) (lf 8265105211006091182126) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 9372063007504822370404) (lf 1941707) (lf 1941707))) (node (node (lf 98966248267908) (lf 113258623778844) (lf 7305703374689027883040) (lf 98966248267908)) (node (lf 1450033) (lf 1035941170838618140) (lf 1450033) (lf 1450033)) (node (lf 16174932169) (lf 7600977394952135344186) (lf 16174932169) (lf 16174932169)) (node (lf 974965) (lf 1022421579755667488) (lf 974965) (lf 974965))) (node (node (lf 1302559) (lf 1026919680013271092) (lf 14765490236) (lf 1302559)) (node (lf 9002857885867424759956) (lf 136350046027806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509769) (lf 136353804124246) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436586065690684) (lf 7969660049559096819724) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 139271) (lf 3162419) (lf 91268994875406) (lf 139271)) (node (lf 8412526040113556504708) (lf 117656804573268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325179) (lf 1144008871808499756) (lf 17114325179) (lf 17114325179)) (node (lf 1071983720075411622) (lf 1135024762163740756) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 113811198828687) (lf 3359083) (lf 7010456384819777716246) (lf 113811198828687)) (node (lf 97318390292645) (lf 837764092583575580) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638143177) (lf 837768492375031860) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 1022420478901846028) (lf 7315693613) (lf 7315693613))) (node (node (lf 1253401) (lf 927828393583034398) (lf 107762877497376) (lf 1253401)) (node (lf 1080961229026328744) (lf 1144031961552699420) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1080987069563076752) (lf 1144016568389894202) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 134155586912434) (lf 15235072038) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 4228112411) (lf 1080966174210916410) (lf 1044956073117417542) (lf 4228112411)) (node (lf 104465551376534) (lf 8855364983772758523934) (lf 104465551376534) (lf 104465551376534)) (node (lf 14161633435) (lf 138553901154406) (lf 14161633435) (lf 14161633435)) (node (lf 17114710206) (lf 6493974566855176880140) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 1646725) (lf 3522875) (lf 5903651739295679725588) (lf 1646725)) (node (lf 1384489) (lf 1117010364258517078) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 102266258800686) (lf 1613893) (lf 1613893)) (node (lf 132506789404901) (lf 8412724221582542372950) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1187983) (lf 3424633) (lf 990896381692985366) (lf 1187983)) (node (lf 8707655931444491223180) (lf 98961684070428) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 8265069185507607035956) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 1022407285298987028) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416393365) (lf 1144001175697211422) (lf 96768163708966) (lf 12416393365)) (node (lf 1466515) (lf 1144050653250650140) (lf 1466515) (lf 1466515)) (node (lf 102762974708232082422267924) (lf 9372062984415078187066) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549813) (lf 1044959920737026108) (lf 16980549813) (lf 16980549813))) (node (node (lf 720663361889681550) (lf 15033171975) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 34638710399003) (lf 9150593953745941037086) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523620383) (lf 1080976068271833164) (lf 8523620383) (lf 8523620383)) (node (lf 3293449) (lf 6936804511016068513804) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3293463) (lf 7010429358823966933006) (lf 1138823)) (node (lf 123156108132496) (lf 17046741118) (lf 123156108132496) (lf 123156108132496)) (node (lf 33539064504349) (lf 9371729710346070769708) (lf 33539064504349) (lf 33539064504349)) (node (lf 1859779) (lf 9372062994310682837068) (lf 1859779) (lf 1859779))) (node (node (lf 13624369291) (lf 3424597) (lf 7010501419716539875348) (lf 13624369291)) (node (lf 15637881001) (lf 1117019160351539302) (lf 15637881001) (lf 15637881001)) (node (lf 118211393167559) (lf 7896125293534955274286) (lf 118211393167559) (lf 118211393167559)) (node (lf 909421) (lf 8855473106447699329120) (lf 909421) (lf 909421))) (node (node (lf 14161240211) (lf 98964972404743) (lf 103364428267546) (lf 14161240211)) (node (lf 131403519221903) (lf 16912449564) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302181903) (lf 9372062981116543303732) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762097385646) (lf 1022407285701640218) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 33537319477275) (lf 1080959577141149742) (lf 127555160834096) (lf 33537319477275)) (node (lf 99517816152213) (lf 9297969747952281223198) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 14362001492) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905574121688) (lf 6051171644292049518604) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 1155205) (lf 3227943) (lf 6493974567954688507918) (lf 1155205)) (node (lf 88255274414894044227608580) (lf 963883579015348302) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 138551150198964) (lf 136350985551916) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892455) (lf 9150621001731984375886) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 3490145) (lf 8560145015501272629268) (lf 918828891447050372)) (node (lf 6862972516324592599178) (lf 918821190502694940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973286981) (lf 8486511175887282241582) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 9372063008604333998182) (lf 1958059) (lf 1958059))) (node (node (lf 10256777027746147745798) (lf 138547391594524) (lf 101165807632416) (lf 10256777027746147745798)) (node (lf 62125695672361) (lf 1144027563506122780) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101173961) (lf 9150503897146556252218) (lf 15101173961) (lf 15101173961)) (node (lf 974931) (lf 124809335013408) (lf 974931) (lf 974931))) (node (node (lf 2214846491) (lf 1135006071070359604) (lf 108864402407486) (lf 2214846491)) (node (lf 12819308723) (lf 7896125284738862252062) (lf 12819308723) (lf 12819308723)) (node (lf 136903762043033) (lf 126458870415456) (lf 136903762043033) (lf 136903762043033)) (node (lf 139104664395965) (lf 5903633720499123699724) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 335889) (lf 3473717) (lf 990896381156114446) (lf 335889)) (node (lf 10846892702916925472774) (lf 136348368306260) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12819226783) (lf 8486511174787770613804) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642343) (lf 1135030259721961556) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842271574581174406) (lf 3375473) (lf 7010483406417541988374) (lf 7600842271574581174406)) (node (lf 103915460059277) (lf 1026915279751708700) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167996939) (lf 112162266251316) (lf 5167996939) (lf 5167996939)) (node (lf 16175177957) (lf 124809334849548) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972893719) (lf 963857190602063902) (lf 118757993938976) (lf 5972893719)) (node (lf 1080961228892078224) (lf 1117015860944044060) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5704933395) (lf 9150548933142830039098) (lf 5704933395) (lf 5704933395)) (node (lf 8121131093) (lf 1022425978875985968) (lf 8121131093) (lf 8121131093))) (node (node (lf 4228112399) (lf 13691297868) (lf 14765719640) (lf 4228112399)) (node (lf 1405154423310975000) (lf 963857187447930910) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 120960373571738) (lf 139654083887216) (lf 120960373571738) (lf 120960373571738)) (node (lf 3195139) (lf 7969714092754625363980) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384601) (lf 3547567) (lf 7231817312605183361044) (lf 1384601)) (node (lf 7046766631) (lf 1144031962022789206) (lf 7046766631) (lf 7046766631)) (node (lf 55531042086981) (lf 8412553062806469427246) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404841) (lf 9298167937122211463254) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11879587985) (lf 3219847) (lf 108861718052886) (lf 11879587985)) (node (lf 1433647) (lf 1080962874132037660) (lf 1433647) (lf 1433647)) (node (lf 12249124496039062568972) (lf 1026919677798547508) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735143) (lf 1022421578950361108) (lf 8523735143) (lf 8523735143))) (node (node (lf 14564139161) (lf 11543830572) (lf 104464745218086) (lf 14564139161)) (node (lf 31339638579237) (lf 95668115193886) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401683) (lf 123158993305676) (lf 5973401683) (lf 5973401683)) (node (lf 8121147495) (lf 15235268670) (lf 8121147495) (lf 8121147495))) (node (node (lf 855771350710796430) (lf 15301927012) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178124558541550665754) (lf 9150611968144450551838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523472927) (lf 8486466156383682871372) (lf 8523472927) (lf 8523472927)) (node (lf 3244301) (lf 7969840193544191967244) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155659) (lf 3260687) (lf 8560145011103226118156) (lf 155659)) (node (lf 53328528777233) (lf 16107217008) (lf 53328528777233) (lf 53328528777233)) (node (lf 105016045559963) (lf 9371981904228622581790) (lf 105016045559963) (lf 105016045559963)) (node (lf 193520556769312) (lf 8486511192379956658252) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 1006739467) (lf 3211591) (lf 84672327663636) (lf 1006739467)) (node (lf 7046832169) (lf 1080987064931844192) (lf 7046832169) (lf 7046832169)) (node (lf 918844288368394372) (lf 113261375242286) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789388457) (lf 9298185951520720978006) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1812111379) (lf 3473789) (lf 7010483408616565243930) (lf 1812111379)) (node (lf 34637770711055) (lf 1008908577555300380) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 8855401024664405458996) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 1044959918052671508) (lf 7449731119) (lf 7449731119))) (node (node (lf 10404224881745549475850) (lf 1026915281966759980) (lf 7969840213335401267248) (lf 10404224881745549475850)) (node (lf 31339638464533) (lf 8264925058224903012382) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839052823) (lf 138552156323916) (lf 5839052823) (lf 5839052823)) (node (lf 2039929) (lf 1022435875957178438) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335435) (lf 3490077) (lf 6936651389728249266190) (lf 1335435)) (node (lf 11208532131) (lf 1008918475643289676) (lf 11208532131) (lf 11208532131)) (node (lf 33538661785629) (lf 7600896322462261133356) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678076773038304280612) (lf 8855401038958056620110) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 42334217707533) (lf 3424599) (lf 96766955749396) (lf 42334217707533)) (node (lf 3959775267) (lf 1135039056419192944) (lf 3959775267) (lf 3959775267)) (node (lf 127008023044291) (lf 927837186387722286) (lf 127008023044291) (lf 127008023044291)) (node (lf 909387) (lf 9372063005305799114848) (lf 909387) (lf 909387))) (node (node (lf 83418980732527781374738436) (lf 136348368306183) (lf 127553684439066) (lf 83418980732527781374738436)) (node (lf 131404458745999) (lf 1026932871938015260) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893165199) (lf 123157785346106) (lf 13893165199) (lf 13893165199)) (node (lf 16175194345) (lf 1044959918455324698) (lf 16175194345) (lf 16175194345))) (node (node (lf 33537319477269) (lf 12080701492) (lf 104466221613116) (lf 33537319477269)) (node (lf 134702591025317) (lf 113260301500446) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332425) (lf 16643981396) (lf 53332287332425) (lf 53332287332425)) (node (lf 1024123) (lf 5903624713299868942348) (lf 1024123) (lf 1024123)))) (node (node (node (lf 188423) (lf 3457325) (lf 87970459942926) (lf 188423)) (node (lf 99517413531813) (lf 1035941170838618119) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576082975) (lf 9150503889449974857772) (lf 34638576082975) (lf 34638576082975)) (node (lf 131407277777095) (lf 9372062995410194464846) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81604190059559036492267526) (lf 3457381) (lf 108861583835156) (lf 81604190059559036492267526)) (node (lf 33538393350181) (lf 1026907583170199580) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270279) (lf 9371972905825460846638) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 1022399588180606988) (lf 1941613) (lf 1941613))) (node (node (lf 118208171548823) (lf 837756401035460638) (lf 103364830920736) (lf 118208171548823)) (node (lf 97318524526737) (lf 138546787287068) (lf 97318524526737) (lf 97318524526737)) (node (lf 16175079625) (lf 8855364999165921312826) (lf 16175079625) (lf 16175079625)) (node (lf 111830139851395718072385586) (lf 1022420480512458788) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214846479) (lf 918836587491065914) (lf 108864805060676) (lf 2214846479)) (node (lf 12819259543) (lf 9298077834343338311710) (lf 12819259543) (lf 12819259543)) (node (lf 1117015867454570648) (lf 126459138850916) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 139104060407996) (lf 6936669403027247153164) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1187975) (lf 3277113) (lf 118756785979406) (lf 1187975)) (node (lf 127005338443943) (lf 1008923973335646294) (lf 127005338443943) (lf 127005338443943)) (node (lf 4765294659) (lf 9372062976718496792620) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 1144039658134208596) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288473615) (lf 3359091) (lf 87970996813846) (lf 3288473615)) (node (lf 130304812916909) (lf 963865983540641820) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679563) (lf 125356405981236) (lf 1679563) (lf 1679563)) (node (lf 15906676941) (lf 1022401787338113038) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972959257) (lf 1035914784640122910) (lf 101166076067876) (lf 5972959257)) (node (lf 11289668610479358230546) (lf 1080990361923141660) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1728659) (lf 9298167921729048674362) (lf 1728659) (lf 1728659)) (node (lf 7852564565) (lf 15235153968) (lf 7852564565) (lf 7852564565))) (node (node (lf 105014166282391) (lf 1089620) (lf 105014166282391) (lf 105014166282391)) (node (lf 16711622837) (lf 8412679154799943008286) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218701) (lf 7896134317226884448332) (lf 139103322218701) (lf 139103322218701)) (node (lf 3449251) (lf 90169349013516) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 3277077) (lf 107761535320076) (lf 548883)) (node (lf 10625756950164884619280) (lf 16644087928) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015911211163) (lf 9298275992726942973982) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272225) (lf 9371972922318135263308) (lf 15101272225) (lf 15101272225))) (node (node (lf 10403029131) (lf 3342663) (lf 7010483405318030360596) (lf 10403029131)) (node (lf 12416524455) (lf 1144037459715145824) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878649892996) (lf 125356003328046) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136905372803241) (lf 9298239994716249522262) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403094675) (lf 3383707) (lf 990879889286758426) (lf 10403094675)) (node (lf 105015240155307) (lf 688156) (lf 105015240155307) (lf 105015240155307)) (node (lf 14832738445) (lf 9371954894725486215220) (lf 14832738445) (lf 14832738445)) (node (lf 16175194287) (lf 1022413882503069718) (lf 16175194287) (lf 16175194287))) (node (node (lf 10671579275) (lf 927837185984806919) (lf 7305793455477668479024) (lf 10671579275)) (node (lf 93091568025196665124454420) (lf 98966650126366) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 123159127523406) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466033208) (lf 1044959922616074328) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597603) (lf 3244321) (lf 990874390923231246) (lf 1597603)) (node (lf 12013887651) (lf 1117004866700378188) (lf 12013887651) (lf 12013887651)) (node (lf 11658617006051033448476) (lf 113261241024556) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 128108474179749) (lf 8855446074954330406990) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000834017446539126980612) (lf 3277145) (lf 7010609506107596963860) (lf 81000834017446539126980612)) (node (lf 12550774955) (lf 1144050653720461432) (lf 12550774955) (lf 12550774955)) (node (lf 8486466154191170060422) (lf 9371873826633658515502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 9371981942711529554020) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 83572884127876) (lf 229381) (lf 91270202834976) (lf 83572884127876)) (node (lf 8781505959783715651726) (lf 113255335444508) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174932173) (lf 136351925076026) (lf 16174932173) (lf 16174932173)) (node (lf 16175177905) (lf 1022413883174158368) (lf 16175177905) (lf 16175177905))) (node (node (lf 10478020867438799962124) (lf 98961684070407) (lf 108864268189756) (lf 10478020867438799962124)) (node (lf 134702322458773) (lf 125354929586206) (lf 134702322458773) (lf 134702322458773)) (node (lf 103971162662587912732344344) (lf 125358687682646) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1711436586065756268) (lf 6936642381429482881036) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1237127) (lf 3244337) (lf 8560027918612425900046) (lf 1237127)) (node (lf 6641602578041397330052) (lf 1144027563976278094) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1432179320012783646) (lf 963864884029325356) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1071984270166999238) (lf 1035945568885194836) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 113810124972175) (lf 3424615) (lf 14765162516) (lf 113810124972175)) (node (lf 90673421238059478307651620) (lf 1134993975837704220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 9372062977818008420398) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 1022408384273760268) (lf 7584194605) (lf 7584194605))) (node (node (lf 14429642899) (lf 10603446279) (lf 104464342564896) (lf 14429642899)) (node (lf 132503030833321) (lf 1080981565829988380) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080977173958426768) (lf 963872580610719802) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 1859795) (lf 1044959919126413348) (lf 1859795) (lf 1859795))) (node (node (lf 2080595991) (lf 102263641767994) (lf 14765555780) (lf 2080595991)) (node (lf 104465954128022) (lf 8265069173412979130398) (lf 104465954128022) (lf 104465954128022)) (node (lf 14832787659) (lf 139653278580836) (lf 14832787659) (lf 14832787659)) (node (lf 8523735103) (lf 990876589812301836) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1187973) (lf 3440955) (lf 5903633724897170210836) (lf 1187973)) (node (lf 15503515811) (lf 1035945571099918422) (lf 15503515811) (lf 15503515811)) (node (lf 14161600707) (lf 8486313017503677579310) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642313) (lf 1117024657037197396) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731956877) (lf 3252619) (lf 7305757412386998288406) (lf 9731956877)) (node (lf 130304812884109) (lf 1135002771930857500) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893197963) (lf 139650057355316) (lf 13893197963) (lf 13893197963)) (node (lf 15906480301) (lf 15234875406) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416393367) (lf 1116979577932939294) (lf 14765293604) (lf 12416393367)) (node (lf 12148170899) (lf 1135039055815114780) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623812) (lf 9371972912422530613306) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712114405) (lf 1044959920468590648) (lf 16712114405) (lf 16712114405))) (node (node (lf 105014032031887) (lf 14362001415) (lf 105014032031887) (lf 105014032031887)) (node (lf 136901614280857) (lf 9298122870339612098590) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510272543) (lf 9298086866831360507980) (lf 6510272543) (lf 6510272543)) (node (lf 3211529) (lf 7305703363693911605260) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 1044956069225103372) (lf 1204357)) (node (lf 88521290481808) (lf 16912523388) (lf 88521290481808) (lf 88521290481808)) (node (lf 855786745484361882) (lf 7600842279266732589100) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 843875) (lf 9371981929517390020684) (lf 843875) (lf 843875))) (node (node (lf 11476787339) (lf 3457359) (lf 8560009907512451268628) (lf 11476787339)) (node (lf 15637749925) (lf 1144039658604183652) (lf 15637749925) (lf 15637749925)) (node (lf 98531217785703672605851654) (lf 138550143057966) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150634525732254580904) (lf 8486529217773582450784) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013723795) (lf 3506559) (lf 96767358402586) (lf 12013723795)) (node (lf 131403519221927) (lf 15435874332) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 9371972909123995729972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 1044959918186889238) (lf 17114718415) (lf 17114718415))) (node (node (lf 837756402512576650) (lf 1008901982968873006) (lf 108863462883376) (lf 837756402512576650)) (node (lf 101716973740181) (lf 8412526032412612132894) (lf 101716973740181) (lf 101716973740181)) (node (lf 118761685827734) (lf 136353267253326) (lf 118761685827734) (lf 118761685827734)) (node (lf 136905641238713) (lf 1859804) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 172037) (lf 3309861) (lf 990876589946519566) (lf 172037)) (node (lf 55528894341157) (lf 113258623828046) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971885) (lf 125355869110316) (lf 139100905971885) (lf 139100905971885)) (node (lf 8707908163813707907236) (lf 8855464089352839921742) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 774698310208405636) (lf 3318163) (lf 103364025614356) (lf 774698310208405636)) (node (lf 11745452171) (lf 810734797835190300) (lf 11745452171) (lf 11745452171)) (node (lf 4899528773) (lf 8412679163596036030510) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 9298240003512342544486) (lf 1941675) (lf 1941675))) (node (node (lf 1237015) (lf 8926167068) (lf 96767761055776) (lf 1237015)) (node (lf 62125695688749) (lf 1080977167783411740) (lf 62125695688749) (lf 62125695688749)) (node (lf 16175079631) (lf 7896125300132025040954) (lf 16175079631) (lf 16175079631)) (node (lf 958547) (lf 1022424878290599968) (lf 958547) (lf 958547))) (node (node (lf 18144022454295) (lf 1026919677798285319) (lf 127555966140476) (lf 18144022454295)) (node (lf 9002839869819446395028) (lf 138549069316126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930391) (lf 138552827412566) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020088513050675347516) (lf 990873291277369356) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 204807) (lf 3195187) (lf 96766553096206) (lf 204807)) (node (lf 8412526040113757855876) (lf 123154228576340) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 105015911243935) (lf 8265105209906579554348) (lf 105015911243935) (lf 105015911243935)) (node (lf 1908841) (lf 1144031961552699476) (lf 1908841) (lf 1908841))) (node (node (lf 6420178585566483398790) (lf 3457387) (lf 7305604289999667413014) (lf 6420178585566483398790)) (node (lf 103915728511147) (lf 11543085084) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663051) (lf 7896044232040197341236) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 1022421578413490188) (lf 8389501005) (lf 8389501005))) (node (node (lf 1677910037) (lf 927828389891653639) (lf 8560181050895361425440) (lf 1677910037)) (node (lf 8855234388183685070992) (lf 1026943867054456860) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728595) (lf 8265105217603160948794) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 1022418282294476848) (lf 2007157) (lf 2007157))) (node (node (lf 34636696838159) (lf 1144016568860000314) (lf 14765572166) (lf 34636696838159)) (node (lf 1515577) (lf 9150512888952648220702) (lf 1515577) (lf 1515577)) (node (lf 14765670602) (lf 139653412798566) (lf 14765670602) (lf 14765670602)) (node (lf 2089150) (lf 6789122472035066576908) (lf 2089150) (lf 2089150)))) (node (node (node (lf 1253521) (lf 3195197) (lf 6493947549655459119124) (lf 1253521)) (node (lf 2751782949) (lf 1117010364392734806) (lf 2751782949) (lf 2751782949)) (node (lf 46734412161093) (lf 7600896323561772761134) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835916005) (lf 8486511197877514797142) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10805715085) (lf 3449251) (lf 104463671476246) (lf 10805715085)) (node (lf 8707709976289488486540) (lf 963869282075574300) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1495254455082893380) (lf 8855364995867386429492) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 8523751535) (lf 1022413882368851988) (lf 8523751535) (lf 8523751535))) (node (node (lf 14563877013) (lf 1144001175831429150) (lf 8560118003799113007142) (lf 14563877013)) (node (lf 12550824099) (lf 1144052852273938460) (lf 12550824099) (lf 12550824099)) (node (lf 12544308434414017740820) (lf 113263388508236) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547829) (lf 12617277500) (lf 16443547829) (lf 16443547829))) (node (node (lf 855771900802187414) (lf 15033491552) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 34638576115755) (lf 9371954882630858309662) (lf 34638576115755) (lf 34638576115755)) (node (lf 8523538511) (lf 1117004865827668044) (lf 8523538511) (lf 8523538511)) (node (lf 3326217) (lf 101164465455116) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3326231) (lf 990873291411587086) (lf 1204359)) (node (lf 1008894837821472912) (lf 17046683655) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 68723570860085) (lf 98967589650476) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859747) (lf 963883575726997582) (lf 1859747) (lf 1859747))) (node (node (lf 7453250302387237781643) (lf 3473749) (lf 90169885884436) (lf 7453250302387237781643)) (node (lf 1400875) (lf 1117019159478976519) (lf 1400875) (lf 1400875)) (node (lf 127007486189767) (lf 8412634127599762243630) (lf 127007486189767) (lf 127007486189767)) (node (lf 893027) (lf 9371981940512506298464) (lf 893027) (lf 893027))) (node (node (lf 1220629) (lf 1105925) (lf 104463939911706) (lf 1220629)) (node (lf 105015105904807) (lf 17046683676) (lf 105015105904807) (lf 105015105904807)) (node (lf 12322920480632667160590) (lf 112162668904506) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1974385) (lf 1022413882771505178) (lf 1974385) (lf 1974385))) (node (node (lf 15944730714125) (lf 1116988373152940039) (lf 103366441533496) (lf 15944730714125)) (node (lf 103916265447589) (lf 102265185058846) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882133) (lf 15033172052) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905574121656) (lf 6493893502061884063756) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1220741) (lf 3260711) (lf 7010483402019495477262) (lf 1220741)) (node (lf 95119098552483) (lf 1008919575154917454) (lf 95119098552483) (lf 95119098552483)) (node (lf 138551150198956) (lf 138550008840236) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731273252903) (lf 9371981930616901648462) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828891648401540) (lf 3514795) (lf 104463537258516) (lf 918828891648401540)) (node (lf 1417261) (lf 927828389891653660) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 8855446057362144362542) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 9298276037806919712880) (lf 1859787) (lf 1859787))) (node (node (lf 10256777031044749778950) (lf 139646903238684) (lf 7010609512704666730528) (lf 10256777031044749778950)) (node (lf 11215841098488869093392) (lf 117653516222492) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16174915785) (lf 9371864826031473524794) (lf 16174915785) (lf 16174915785)) (node (lf 974899) (lf 1044959918857977888) (lf 974899) (lf 974899))) (node (node (lf 18144022421519) (lf 1144013270325116980) (lf 118760007204926) (lf 18144022421519)) (node (lf 12416606359) (lf 8412634118803669221406) (lf 12416606359) (lf 12416606359)) (node (lf 136904298930377) (lf 131956428636256) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104127525053) (lf 7010438364923710062604) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 598033) (lf 3522869) (lf 104463134605326) (lf 598033)) (node (lf 88859811084653856798556166) (lf 136347495596039) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325167) (lf 8855464070661142249516) (lf 17114325167) (lf 17114325167)) (node (lf 62129454243913) (lf 1144037459110920276) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7600842271574514024582) (lf 3408241) (lf 7305631311597431685142) (lf 7600842271574514024582)) (node (lf 103915728511141) (lf 1080958476085461020) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214723) (lf 113261777895476) (lf 5302214723) (lf 5302214723)) (node (lf 16980517101) (lf 1044959917515800588) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214797333) (lf 963857187447488519) (lf 14765260832) (lf 2214797333)) (node (lf 1466419) (lf 1035953265466703900) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 9371909862027747311674) (lf 1761491) (lf 1761491)) (node (lf 8121131061) (lf 1022435874480783408) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521357615255) (lf 13825064965) (lf 127557845188696) (lf 88521357615255)) (node (lf 11511308765289616048152) (lf 1080950779504394270) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14094516378) (lf 138555109113976) (lf 14094516378) (lf 14094516378)) (node (lf 3227907) (lf 990879888347234316) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1646745) (lf 3195205) (lf 7305604288900155785236) (lf 1646745)) (node (lf 3288670245) (lf 1026943869269082208) (lf 3288670245) (lf 3288670245)) (node (lf 97926090784102505085681668) (lf 8486340039101441851438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136904835915977) (lf 9371954913417183887446) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1319057) (lf 3375485) (lf 14765178902) (lf 1319057)) (node (lf 34637904994343) (lf 1144013269854748700) (lf 34637904994343) (lf 34637904994343)) (node (lf 1495254455082844172) (lf 1080962874132299828) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7449927759) (lf 1022424877485293588) (lf 7449927759) (lf 7449927759))) (node (node (lf 7969822190145161576596) (lf 918828890909671468) (lf 1044956070969933862) (lf 7969822190145161576596)) (node (lf 31339638579221) (lf 7527055295275178770462) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973401671) (lf 125358016593996) (lf 5973401671) (lf 5973401671)) (node (lf 8121147479) (lf 1022435875822960708) (lf 8121147479) (lf 8121147479))) (node (node (lf 1318945) (lf 15435874309) (lf 1318945) (lf 1318945)) (node (lf 94905178124558541550600218) (lf 9298185920734395400222) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1576329145255379022) (lf 8855401037858544992332) (lf 1576329145255379022) (lf 1576329145255379022)) (node (lf 3260685) (lf 990895281510252556) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 286731) (lf 3326223) (lf 104463000387596) (lf 286731)) (node (lf 10625473221738958618640) (lf 16107044871) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 103916399648923) (lf 9150666011339979096094) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305049) (lf 8855446073854818779212) (lf 15101305049) (lf 15101305049))) (node (node (lf 1812045835) (lf 3227975) (lf 6493974571253223391252) (lf 1812045835)) (node (lf 7046897705) (lf 1135030260326170720) (lf 7046897705) (lf 7046897705)) (node (lf 8412634141899923931268) (lf 11677630510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 9150621006130030886998) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3422724115) (lf 3506557) (lf 7231844337501482516506) (lf 3422724115)) (node (lf 91277957943850287122169894) (lf 1080966172666970140) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832738501) (lf 8486511179185817124916) (lf 14832738501) (lf 14832738501)) (node (lf 16175194343) (lf 15234924564) (lf 16175194343) (lf 16175194343))) (node (node (lf 102815008776339) (lf 1144008872278605868) (lf 103365904662576) (lf 102815008776339)) (node (lf 33538661720085) (lf 8412499010814847860766) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511405016791359471638) (lf 139651667968076) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66527500640313) (lf 124809335324742) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1597579) (lf 3522845) (lf 7010438366023221690382) (lf 1597579)) (node (lf 11476967587) (lf 1026932874152804428) (lf 11476967587) (lf 11476967587)) (node (lf 68723570810925) (lf 8412553061706957799468) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076771388835266596) (lf 9150548944137946316878) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 42334217805837) (lf 3178841) (lf 6936804515414115024916) (lf 42334217805837)) (node (lf 3959775243) (lf 1135039056553410672) (lf 3959775243) (lf 3959775243)) (node (lf 127008023109831) (lf 8265069182209072152622) (lf 127008023109831) (lf 127008023109831)) (node (lf 909355) (lf 9372081019704308629600) (lf 909355) (lf 909355))) (node (node (lf 83418980840614172431630340) (lf 139646903238663) (lf 7010501426313609642016) (lf 83418980840614172431630340)) (node (lf 7010555477762724118670) (lf 1080976068271767580) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040714383) (lf 125356808634426) (lf 16040714383) (lf 16040714383)) (node (lf 132507192074417) (lf 15234973722) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 33537319477261) (lf 918833288956182580) (lf 990899682778054716) (lf 33537319477261)) (node (lf 134702591025301) (lf 10603888670) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769429) (lf 16912449620) (lf 66526963769429) (lf 66526963769429)) (node (lf 1040507) (lf 6051198665889813790732) (lf 1040507) (lf 1040507)))) (node (node (node (lf 319495) (lf 3522861) (lf 6125057700878335901710) (lf 319495)) (node (lf 125905692598437) (lf 1080977169192976462) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705583) (lf 9298077842039919706156) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777063) (lf 9372081009808703979598) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370651179753903570950) (lf 3506533) (lf 990910675210141716) (lf 81605370651179753903570950)) (node (lf 26941055082509) (lf 1035914782559158300) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 9150620984139798331438) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 1022401787203895308) (lf 7584194661) (lf 7584194661))) (node (node (lf 14429659287) (lf 837756401169678366) (lf 7231979448788838760480) (lf 14429659287)) (node (lf 132503030849709) (lf 139646433132572) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175079569) (lf 9150512904345811009594) (lf 16175079569) (lf 16175079569)) (node (lf 2007267) (lf 1022424878559035428) (lf 2007267) (lf 2007267))) (node (node (lf 4228128799) (lf 927843786745823290) (lf 8560262135479863541828) (lf 4228128799)) (node (lf 12013854871) (lf 9371864810638310735902) (lf 12013854871) (lf 12013854871)) (node (lf 1117012018962432152) (lf 131956697071716) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1139544861982818492) (lf 7010456379322219577356) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1253511) (lf 3309881) (lf 1044956069359321102) (lf 1253511)) (node (lf 15503532199) (lf 1026938371710943318) (lf 15503532199) (lf 15503532199)) (node (lf 13356277955) (lf 98967723868206) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227497) (lf 1080990361923141716) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731789) (lf 3424627) (lf 91269531746326) (lf 2214731789)) (node (lf 130304007577741) (lf 1008901980485435420) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 131953475846196) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 1022405085873045518) (lf 15906676909) (lf 15906676909))) (node (node (lf 5973155865) (lf 1080950780913909790) (lf 103365099356196) (lf 5973155865)) (node (lf 1482931) (lf 1117019159478976540) (lf 1482931) (lf 1482931)) (node (lf 48933972369477) (lf 9371954898024021098554) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852564533) (lf 11812167728) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014166282383) (lf 1106004) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711622825) (lf 8486466131094915432478) (lf 16711622825) (lf 16711622825)) (node (lf 138553499295948) (lf 8486430127586663841868) (lf 138553499295948) (lf 138553499295948)) (node (lf 3514795) (lf 6936723446222775697420) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3293461) (lf 108861046964236) (lf 548899)) (node (lf 10625756950164750401552) (lf 16643981319) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 855787295844221098) (lf 9372062969021915398174) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709823844512) (lf 8855473095452583051340) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 11476770955) (lf 3440973) (lf 7231844334202947633172) (lf 11476770955)) (node (lf 15637749927) (lf 1035953267547095140) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 126455514972206) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063176) (lf 9372026971011221946454) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013707411) (lf 3408255) (lf 87971265249306) (lf 12013707411)) (node (lf 97318524510351) (lf 14362001436) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906480269) (lf 8486529193584326639668) (lf 15906480269) (lf 15906480269)) (node (lf 17114718439) (lf 1022425977131155478) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550660251) (lf 95666437783598) (lf 8560172052492199690288) (lf 12550660251)) (node (lf 93091568025198314593222676) (lf 7600869293167915466782) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118761685926086) (lf 125358150811726) (lf 118761685926086) (lf 118761685926086)) (node (lf 113643491687329514818043960) (lf 14496325720) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 7158066364012550996100) (lf 3277089) (lf 82472901722126) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 1117004866834595916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399665325) (lf 11543412780) (lf 103916399665325) (lf 103916399665325)) (node (lf 134705543946405) (lf 9150593980134220103758) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 81000834017453136398098436) (lf 3342681) (lf 7231970434992514236436) (lf 81000834017453136398098436)) (node (lf 11611234443) (lf 1144050653250650119) (lf 11611234443) (lf 11611234443)) (node (lf 8486466157489772093574) (lf 1035923578652622894) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 9372026978707803340900) (lf 1958125) (lf 1958125))) (node (node (lf 810731505810817156) (lf 1089564) (lf 6936768493214165762080) (lf 810731505810817156)) (node (lf 8781505959783715618958) (lf 1008919572671741980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893214353) (lf 138550948364346) (lf 13893214353) (lf 13893214353)) (node (lf 16175145137) (lf 1022418281220735008) (lf 16175145137) (lf 16175145137))) (node (node (lf 10478020865789331144716) (lf 963869285229969460) (lf 990910677894496316) (lf 10478020865789331144716)) (node (lf 6936804533563976614036) (lf 126454441230366) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048106303450790821912) (lf 126458199326806) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14020088513050675347516) (lf 7010429357724455305228) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1368199) (lf 3260721) (lf 90169483231246) (lf 1368199)) (node (lf 8412490009117514285188) (lf 1144027564110495822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325103) (lf 1080958476085788716) (lf 12819325103) (lf 12819325103)) (node (lf 1071984270166999206) (lf 1080981565829988436) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 113810124955787) (lf 3457383) (lf 127553281785876) (lf 113810124955787)) (node (lf 90673421238059478307651596) (lf 1144001175226662940) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1777865) (lf 102266661453876) (lf 1777865) (lf 1777865)) (node (lf 8389501029) (lf 1022413881831981068) (lf 8389501029) (lf 8389501029))) (node (node (lf 14429708439) (lf 10604306462) (lf 7305793446681575456800) (lf 14429708439)) (node (lf 132503030833297) (lf 1117010363385823260) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069697327248) (lf 1008908577555513402) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1859763) (lf 15235055652) (lf 1859763) (lf 1859763))) (node (node (lf 34636696870927) (lf 963872583764852794) (lf 127556503011396) (lf 34636696870927)) (node (lf 101167016493206) (lf 8412643126002923978782) (lf 101167016493206) (lf 101167016493206)) (node (lf 14832787611) (lf 131956831289446) (lf 14832787611) (lf 14832787611)) (node (lf 14093884496544902529086) (lf 84671790792716) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1253509) (lf 3473723) (lf 7305586274501646270484) (lf 1253509)) (node (lf 15503581351) (lf 1080981567239487574) (lf 15503581351) (lf 15503581351)) (node (lf 14161633475) (lf 9297969756748374245422) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642281) (lf 1144046255204073556) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10805715087) (lf 3375481) (lf 7969840199041750106134) (lf 10805715087)) (node (lf 6936768500368374268044) (lf 837768490630152220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663171) (lf 8855355988668131672116) (lf 1663171) (lf 1663171)) (node (lf 9298240007367613317292) (lf 1022401787740766228) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14563877015) (lf 1134993976442454046) (lf 6789194543922755797030) (lf 14563877015)) (node (lf 1532083) (lf 1144046255204073500) (lf 1532083) (lf 1532083)) (node (lf 12544182333624451366932) (lf 9150666026733141884986) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712114357) (lf 15235219512) (lf 16712114357) (lf 16712114357))) (node (node (lf 105014031999119) (lf 14362402902) (lf 105014031999119) (lf 105014031999119)) (node (lf 1116994424494424216) (lf 9371909846634584522782) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8523620431) (lf 9371873843126332932172) (lf 8523620431) (lf 8523620431)) (node (lf 3227913) (lf 990888684440387596) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 14765096972) (lf 1335429)) (node (lf 1008894837821472912) (lf 16912449543) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1548349) (lf 7895990184446622285868) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 9150666036628746534988) (lf 1876195) (lf 1876195))) (node (node (lf 13624270987) (lf 3375445) (lf 87970862596116) (lf 13624270987)) (node (lf 12416589993) (lf 1144039658738401380) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821732469624815622) (lf 139649654702126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579047833768) (lf 8855464099248444571744) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14161207443) (lf 3539327) (lf 101165404979226) (lf 14161207443)) (node (lf 105015240155279) (lf 16107044892) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 9371981916323250487348) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 15234940950) (lf 17114718383) (lf 17114718383))) (node (node (lf 18143888236565) (lf 1008901983103090734) (lf 118759067680816) (lf 18143888236565)) (node (lf 103915996995749) (lf 8486313008707584557086) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211594469526) (lf 138552290541646) (lf 118211594469526) (lf 118211594469526)) (node (lf 136905641107641) (lf 15571116136) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 303109) (lf 3162407) (lf 84671925010446) (lf 303109)) (node (lf 88253503491431971867082756) (lf 113258758045774) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916332548268) (lf 126455380754476) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003056068993060733092) (lf 9150611994532729618510) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 918813498284261508) (lf 3342687) (lf 7231979442191768993812) (lf 918813498284261508)) (node (lf 12550758563) (lf 837756396002066460) (lf 12550758563) (lf 12550758563)) (node (lf 5973286983) (lf 9150548926545760272430) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 9372026979807314968678) (lf 1958115) (lf 1958115))) (node (node (lf 10256524826167014998022) (lf 117656804573212) (lf 6936804522011184791584) (lf 10256524826167014998022)) (node (lf 62125695688745) (lf 1117005965339246620) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101190289) (lf 8265060181606887161914) (lf 15101190289) (lf 15101190289)) (node (lf 958515) (lf 1022425977802244128) (lf 958515) (lf 958515))) (node (node (lf 18144022454287) (lf 1035926879268028468) (lf 990899682912272446) (lf 18144022454287)) (node (lf 9002857884217955877012) (lf 139648580960286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509721) (lf 139652339056726) (lf 123709622509721) (lf 123709622509721)) (node (lf 1711436585663037500) (lf 8559955859918876213260) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 335879) (lf 3375413) (lf 101164599672846) (lf 335879)) (node (lf 1368103) (lf 126452763508820) (lf 1368103) (lf 1368103)) (node (lf 140200551866543) (lf 8855401020266358947884) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243941) (lf 1035951066443415636) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7600770206283894702214) (lf 3506539) (lf 990876590483390486) (lf 7600770206283894702214)) (node (lf 97318390292621) (lf 927836086473162780) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 8264979113515059462196) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 1022424876948422668) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214797335) (lf 927828393717252126) (lf 108862389141536) (lf 2214797335)) (node (lf 1080961229026328720) (lf 1035951066443415580) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839167571) (lf 8412679170193105797178) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 1022420481317765168) (lf 8389599349) (lf 8389599349))) (node (node (lf 2080563215) (lf 1144016568994218042) (lf 127556637229126) (lf 2080563215)) (node (lf 66524279119913) (lf 9298086841542593069086) (lf 66524279119913) (lf 66524279119913)) (node (lf 14765670554) (lf 136355548954736) (lf 14765670554) (lf 14765670554)) (node (lf 17114710206) (lf 6936696424625011425292) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 1384593) (lf 3277119) (lf 6936669407425293664276) (lf 1384593)) (node (lf 3288670247) (lf 1135024762768031830) (lf 3288670247) (lf 3288670247)) (node (lf 55530505183301) (lf 837765193840148526) (lf 55530505183301) (lf 55530505183301)) (node (lf 136905372803303) (lf 8855446079352376918102) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11879456909) (lf 3473785) (lf 8560172038198548529174) (lf 11879456909)) (node (lf 8707709974640019669132) (lf 1008905279020367900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1495237412451287052) (lf 9371873829932193398836) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584211023) (lf 1022418280415428628) (lf 7584211023) (lf 7584211023))) (node (node (lf 12416458905) (lf 11543085061) (lf 101166210285606) (lf 12416458905)) (node (lf 12550824083) (lf 94568603549726) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486509076) (lf 13690896460) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1135043461982748852) (lf 15235252284) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 855771900802187406) (lf 15301640197) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 34638576115739) (lf 8486529181489698734110) (lf 34638576115739) (lf 34638576115739)) (node (lf 5839118367) (lf 1144026463994544204) (lf 5839118367) (lf 5839118367)) (node (lf 3178765) (lf 7010609501709550452748) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335431) (lf 3162395) (lf 81373390077966) (lf 1335431)) (node (lf 123156108083344) (lf 17046757502) (lf 123156108083344) (lf 123156108083344)) (node (lf 33539064438813) (lf 8264952087519248678956) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 1080977167783460942) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3490133) (lf 6936723450620822208532) (lf 1155085)) (node (lf 3154485291) (lf 1117019160485757030) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 8486421103894734667822) (lf 127008023060679) (lf 127008023060679)) (node (lf 893003) (lf 9150666047623862812768) (lf 893003) (lf 893003))) (node (node (lf 46731190542357) (lf 1089543) (lf 990910675612794906) (lf 46731190542357)) (node (lf 96218744414351) (lf 927853678659469340) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893198023) (lf 113262180548666) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792662171752) (lf 1022418280818081818) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 33537051025429) (lf 1144009971924451374) (lf 108863999754296) (lf 33537051025429)) (node (lf 103916265447573) (lf 8412553054010376405022) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603545) (lf 15301640276) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905573990584) (lf 990869992742436876) (lf 136905573990584) (lf 136905573990584)))) (node (node (node (lf 1351813) (lf 3309863) (lf 7969714093854136991758) (lf 1351813)) (node (lf 99517413499043) (lf 1008919575289135182) (lf 99517413499043) (lf 99517413499043)) (node (lf 1135011022429913260) (lf 139649520484396) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798918) (lf 9150666037728258162766) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1171471) (lf 3375461) (lf 990899680093700116) (lf 1171471)) (node (lf 26941055131661) (lf 86867055984668) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047159881) (lf 9150593962542034059310) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 9372081028500401651824) (lf 1859755) (lf 1859755))) (node (node (lf 10268893331) (lf 774706006252159006) (lf 7231970441589584003104) (lf 10268893331)) (node (lf 11216124826914795094032) (lf 123151745450012) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16175079629) (lf 927843783457488954) (lf 16175079629) (lf 16175079629)) (node (lf 1007667) (lf 15235022880) (lf 1007667) (lf 1007667))) (node (node (lf 34636831121431) (lf 12482723845) (lf 14765506622) (lf 34636831121431)) (node (lf 12819308711) (lf 8486421095098641645598) (lf 12819308711) (lf 12819308711)) (node (lf 136904298930329) (lf 136354475212896) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104597410012) (lf 82472767504396) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 598057) (lf 3178809) (lf 990899679691046926) (lf 598057)) (node (lf 10847144904496058220550) (lf 139646903238740) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 17114325151) (lf 9150620983040286703660) (lf 17114325151) (lf 17114325151)) (node (lf 62129454243881) (lf 1035953265466703956) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1187857) (lf 3441009) (lf 7969714098252183502870) (lf 1187857)) (node (lf 97318390243469) (lf 1135001672419213340) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214667) (lf 12080283700) (lf 5302214667) (lf 5302214667)) (node (lf 16175177933) (lf 15234859020) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825410069) (lf 963857190736281630) (lf 127554087092256) (lf 3825410069)) (node (lf 3959857203) (lf 1080989262411497500) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 8412724206189379584058) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 124809335144496) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521357615247) (lf 13825515598) (lf 15571058792) (lf 88521357615247)) (node (lf 1405189058262794264) (lf 1134993975838146590) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 15101305037) (lf 139654620758136) (lf 15101305037) (lf 15101305037)) (node (lf 3260675) (lf 87970325725196) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646761) (lf 3227973) (lf 7969687075554907602964) (lf 1646761)) (node (lf 3825541157) (lf 1026943869403299936) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 9150422825756193669166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915945) (lf 8486529212276024311894) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1450129) (lf 3391869) (lf 127553416003606) (lf 1450129)) (node (lf 26941189316623) (lf 12482723868) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980293) (lf 1116991671688134708) (lf 13758980293) (lf 13758980293)) (node (lf 7449927727) (lf 972858890016981012) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269787) (lf 927836090164428844) (lf 8560118009296671146032) (lf 1269787)) (node (lf 29140480991253) (lf 7600842271570151194654) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986683991) (lf 126457528238156) (lf 7986683991) (lf 7986683991)) (node (lf 8523800679) (lf 124809335308356) (lf 8523800679) (lf 8523800679))) (node (node (lf 53328528793629) (lf 15436128358) (lf 53328528793629) (lf 53328528793629)) (node (lf 94905178115550791936065562) (lf 9371972897029367824414) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1576312651909808158) (lf 9150548943038434689100) (lf 1576312651909808158) (lf 1576312651909808158)) (node (lf 3162383) (lf 103363488743436) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p38745 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f8e84d912703463f8a9afc43922cd4d761b7844f26b711042075359807600fc1a382a905e54d5e1669355918623d442153378ede4cda9a9c43b05ed4cde01e803f06ce0f941da504d846a3d12825d33700c1411e823904d0c7a412a81cc061266e02ba7e8c06d00e20d427cdcfd1007600fc7cd80e720713f4601d803f1fa11f4e38487d29f6f00f401d80411f6e18847d84fd181c603847e853518e0e193a9a7c5b50f354d2e30b934aa69b0dbc1e5534b8eda1a0431853498c4245a2462c8e311894d1e37d863e8fdf23b43f78060a68b2dec2238b9ca60f01849838236a6871d7c3678613076a0ecc11884170c4a1ebc9a0c8c311ea240a99fc16d01010c461888270a67b229c409c8f910254cee2df8080a62b05dc98a5339a672308c20e8c1ca67310842138ccea63b4c7440b480b91f6202a99bd3190fd94cd6416820ea667058c933533188f2499a997c10302714986431884c8ff349843fc532d895a14a2995c54701014ca66f09327888e3252992c04d009e0f4a991c76711cf23d44738744915723b4455532190521ffe47c87fea63f0824455931d91da20b298dc8cf10dd4c6647d87f8a62f05e498ac0fb01014c4e0b783cea623013402783cea61f133c3cd530d81fa0202985c8970ae14c2653e8a7f01014c1e41987ec8fe301843f888aca60b0e7c21d4a97952a2a5c040530381e60202980c17b01014bfe6e586d718694bf6150842107f94bee1a3870d06594be62ae846d09514bde1e983cb022605b40a852f58e1e1f4a452c8f511494bce0bd829725e303fc04052ef90f621ca467c8e3119d4bb6253864c9217242c43487cf8f4e1f3c39e83f8a5d7153c47e52e981fe154c03f835aa5cf4a5436152738c2a49ca972c0f101ad4b8e35e874d0bb54b86248863ea3d30a5c1f751e3814e11ec27d4377a3c6104c8f4837506ee4a9296fc829103f23e440f52dd905e4b6e3f88060a3c71b0415b82b923c54b66416886391da218a433c8b510cd4b5e32486948fd31fa442048d591aa1ab296ac7090fa14ae637084eb25714b4e2f087c325a31d242ea52a18ea20dd41bb92a10bb94b3e2b1802e91ff175c3a884148fc71f8c47f52cd85661b0a22bc45725971c5c3eb52c9855a171290ec19309e24874963c2b90326104a962c07900fa085a949c4a7043522ee38592508fcf1f9c45d527188a24a4a2e2c36f24e117061b7845108210d5e2e0807d0b890d4e1ab807706a54b0e22987d6a583063c8f752bf829e0f4a95ec6e108814aee0a78594a5731c2c36152b789da13a401752b58f4e1eb4959d27925631e9c3bf86fb0f9d190e30a8642a55f186438884a70ca54ab6270928699ff1d8467f47b78ec21eda955c28f051218ca954c6190c3a09c2469c7e911a61ab2953c7b50d5a23f448688d2a54b13c495052a381360644950c4ef005d4a7e27384e3005d4a7604d846f023600ba94dc4330dd60bc294cc6570c814a5e4668910a52b186c30e802ea5270dbc20a5291920a22464718890a51f179437487c4a51b1b3426b80a709f14a2e390928991fe240446e52878dda4942942c6f525071e9c3e752818dca1b0a803d14d217a068c803527f85660cb293ec6170dce494293dc14f079949e6935890aa4ef1d442cb48cd91ea233293ac2a3060d49ce2488642a4e31144207526f8aba053c2cb526d8c1207e2935c90d11f921264718848a4d3037406d802300ea0542933c3df00c221943f8c8d90fe10c560278647062a09c21dcc03f0512089412843af875e1d2c1dc526581f6087a105c15d020a048c10592639016498647d882aa4bf15742eb525d81ce081a087c111021e1d4a92dc369081d49661b383cca4af00f43b78132a4ab00f40b980808c97186432586c2a2ab08941275151809e0aa41558270a29f453c8aa84b522a1453e25c84bd229d494e11582baa4a30ab4361524f8e221384361524d809e0a34040412b821a04aa925c28307b5492608681730255491e05a80b7248b0aa4376924389ca1b0a920c177042948fe02884c7010148f630c8752a4770ba405a5239816a02dc37682f0816b00ec05a483391f620ca91bc1770439000600480030002018424987eb110723e444152358fd223f43da5233846a10943f252318dc61dc43e0522f89a2020234ec7610f4e1e042ab869d0f6a23f43f4886911ca0fe435487448d3b1a74350874507f2239c47a886ca45b042c09847e588f61d9405386130c4e230c3f28843111e47f435584faa45701d42e1522991261ab43f388d6a44f1c6429452258312063401752238aba47c42ee84ef0955153e48688688a93152403c854ea443053c0fd521f89ae13e290ec7510bb947868f085dca3fb1b648fe51f58c261d9c36991f4a437053c2c8521986d20eda90bc1f5062e07ca90ac6170c61484e27285daa4231ba427287c7241f1d242ed520d89961e6a905c36f0ea548263d986a107f1481e2ae920589d61752901c7630dae109c3d7520186de103a8f9c3fb0e6e47ca8ffc90f10d7240443551fd814e0b428fdc35f07f147e61b791f78566103a8fac2350c4d47ce1fe86a10f5d47c627591ef8aba17728f6c46709821db424451eb921a242a8f4c5db23cf1d4420951e5814e06b28f1c5db23c3158c2b2802e84371864389826f0ca5086610c807504351a4603a807b06b51a3e347807f0d21) (ReplayFast.packedGroup 6 0x23a43a247f591ca1d12356c8d70d590d9642983648fe721541b240618fea01823f6c7f300c11fae3f680608fc31fac03040118fc200423efc7df00211f763ee80108fb71f6c008536d88f61b443b284fb013e0bdc1188626a5331bcc30a929887f31ea41fc44018f5210021fdc7a907f50ffe3d483fe8f5b1e943d647b38f4a1eca312c6130c49189e3098626a4671b64919535b80964d6a888c61b22214b9602592e4a6a318649a852f980a24be297dc2a925f50c561458314a557185c955529b855a4a6a8aac28922a9492601e9248825700f4095523b811a48ea138c04f04e112b602884ac8963014425844ab80a212aa254c051095112be02884ae849f00fc12752118bc6484205dc03b017502de01d80b6845f187411744718c3611c2098c03d026104b601e812c81b3012c06c40dd80960372329c6190ca548b601e922c82a301340a840db8096036a06ac04b01a9035e02580d6817300ec05c40bd807602f2097c03d025d04ce01e81328c67185c31946378c2e18da328c6190ca1193e30c864e8c9b1864326424d807e093212ac03f04a9094601f825084a700fc12944878082121a242c0410909122e020848a89130104244448d80821232901c7a5240518d630b86348c73185c31c535d80964d729a5c6db26954d663709358a553013c95451ed808247b27f2c2c9058a3f923ecc7d900214dae06a8095012e1b0a889d113225a06dc8295369a0d606dc89253679bb2325419a8c3ca0db12b430d846d0ea53eee7dd906d033a43429b2c6bf05720adc3a985618abe158401753638d7e1af404e9294a6bf1bec320535d81e614849adc09701ad4cee025804f0655247e30c826f123d38a62fc8e28a65b1db4340879aa6271b4c11a82cca5db1c2c30c867725d942e685c926b80a21652928c61d0d7e0944179517ba0ba0bfc8bd508f87d2423a906c3e926261e8a318c76d241a18c291ad11503323fc28fdc59122d31d243cf5149804e13b499650b98b2a164423684aaa007400c85c81a32291449e0bc821ea22313142658470a17716f499d4fcd832e068c7e6509b82de05b43cf508f87ce0202841c68d07ce1e7283dd10d21c20724820491787d2050c1e6487390e621ec48b50058f4a423a7dbd1eb117d3cce367875f1df70a8c223870310d31e9480247e98fd221a242dc75f0d9e1ebe3d287ae8713186448f4063a222018c9ac8a1500824d2c01f837913f225e4213823507124d7a422c85b1087238c42247b5a2ce42d41c2919c8713018c159837926b24d72031d11100c62854020934b0ec61e944fc898913821b3c20e87b511fa243443490470886111c83d4063a22201049a589f900c601c41c492a9142a01b44218efb224e42ea77dc6bf0e9e10542e98a1b131224bc8418efa9087426c228894b002601b403180d5142a01049a589f90712186435f8747007600fc421936305ee1e747db83c11e663c5479e81bd1dd5452e0ce8f1887130e248885147a202421c0ce8fd2a2234cdc4d147b18f4a1ec2823c2a323f5247e33b9350871301049a590b7071227e448f8a1487130e2450a80412696411c4fc90bb92f208d42138379007e11048b350b7a5aa286a824c2d50d85411e1b7806f00da0ab484d8415031e08521c4c04126960e244fc5001a12e3f8e7ef819d221d0e2650a837900da01c41c483511f36210c21c803f12f2109c11a9166908701b403883510d9e184c3b1837906de174c50d8979084e08d44c489ff0e060a7c3bf8fe308864d6c35d87310caa189445f88c3121a23d446588430c820bf41664fe38d9e00fc8b489ff0efe262414f870300e2018c00b82710c2601b4009803f08a203544a58fe30caa189445f88c3121a23d446588430c820b3480082ff080a41227f1c9ff00c6006401f80730e621c2c4ef84ab0186411a7cdc6770e0e1cc22e9c4530fa50e2650a85d31fc60e2448fc91f1312111c4e0491f8d9e1d8c3d29364871341ec50a85d31fc61b3c30987630f4a01b4018801300c61e14221891f1312286c4e0845f083a0a8c1af80d507f23e6c434890d117e215c313862507120e3425e815f050e499a7f1c03b007e0dbc15682f71f6e105483d8989125e420c7f1507b8fa6286a7f1c03d007600fc7f14fb780da004c0318451080a03547db50018bf617e44ef91f113d53ede01e803b007e44a484e904f1fca41ec88845d3942a1b3c3b187a51f6e1f4c50d89890ba6270420e82a306be111c91a45d38076018c00b803f00e20dbc156841505e624bc80086770e4e09c492883cb0f2a174c3a9500186de10544c490012107112c0c7894aa00b1ebc485d26b121522564718894a00300f401d90010c4242ec80281a32295400601e803b008242dc8a381a320013ede7db8443142a1b3c3b187a51312420c9b1c03b007e0ab4881c72f05e53f5e7e28fd7033a440a7e2c19703463f12841d363138141ee0ce81b712513ede2218a150d9e1d8c3d2936726ca00ec01f82ad05ee1014497907b007a3edc84a819921054d9e2218a150d9e1d8c3d28f3326cb27044c49363883a0a8c1af923587f2423e91a88689e67188401d803f055a0bdc202892f1e6641ee09089e49e6700f40208fb7211e066483d4efb807a00ec77d8ed503463cca9b0c60924c9245e48b92b0a24f0dbc15683d3082a0f2c0ee9240a13701bc03684510429)) (q (ReplayFast.packedGroup 6 0x230c43789130f9d1ce639c8741296f4a0ca5ad1ff07f152ce04794b181f202daa57c4eb0bb952b61488250a5174a2c3d654ab8526093aa54c0fb246d529e316848ca94b33ac61e84191a5d528e2ae8590a9432264478549f916a1e2aa4ec69b2505526e0848136a93305cc1cf83eea92f022406354958ad62c32a49c703054621a2a48c59b0b463692a47d48f1a361da4738548f8eb61d74680548d8ac216429e3c763278d4a5e3bf92b1252e235aa45c7510b2148262609208a9130aac3615487916a2442a42c2df049d520e3a68590a903520420c841b15a95206611842515fd51fe2148ad4a8fb1b5c3d9547b82ea04ca0d8c0a70361516e1b7945aa8f3166c09094778aae15c2a3ac0f5017951ce07780daa8e31c441368652a8df048ca36c80b102951ae38886c2a8d303b405e5467839240f2a32c1210715518e14092daa8c31d5c3d8545f8856499e3b09266a8970dbc229944b2585509e3689426a8bb01d41ac545b889e0acc20a47f38fe61faaa2cd33d0b5d515e3818cbca8ab1bac21987c0a8a706ac0908cf4a8a309bc1e9544f8daa1ecaa26c11302a14e361f2938ca8971aec20a54498dd61f02a1ac76f2869511e11884730c71511638884a70c99510e0908b6ea88308d43b38624a87f1074470538d86ce4e32a1ec7610f6150ee3b987c0a8731dac3cf543786e209c2a1ac3e50f3d50ce1b383e5076150c615482f4a85f0aa4196542d8eea1d4aa15c2a90d85310e36a8c42a8531b3c36b8c5ca84f11ec313542584960edaa11c4070ea550860ff8b16a83f4adc36153918eea4e429b2d36508255076372941b8eea4852a0cc08b005d505e36b87ac99fb1d8c3b08cfca7671d8c9d954158b3a15b2a09c24b0c65310e36b8c42a82310a43b187b0a81f22d43c6540d8eae1d84736540b8fea23f296ed2dd040d502603d85caa80f1d5c9bc54058d820bd210bc07700f6085a973c19303221034973540382f2172c03c821ca4c349841a0540180ea154a9ffc18107f54ff61b483b285d70bac36153d388524f4a9fdc80b0fd54fe612593f78dce18e29fac7190d854fce2cc83d50f194fc62ab856ca7df0da43a9437d913622d4473857106fa1e329f6c7e30f594fae36793e98ebe1eb29f3c09501b94f96156925aa7c7023c05a53e182ee02029a3c4e5268d4f7e41281aca7bb1c443a484a70c9a1e4c2c753db8ea64f662358484a7af1c3c3e853d5918a188a9e9c12103554f4632a93cf8b321e229e6d2790f5d4f2e389864ca79308a412653c7824210a42ba87af278b227c48353c381e60cb2377c6ef0d854f0623384a8a77f1ebc97583faa77b06049b953bb8bca4e129dcc6530c9a0a3c34c53b78b7a19f43cd53b5836a43d29d9c4290f5d4ec63b09378a75f1b8c3b887bea75b23ac3c493ab917a23ba318c6870c614e1e3719386a753024c06a53a78ed64bf4269879ea74b1f8c47852a789ae4a9a9d1d39f0f354e860bd85caa73f0a6c349539d8eb219643c5539b90a21fb29ccc09301b94e5e3579214a72b457c8ad878722750cfe3f68851067d4e4e32c92478da2491a9c8c24b0761499e36b87ae84030804933538f88f647329c6c76f07654e2e09d938990261f829c3c77124294e1637487bea707024c06b53818d661efa9bfc7170fa14df6311937b8ada227c46353798daa1eb29bbc6e90bc61efa9b9c2a326e54dd627585e10ba94dce21187af26e34bac1fe536f81e6036a9b5c6e90f814d7e07e8216a68f177c2ea52a78f4a0a8c21192a6a68741140df902ea65f0a0c93353158522095297ec76b0f394bde14c8692a5c31d6c2d38788a4d31fb44288340a4a315742ea524788f6188a91cc7150fa1488e07880daa413119c25651f38fb21f828a4c59d0f1140e60199038a08f1e949a14fc58f4a4822486c04b26d5240630b925091f7006c8a448f9a64a4bda105c197041523d601d924691e700ec91c48ed8f4a47ca318c6170c6123ae3c192e091d3014491147e58db21f92472c61526bd238e0d28fc491c31ea482348d9808a4cba46bc615268d0c46027831091ab0a5c98a48d18f524bf2465c04d24d10ff63d483fc8c47184c3114123806a048a31fc6150c7d08e601b8238846f00dc11b447f807211fa23ec03908f902b601980ac815300cc05440ab806602aa057c033015d04ee022813a8273011409c413d808a04f209bc045026d049e01a8126818b010c06240c980860322063c043018d0976023825c84bf011c12f425b808e096a094c0350251120601c8480847700dc11d4125806a049224ac0490929125e024849689270124249449980921262320c6150c81226648088989183240446047f5921a1fd245ec90d1195228e48688a28fbf23643ef483d91b220f23fec8d90ff9213e46c884e900b2364402488991b222223eec8ed0fb9221e47688d090ff23b443f483b91da20ea40bc8ed102d21ee476888690bb21ec42e484790f6211a413c87b104d227e45e889e912722f44494825917a2092461c8e311a922de47188e0916b23d4479485991ea216244dc8f5113522c647a88c290f321e445b488190f22202457c879115d223643c888c90a322d4428483f916a20fa41ac8b510691fce47d87f28fb723ec3ed487d91f621f243ac8fb10e90d9647c83648fb323e43ec485591f222c241bc8f9106d1d16475874490a7) (q (ReplayFast.packedGroup 6 0xec88155c3886a01ec5888ce302663c1c0908d9c9e5f3cbc79483851de157062198d24ab7f1d1c3cf86b70c2e186434995bf1202143407c854b010202dc2dd80cf11f556fe30c861d0e8e0c441a78081213652eaa2cca932a0d504e1a38730a5af0434836c08d2529419630b8619155f01f403d8692952701dc07d80f51201297603b821e941f370c35b87d0937303fc2a849b58ee21f1a4d6c6f50ef24a0a492c77528252486263892092470fbc3c29459027501560228055205d1fc63f885ac90c71abc35a832c8c530e141d6c12f203d015e373921480ab011c829804920c601541e1905700ae1dbc3ba83c720ca18a426384c120d60eb483046298eea1dbc02390530092418c3179061124241ac1d6c78710c62974827856b075a407a1e3c16f0b1613142e34057808e414c1e1905700aa0124831922d203e0f1c832816f0b1613142e391ed0eda1e4c83083b900ae41aa1e3d22d203e011c82983c320ae015402490630c5215ac83084c1078d18a60239053135a0e1482783b90c561db4835878714b90f1e916901f00aa012483191ed08ce18bc31483c720d5248614792d690c71e1c3108a928c5f119c24443c780aa011c82983c320ae1e1c52e89b90ad60e14830904f0c5e122202bd04f070a18844da4055808e414c024906300aa05bc2c584c50b8e01341e383c30f3a19248364055808e414c0249063009a3bb402a807f078e099c02b906c80ab011c82980550786415a02ac055208a03f402a904502d6419402390530092418c0268eed078e56fc02b88630102248c492859d1241218e832804920c6131c8358787141d015e2c6875280ab011c829804920c63bb402a858d29a501568328603008e414c024906300a6015402b95c10c9256f483583c9078609bc82e92f520ae1e1c1ef899d155e218c225882d0419570602390530092418c02683c7098641b2adfc3c30f3d56f6324879aab77407c1c29056ab730894126465185160a6432855b786de0f32adac375056e103aad9c639052a4852ad8c1750255556e3ac955a994f03bc9d44b858e5a1ca43614b7f96fe17ec2f78b8496ff2dfc2f98ca683f7013402581faab5f063c95095a8ab5b0ae420955ab89ca177c2ec55a9831e0ae420a52a18ea24a8215cc6c1056e0ae48f055a781f6449aad2c47b118d51563b59454ab47201441155a1886250ea475c61511d5567e0b58150ab3b1eb49d28788ab3718fc3c4848f0b32163aaccc76b26ed55ceab9871ea75b1bdc30a865b2759565e38a87d6ab2b22f447e5593920a564645b871ea543177427892a0ab1f15742c7558d847e557aac5c4a70b1d4cd63f79334ab131b9c17a55878caa1c7aac2d2c1031e1b0420a55838cc61e22ac0c45325e955fe136802ea49f1864927557d89ca47baabdc18f295d55e6aac86248b83063c2e05577aab21e229d5c789275618faabad2830d4e0fe2ab9c8b511bd55c6a439282aadf4f6424284670b1d231e31184f51127224c463556d852a0952ab5c4cd091955a62668486aacf19d43d0556587aa16643cf55638dea1b2c38f552985420fe29f4c6c927d21b24a9487b30f5a108c3b08c76aa531b24a9484170f65557e1b4955eaac31394963851501f202d2aafd219076205cc09655298d921ecc3d6941108561d543998c6718261b2437a82ad24b6110c9418913116e54a432a872106663234aaec24b0dce0bc2a94d52904963232a94d5291919230646088dcaab7198c3115559918223c29ead3d511ed555e0bc935eaaab47ac94146878dca145490a80f90d121a1c04055538d92552c643555187ca4962aa7c763083a1ebaaa6c1750b85504e3739412aa971d843d64115822a05bc0a88589078a5502aa4c45f02a1551e3468063010155162a4855301e614a2aa1c5510cee12ba08ac115022e55063c98752828300a40118141291954fe087952caa7b0c1412d553b822e04543a95539811603b405a80b7297a0354a9bc4e10e325412403c88d100d54d607781df042954ce0b7858b02a154c62b5952f8206049a407c12307b6219c407552d82e204b2a95c63d04b954a63738632aa4f1cac39286c2aa4b068c0925523820a065c0925521874604baa8fc7750c715476446881caa3701d405b5519a6fe0d62a8bc45f0fa954568ca851b20a9544e07f8552aa2314342a9550f80fe01ec2e1545d80f65172a86c1370016096aa85d37f06a554261ac829705321e8aa83c177043d316626384ae98a301e410f4c4d98a2169c2d18c4c98a331442cd8c58aa0b1bb4a15550380fe01dc2a855018cae11faa7fc7990d2d53f6085812ca9f703d489354f9a8f604b42e5876f021d53de22f8218a5171b2494554f589721fbaa79c367079549de0a79277257d53c6389826f0c9d53be37587730f8d53b6281850f0d8553ae13f8037008a056496d54e98a4a0362a73c1190ea55396388864ea9c7040c09254e186ce1d4aa6fc22904a1537630385c2a9b7048c00280a8a9b315e42e154d7821a04b2a6ac3bd0ea5534e1e38752a9a318b424454cf8a0e1212a66c4ab0ce61542a65c08d016d532641b8830a98f119c90486750911531604280c70156530e98c8800a983048ca368138a97f0dcc01740c9810a0322410c109030604e440b88208fef207c3fb54bd811603b406b47cfa3d6153c3e754bb8e9e0f3aa5cc7a90e72) (ReplayFast.packedGroup 6 0x362afcc1a71d8557de0bd84c50b9557d640c8138abe737a423d8e1eabe3230c43783fe9ef33de47cb4f5180ee01d41f74eeb9ea23d8417f8eeaabdf01f403f83eeabdb196c6e246118c221d1c37585e10f7d57ae0b581e504292a4e0368a92abd307840ee83ccabcb05c409955e187f621c60d5882510e139a632b8dd69cc7398c32b8e68abab04e499e85acab9b195c6e855c78cb6198c5ae55c381c24b6aa8dc10d02615086095806725ad3de67bc95cca8132c24586847b16254c2666f8ce508f6336a3fcc7f904113df64148813026d3bf626495de9d37185c30e9308934b269474a86631d35269632c865b1d2d184677e89a50c22185c30c8db91b7619647cb4efd8c221e1430b86191dfa3c7e26886949dfb1d1c37587bf0dd61afc21a95e705320bcc03d807f0c2e2694aef850d162236e46718d9d02663bf46bd4f1b804602da725cf1f1e360e1477749a58c221e1430b86191c96133c4d294090d293cd63108f349ef31864a10865b162928460ab8138934b392c2678f790c221e1421a86170c3a1bac2e5947b00f605ec12895d51e7e3e5c35b8617134a1cc41718f6f1e0e3d3c5088edf070a068c57c4e4d81d649a2725c6110f0a10d4725807d00fe13441f795109c97184472585a71f21392e21a86111c963df47cb86b70dd639327bec43500f604cc7bc86eb2bba1afc3a395e705360a643df8f0705e62c3466f850d016e3cbc04681971e4d39364d2834d0e61392e30d861709121e1430c861d04a21a547258f7d1e923e343108d9e9c97186430b87850d2a168ca8883ef02da520c7cb86170c32393432c8e4a9ef31bac21a95dd0c221e1430b86191ef2449c10f807d00f61a54a88cf971f221e1c7b749a5934a185c30c8dcf0cb2371aa10c6170c322d965b2865916bd269630b86190cb6198c6e24995a8422ec2308c9952206575430b95df0c2227e42f189db13ca11ec7c146118dd610d4ae195d5132a57843a395c72bbe546c3cf89a50c221a34a884611886a2bc430b8b130ece10cc57f835f0f5224c430c8b150b3218443a380810b762c3458787830aae1fd444b856d08f64ddc58449a58dd65754af08435132a571cae195df2a361d1c3cf947b1e0e269479f95e519bd579e30b861d052a0942af2c1970c2e1874a88868d0e5e0944480850d016e023478f83851e35544635f86170c321a4c97b9511052a0bca4d2d5d5086a1d1c4ca86eb2bc2571cae195df2a361e7ca3d8f070e8e57544ca86eb086a5784ae395c32bbe546c3cf85990caa185c0908ce50eca26942dd8ce10aae579466d937d8da211ec9be55e58e8e4dda4d2c121134a1afc040868d052a0a64a8882f2aa37546c00e8067134a24c40978f070242279aa8dc29b0f32020492a8f072a362c34af1cf830ad63e42a8dcf3f0346065c76f8f270a1a0234a8d55c38dd62654aea95e10d6e1afc3a3879d0f36578c03f806900e2576ca8895c29dfb048423d8efcabc72654af08747086a1e6ca3d87470c2e1874128879b2bc6132c7a78f831f2e18846728b131b3e048478355e38e8e1e7430b95df1e9e3e0c7cb862113f627e484755e18dd610d4aee55df8c2e186c24455dd80da01dc07c80ff1201571eae795c6932b265458c4a118d6e185c30d87311f2e0b747a786211f06141c245499594222652aedc34d05361cc2508ca112bad57660c081ff1e31575e35e874d0bb928465068a112bae295410c55d7941a284479f81ff14aa2ecaaeac7470dd61efa988c74f26214b5e01e92d6aba71d3c30c861d079a0f3c22d8270aba33d3478283851ed9573e036806f043d573630b861916c32d845b5865716cd572e0b98132ab93132407c85090aa55716487886b07f5283e30b861900d601a43494873888e21cc47049959b7e26545074edb9db6068c78154598c2e186c906c4cb09113de6a2c817700da087a4cacf79132a1d1c37587bf0c2e186490692fd274e5714ae58692ab8b27d44f8874f0e8e1a3407c808121360f32906c9f505c627c435b95c50e621a2c90655c5a206570607c9510a7374e6c19e4f79a2062654ae084350e9e1bacae28f79264a57227bcc9f10c2e186403b8901069e4bdc6dc8dbb1b7a322c32b84471ef15726ae2899513e21afc3a786190c3a1bacae495c32b9609c41e555cba5fa26543a7828f0795570e0bd8081052e570aae4c9f10e8e423c3cf55c78e8e5164893879eab8b265421a874f0dd6571c99289f12b89571e35b86bf0c2e0bcc1dc8328ab8b185c30c8345068e423c97b92fcab870a4c17955bf81f2152a987c271079d265651f899522071d1c268930e979b17d45e64a55831a2952711c5fb1c4528fe35b86bd0e9a013402580510b2e14a453285f5147d26563a386eb0f7e1f2421984350d6e1afc30b86190c3a2654230910325fa1e7cae1869304a20d1c9ac82f30a1a03e42a580b70102022c2dd88faa207185c30e83bf07ce0944881834513e2423a881c6b70d7e0bcc195803b01da423a4cac4350c2e1874881899526130a4c1284995932a440c37586bf05e600ec906c0f9211d29560c49294932b440c22195c1086a105c3a786190c3a0a5c18895bf241a116c07f83d50c2e423c98489b1127226543b3835f11c221b442c838b02422952adfc6170c321cbc9cf51038e8e1bac3df84350d7e185c30c861d25fa570c12886932b7e)))) (q (q (ReplayFast.packedGroup 6 0x574a92562782ba589ab5dc1592d750e560b98394ac171ac4b05480f82be203aa66c4c329994fc625f970691471d849f847398b3a228a0a0c06f02811a8e351873892031ac4480420b806a082ab84c15b2e214c36026930cac77057cb1d56cd8a1a5b32b1cc0e92c71592e25e964aa85b185ca16563d82b658f2aedc6e12bb5531607094c4aa63056ca98552b84f654aaa7fc29b29fd531e26694c6a8ff109ca3f539d8ef64e72b76c2952e115b0e26396ecacd705e4b3544e789ce5b0a1d3c293074d59c60b49670aca71334b2956618c1a5982549c6b11525577635895dcaab71b1caad552182e65482a79c3e529e523ae37e88ea81930384064548585225212621c6c9188550a6364942891cb1dfc47248d982aa236246bc77f11ad0c461458310ac8b022cb22572982e2535ab14c0f12c51015602180548c5f130431755fb81da57eab93c45f2b2d4fe63ba93f8a78313049e05155807e4552b92c71901a60cc2b91c45324015bae1b696eaa14f068c8534505aa0a14141795431868e50c2b90d2ef12121ec2b8fc54f07f150ee21a943aae3b5a34326571b88861f5a34dc69b0d4252dab8cc4d30b954c0614b9300ae2f134439782990d313e8e0b98fa2ad6b1214b5a8488ae2b03e405e5713899e171a7d1cfa307495c462c1810902755c3e03f807906b15c36126941b049d08e613d8621044208e2b85c76d0c6555fe027957ea94f1334a5357098c5a0942b83c2872e0b059c3f75703825a04cc0119667048a02d2b80c0f72d8d5bfe35d86c10a51550e03a85bb2a855bf607e821eadf703e428694caadf320ac10356f788d21212427c84f105d5bd607e9126a45f0a6491756f38136026436156f189e65a32b77c0fd0aa55bb6322852309555aa607c96a8add70dac01756e988ce533ab73c0f30a955b9638584e12dc71b7c36156e1a3c20644017530d82d64c32b6fc30f01e22432b6ec4d709e95b6e9448722adb31dac9dd56d78c3618643a6858f2dab130c25556d382e20852197c7ff1026031c0028136864f0cbc35d8326ada319d4a7849b58dc626d2b67c44b0186406ab66c50f011a4b8c04756cb81de4e0a088c171025a535c08885daad9303d4b63c08d01694eb63c1859d27595b163a895a8ad8702ccb60c2af01395afe0f085d8a9c70554a7156bda5b622b42d856bb87ba5a0c09b56b98952539425654e78236539ab5bc0852d6d297603d8a5cad6f038405556b58dca18ca007c00f04715ace25e92daad6353b405b47f98ff202aab57c4c501015ab63cb810ead57130c29284a8ad53142405b56a783660852b52d2db105e0822b04c0f92c1158be1c2962e85f318240bc85ca85df0bbc35a82f8aa4b02140d1805d2632202c05584752a495a8e1bc83daad4304ecb4fd51d092d5a7601594d0ac8705e4b21569b804602d2b4cc17b2cd95a5e0ce9688ad2b13342445693849a015c128569181ea02dab47c12324c6081aa16c36728595a3623384c109095a2e284854aad13021c055568785360202b42c17901de08721efc13707be5a0e433881aad030774a26567f810a0384063567d8d0259ee36d8730acf354ec0a852d9840e4b641ef5677878a1d4ab3ac4c5095159ce04580ed016d59c608581ef02a10eee1dd8752acdf0a5491f497592ea25cc040566d85360fbab35c4cf0c1a1722479c08d11e559a6086962ca9eb0124a7a5667802a007404056658026006c0405257a4ae04b21d2c10f02590e4e1d283930ea5536e98c94daacc701d403c85caacc3133c07e854aacbf11a4243565d800a02aab2dc12f24af495c08743a7872609421cac12f072a0e9c3a9565983822842b2bc5372175548e0ae9522acab0e7c924408f811e024436156538c5a121aa68c4cd29a1594618280c4ab730a24adc564f804e1212b26c1c9292d592e232863d092959260f693a8ac8f05bca26564581da02d2b21c03b01ea0202290c5210a4e1b0ab20c4b508ca124c23e887d1109228e3be85570eb61e3447788a30b0d58fe3ab87aea9df10d4a77431b88d6122a187c30f06361b0ab1ec583027158ee0828385024558e616380ac8c5718ac1dc56378fda58d643383daac6720fc12f5631806e056c02284bf28c558be13f83daac5b05d4096522b80f248aab15c29b052618cab14c095061e0362b13c20924c60492917c0ff245d589601c84bb25b5533e26494ce9f470e9cae548e391c63e8c0cd8facac471dcc3b882509e433c840d3819b1d8d588617882f701ee02dab0fc6031f193da6098812d074605d43d04ef781264a52779cef31e863da41c38ef6ac3b0f9474d4e5f8cb6397ab0dc38302be048ab0cc155020604da689c74f03ce078c1e94d118c2e18646e495ed1b8d343e6878d130cb63442b0bc0ed011603527becf7d040d3c8679081991da5585601f803b05ed582e35f874f0c2e18743a382f505e24b5cb055613810e02a2a56c6170c3a52b2b08c1750b95583e09683b298a301f4628560da9fa0ecab05c3b304a153f61e68f4582d253f277cc0fb02e2087a779cf451df20e047794f4587060e147a246118dd61d1c30887c0ac13143405b5607807200dc7a3530784424c1ab02d605034a066c77756059df2065c790560382e6535aa6dc80b29b557e6afc8ed303463be2afcc1a52bf1580600d8065016d57fe1d18e9aabfb3c6c09655fb8116) (q (ReplayFast.packedGroup 6 0x1182aaac7032aaa23f2b90c121212d55d638692448d531a8c3a288e725de2444aba46a38d521a8a470d72111c1619e82c81c522894b3638692ccb0cb46c48d4856b2169618e04280e101595cce3869732b0c3132c2e5585f898e1652c2ed5fb03e5616e1458350b0b3051cb8c58578326064494a5855ade65f62c29c1212169614638b9244b09f457486681a3202d61363b9937699832384660584b88be1f4ac24d05903ae43c2c0ed81d0829611e20486c2b08b1324246584388be1f5ac20c4332e6951be081815528dd60fe1d88fa3076d3f060d48fc0b07b117c93d583bacc6449a45cc8b90c0960e689f9754843b05e410e4847ae32134c4234739826a0f5439c58378e1e1932a15c6eb0c2250aac1ac4cb091948a691496dc917322dc45c57ab808200fc31c5781af025eaa9bdc75b08f64decbe1583388be4bd2af7c45f029e07e29d0d5ef274160c6118838caf67155cbd9582faece09a4951582d85661c341a3933b26b2113ca2d832903260644134929525465ccac15c89b0ad960a633994f0b04f167446498010ad949c611f82f2830f0dbc228927103164c940c39294a9571d1c30b94aaa8371b6ca0d448989121452c12d2a530471af43a9582188a256bac0fc18f2b5560761568440b037177cbe052a586d64a92c0cc7110c99605eb758752b02b1d843d298138aae5ee2c08c6553019603e2da94a2b01b1dbc1f287a0b01716641ea87a0b013188423f580788f65b72c02c1211379600e0c79270b00319542399214afff12ecb5e57fd82be15c2bfdc74b0f415fe626b88c2afef249421e52a78daa1c1495357f5849610f2bf9c7890ace556abf8c65529e15fbe02780510ca55fb636082f2907b096c41e8818afd701fc1384b4d964e5cbc5a657e98eea4fbabf3c225079d5f961128270afc71bcc32d877b0c815f8699082088ff3021c07381990ff15f7e3729214a8df51bc09b5263a4c60822beec035007215d263ed6190b0d31e6372863498eb31d463c944518f95c8e1569722af731854bdc487990f20182087c10f02615d261b89748afb713ac2ec57d9a9ce0652bebc26929e550ce3b79432afab116ca2857a386ce1394be082692e921764193839d2f455f4e0a1817c90a715b444f8852afa3185437e88c2af9f15743a957cd8dfa234abe5c3d524f55f260bf83fe91931d6c464577b8eb65deaa0ac55728295f1e37b871eaf8b1c6427586c2af8711ecaad575584de0f2a319d51f08e618caa50c26f079d0b3633182cca27f53c4baa821aa15f44fc0d190aea293078410a46338eb618cc1da8655023a5282464c77d229122663ad83d5073a1e34a8f88f108e622642b6484780f61a62166c6cd0c4a2324458884711be0b343538720a94352842b957c1ab565cfc91257bf8d8e5ef6331871eaf771bdc33186c708f6556c460871eaf731e0c47357b784ae0f541e5573d86d65cf2bdac70f0c9d5ece2ce8570af630a7446150e389961212821d04303ae438ab9ec2ab2e79141615497890dda0aa430b93f904961412bc4c6170dce4fe4bc497a6af5f0ac4135822eaf5b00fc01d82eeaf57547cbd28632af53009c01581948a774fe4492942d08d65e92244c53b09115e9e9fc89252f4b133424254258eea5092bc6c47b2f195e8e0f483d0a4871b7c92157a1885e47e2bcfcf5124810b3e05386d9059d5e7626b84fa81ef03dc05c4ffda1663ff40d19142a1bf1b64461503fa1be075c81f50e18352450a820d04103ae4382812c1c1038a4092bcdc2ad06d210bc20953e5885e4f92bccc6f70e455e5e15c92a108255e562eb85d90ea21b042094eb98cc63ae2bc9d45d2edd5e4604780b69f5706940d38faaac43588404682f6af1f10cc964578d8d8e198caad88c10e415e2e3fa88beaf1311a4361578781ee02f2bc2c46909155e0e33a864eaf03090c01751f9889e47e2bbfc0a71fdd5df603c807d04295dee3be859d0f195de602884a5005d5dde1468270aec34554194833105225d82bbacf4507695dce0b78150aee31a44bb7c0fb04295db617a9673285d5dae026804b03f156ceb469215098e56caa50d4a10f115da60c788ff91fe1b042ec5443a8863462967c4150ea6539c0c992ceaecf0ca49728330ab6756cc34b9214a5574aac13857658d9a0b3abb1c07b051a04b41da576181e20d6abafc75b27595d7615c92a108295d6e06981f6a72f4e5c326575986de516c2ae81930ac623e4134802e88ab0acc22a8414aeaf3ffc88d960f811a02eaa55c3692c1e043490c94ab0765583e1b4955f049e01ec149960eaeab0a6c2638698aea705b40a8575184de53c41e5865507aa1e2aba7c6550e415d36159925aab5b063cad6574b82160542ba4c2b104d208baba3c6cf0ebe1892ba2c4e50bb14a963a8836d254a1772ba1c5d70bb21594ba0c4f1005d5cfe2b184ef0ba94a1e2729286ae7b08fc11755f18f5257c2961d2c30d765c8ab9dd3cd2e3f23f4353971eae7316d4b9bc55d24355cd61569200ae670aa437086c2ae63086ca7884c7095122ee37084eb11755cbe2ae9346ae5b0dbc20952d38f8a1acc969572b804a0aacb105487a90e26b2b88c427053e0cd49019313108e24229e6d3cd25054cae2a2932aae0f553c975943ea7ff0d7c20d93feaa530d7c20c95289cbf198c72f55478d16551a343c76d0d0d550e2679542aa4b) (ReplayFast.packedGroup 6 0x447c5ac8dab0aba62548088c8aa23f13942f192d126ed3b5e1b08b1107e2187c3ad8c33223e1b4c21b984d1af611ec0538ed7310236ac2ab859d0ada22748acc89109f93b5e30d848b1dad447e61982a11622107c1b0875b223e338c090835f246608d41c68d7b10ae48442a797c8a23f30cc588861f06ce1dcc3e185e31af611ec05387e504620ec41db83e3025a00ac011848b01763fe25abcdbd25aa370a44cc77d16b1082e5ab83611b7a2c446dc86dd0c2e1dc41058d2508620dbc9858ce31b5604842e98dc30efa185c2e689110bea137c6c68c8b09d64b322e6c59d0aae1d6c44d88b5292615ca105c3610c2e36f44fa89f1082e0fc496a8dc30416178c44c8ce3086e447c64597330b9a625288fc35f0ef2404244ccdbd0c2e0d843b892d51b86082c2f18d7b0ef21b74588878506ce620421a8dab06ae30cc2ab859d0c67029c80988992c1e51d4319912122b60ea40cb90c88417185c96a8dc30ef21ea41f88b1113ea27c420b878504160de4090835f086e404464598292e6636ec27884ef0c2a1beca5f8c7d16b22eac6d5845b30f140462238703054652da105c3610c2e1dc496a8dc30ef21b74588878519c60d9ca779881186636ac1ab85570b3a17e4aaa8d7b014e226480886332c1e51d41d4911f22b2082c86355558c2e0d8496a8dc3310236ac296954f8bea3632a49d80111914c2e2ae920a89bf1c0c4fa89f12506110c22584de99e75bcc0ca4c7d83021124ae2928296af2d5c1b04b598eb6155c2ce87f526152d5e9188db886f7198c36387790eb6244c4888b57118a22d4312837b0f152d5e33186130ef21e9c3ad89131222231445a97f311cd2d562a788be964719cc3984b058e0a135c46948d1884223449334af788a634921b0c3611b812b9e06981f895874c7409e4361b1421d6c1b084431586113c6e18c8b0ef21c0c941890f0fc62b9c671941116212b9e9bc8d7b09ca2c44a2f93eb0f5a1ec46198db90d92105c156927d124a55743938dbc95b31aec17a4ac386c262843ad8dc30ef22b0c2218d2517562c4422d989b2aaa322a561c75b31420d840d98dc308863494588846131360bec47e91eb0bf617e49588dab191636ec9498d8c86c35cec1b0836f13e227d426fd5a917550d86b9d98a90eb6137c2ab859d29260d845618b0519ae504409098ac95871d6c2238ac326f2625cc4d8b2315b22bdc573841d2a9e216c3648b5516b2185caba4ac38b3a155c3bc875b1206226c45288b52ef623242fa8655050e15c40af8ac316ae04846358cf307b6034c275885f244e204c2478c7c96af2bdc573835f29e260545ab43619a4a524c26f973b31521d6c1b0989b16210d861bc859d0aae1de43d2875b120a240c467889b114a22d4bbd88c90bea0a1cbee856d0ae212f40af83db10be2184441881310fa58642c387cd00921194b25849511ca1854c0a847f07ea0d8c1b086d50fb2136c4614f7b8db6485226fcf7b1b55137637082f284b71bec30a8447119e0fd41b183611186137c26e85190fb6190c46b883904f6096ac57c751297e13bc2ee58ad9206226c2b8549da93a1eb2a49cf7b29255cee7bd98a90bf236aaa49c78506ae36ac2ce91bc9ef73deca49836f2b0a2eaa241c48308e10f663ad85ab07b21e32a49cf7b29265ceaba0d73f2e821752b9dcd2517562c44671843b08465cdc090947b2169524e3c2836730f22eaa7bdd8a929260dbc992973b1ef6112ca7e920723e2179c0c9819113e2322c94a91f92a6e1102a7ec5fb1b193deea49973b06de2c446718f7b024242f47d194fcae77524c1b793250aba62a49f2942d186627c45888db928be241447e88cf23d617ec6c6920723e2179c0c98191252a482cb9d844b191647e494983a11b7662ae1e5825711c95cee4d6852d1b79524e692875b31521de4b9d84490aba2c446718f7b084650b48d291bf1b7217ec21e85e70d9e3634a9b94931915239632c88e4a7a351149e8958ab15362846e1480f850e203ac53c6e105e95f3630a97cc8c871bec32158a5838e06aab9dc449083a0d7c34d973b2a9d6286c5098a388a61f52c50c75b0faa110c22f845d1a4a37045888bab1916108c0c082a326e21ec2afbc5912bee165ac4fc35f313b0a8c1ff42498eea09241da589b88461ec2c4cc4e524a1625e210926691c31074470542986be502caa753ad8eb636f46d58dbb275a36325c9d4290f592b0e5c981211585625630886eb05521c341a397c528561cc427784f109a256fc2a594bf05e603cc3a9862b065552fe1b894beaf0b5e1418d85dcb05760ac488589386ce5e9c9c8942500560f8c09658918d721f42c47c61130f5623635c91eeb117029c7f84ed7ae2a3b5ac44c18f24bd621e36e87be91a34bac4685781af565e02c42c3970ea552ae1b798810c3a1afca558412b107179c90358818aba61eac3fc03f007a0edac3ec70109ae52e2c3dc77329c161e62ae814f2f6349ec93795f70b215d2e0b4974aae3b1c1cb8e536d9122231430986d12f624db2c3bc9ad1f6e5f0a124c249048609c2910c45b24415c76339971d242961d61b183610fb220c411b5873a19a476c2b591ccb0e303d4a834455831e1152354c7a70d5161be272818f0bc61762711c70325052f8e22d9750979b2f8c2fc8bcc97c7388c5f1586d8c2e1dc4905586b8dea1b249e65869aa6e))) (q (ReplayFast.packedGroup 6 0x48942509226a60f15749ba427584ea4c1aa86c81710765432c82c0850189640e1719700b203173c3a958ff8ed61efac7ec7970b121d4ac7dd197214a15ac8c858f9a2a6456c2b59096a7ab4e7432c93d4b1ef05c409553fb82c204149fd58f58caa18d2c79c02300ea04ba9fac2b327e963c6ba3934127d563be1a382f2b13710746765809a74a216a3ebc6170fad5fa63b0989aa9ff12f4c0450e1834643820a0c0670281510630b97e8a84f1d94a1346438efe190a0c3c6bf030d491e3b2924692471b4ca2043a789a653fa114c229074d1d760ad892286fb1d741be58ed8dbe1cc2c75c6d1300d62462f098e931224b42282c70d068e1412c74c6af0fa1639e35c85d4b1cb133c2a553858ee64e12c68c07d31a1638e0d194c4b1c31bf428e58df8ee64eeac65d8cb27d5637637197aab1b717c459d58d9920a2244b6e58d780ea152aaacc6590ae6556497052c5a58a0be2c65c659319563562ae92070c0e562ac69c0d3244d48a626b922898c33ab463089251a2d634603a854cb19f1bcc38f58cd8c263732c65d3a525c16326601865b1811631e6738c67066a3072c62cdcd0cc6376aa60c10329815e663659798af7f1bdcbdf5757814e5d5ac61d58b1629630636e87c4890f119c24358bf8caa504e370870d282562f62f397dab1771b2c39158b98dea1c7ac5bc4c90909311e3658c468e8b1c043a258b58c321c4c922549d91e223bc3f191eb2939507e385941eabab056caea57f98daa5fe2c59c6130da26282c58c17f295d62a635c8514b1431ea438182a3118562563b987c2a88f08fcb9551fda88e47f2c49c7a905421b3446155838eb2560abb6c2a92ed950ee375943aa5a71784969588f85521c341a38328a7f74fec093588d8cb623aac3cc5e11b3961be2538596a703175c2ec87492701613685a90970336069c84294cb1f716106154832ab0731acc35c873098df106c637582baf5212aa170d7130c1d0b4e16982e10d8519e60d08fde893f19e4383849f0c99214e309847b10a52136426833cb04f123c2c35589855a5622c00c42b2f655fce3ba86338eb618cabe4c4252f670a7c19a82cea6e3108cc4d818126e15ec6c4687d0af03179c2ea57658db65cee3ba97808fd30a8c20f80a7066a0fe43f49764ae3b1a6c9e656cf823a0ebaa15c7192855571630c97cea5a34b443df55b3a4f24faa1c5c12108360e2aaafc01d2abd56a63708730ab4340141fc4b238e0e2c8a86fc75b08f6437aabbc0a71f5955ce3ad97b2aac31b243d6555f80ce04ba92ac29724a955761b483b7021a557aaaac61328164faaa5bc4a108e152ae27285e325a24daaa49c02903294fb636e87712e394e4e2ae85dd2726497a9d6c1452e314e4e27285e6a6ab4fb44784b238db62c8a989c4d10a952c161518b04a1bf198cabb955aa12b10c492d86b52b4131f605382cf035e06b4075811f04192d663d482a10e892bde27285e324a11d1626b90de8ae71d6c9c944df831e4a84ac2437b8cb618fa1b0c14f0e921d2cbd8420b841615cc1b0837b1b561bd426f437b86c215cc1058dc31b560dec22e8c8b0df2137e33186c72ae623221bdcb5906c31e141b0820b0e3a15cc30f8af726261d143bc866316223494671836f02420dec4d684df0886322cac2945b30722eac10c951b0d1e071c84a4b57a3fe26b257bc20b0e8a1bd43bc85730cc6187c38e83610f0a2c443eb988119c6048420d835f06f631f44d68bab08862d5a3ebc6190d1e3e5a3a2c7450ae6082c1b08dc315ee1f5a989d8810d625684692523da16a546c88d5211a2aa0f3a3a2c7a9041615cc33186c70c3e184c1b087851622370c9bf8c8b05461be43a28ce308360d7c3eb844307f221bc46288c32f86135490847d7ab2e1f5c6c686b92f76484692885e31af53bfe9aa93128e8b4dfc645855d0e3a0d9c3b99881311e48f461983530d1e0cd47b046338aae609a2e6c08d2d2115ce1b086330c221bac105871d162236e42e687712422338c20d835f0ae6370c3bc93772022322c15497c50a9115ce1b0921119c60d7c588841b02421ea43b889f513e21844375820b0e3a1d6c3c2810f275a36ac1ab85570b3a1df477f87450fea217444b838d288e15ca9d6c7710c221bac2ae875306e60dc4ba085e30faa4f5c1e295b30b2d4846a7784350bc6624a319c6330b9b0d843c28b111b72349430b87710dc60dbc9858dab06ae16743be95a119c604849088dc30b9a4324488951b09be516c64552119a4a185c3b8930b1b562bdcacb8d8d2a2e17dc5d54b578aba5cdc937814f2bee51ec1e88921219d18ce1f883611b7218cc21b92308c6730cc58883610dc61dc430b878506ce62046d583570aae16743be8b57309a18cc6bd4b5984161c74acb92f527592d5e91883608417082c5ac8b569f6f112c9414b5996b20d846de8d251f6e610430888bb08a245666c685fb17553ede1b086dd162227d44f887790eb630cc8ac8ce3024248cc11a8d7b30de13942f18bab1f6e14b46c685d903260644a8d8405252a4b3464593992d9d3ede2f18c330da60dbc8fc9561191611cc26f8fb70c4d45661b7877906c21d6c3b9843129561f0c8fc8dab0bc6322c2ab859d1af6137c23d982a983f106c20f8c1e9daf029c23d86d322b12d663bc87a70c260d844f889f51b7a2c4436e8ed72876338c090841b06be) (q (ReplayFast.packedGroup 6 0x9b4b704b258ede377a574d24726821eba56dc76f2a2e377a48ac657319d0eae18391a523720eac9a448758eea1dbc22d913f1ad1212e48293ea901f0574b4743078ede1dd41838dc8885b4e94ba8440d920622d448288cf0ef61d543a586412f6e1e2a183c7751b3e372c56d880f0ef21034105842d0d92552c48188b525c21954a78877515b6372c4078779081a082c21686c92a96240c45a88fd23d6169c2f785eb0be62c9437a928308861d543c683d5060e1d2cc8f442d860e203c6e5840d04162b6c3ba87550e8e10b4383884b2762505c43a8c9d18324a1c57448759b96212c3aa941727621dd43a3991c9097203c206820b060e2b6c3ba876f0e92212c2f985ef0bd62e1c6548d7d1969212e4078779081a082c48188b525c21954a788ada885b1de4661842d120622d4bf892e0885b4ec45c998b51c150c1e407840d041617cc6e5880f081a082c3818779177a4a0c48787e32a961b24350943d0eaa505c48a87e71222226c48988490b4e52743c692e1050e195456d877506f210b4bf48b5f26a2095c302830702c603ac930442d8eaa3aa414386550eea0de462e935104ae1814183830902c603ac1a08043109649a443a84bd085a06942bb4c5d98ba2fe46b5818f2f352ef640784430896111c4078dcb081a082c3ba85ef1a7223c43f193b12a961b245de991b1a4d34e6206820b101e17ac2f787790b4e2b6c3ba87550e961e3459283d5323649ec6ab4b25979e28a45f2440d881a23f48f5880f0ef21dd45928703250627ec4fc84430896111c5d695af1a4d2c969d6991894531d543a493d0881b372c3aa8a292eaa1032514c7753066372a206cdcb27622b6c3ba8755164a4f94bcd8d391452289c3d686c50d9210343838e0a9a731dd46e58b2515b61d543a392870e0e1eb43648dc6964b372c40793b1275a1dd43a493471a722c944858c9ca75b372c3ba93ad27621d543a39833057a1eb4364991cb0672c4ca2f8c34aeab105c3d85595889e47e49efc3a11ad14eb69d6880f0ef22b6c3aa874b120622d42279750a75b203c3bc8dcb15b61dd43b787550e96349c13793ad2ea235a4478913f0fc6623cc4b8c34a75b53c432a87790eaa110c22d8bad293a23242fd8dad31aa363a97fc4c7052a1a62719c6c92a95203e40787751a4e1dd46e5992115b64bd471984430eaa2eb49bf8c8d05464dc458952e789ca1772719cadb306664826bed4452b164eb4c374bbd979e2ef42968bf8901f6484ac08ada881b10349739621047e4a8a1b1c5a7120623f444d88b50a9e10043a1873d06c615c4970880f0f1935a63a59754878f51441e3821a95b7565456d8e331ad2082c6e587750ee61d543a3890b1a4e4f7c9d887ad1afa1b2497f8dc7055a5b946c7981f32454f7e4fc89fb0e061de447e91eb2506112cc108bac92171c0c15184470846242cbf44e339c6664826b4ce330eea373456d87751b96371437f877b27be349c2239283121e1f8c6b453df8eea2b6c6e293df0886112c5d6991b93f627e4ad753df9b961d542d399170eea1dcc3a392b51b8e4bfc45d85ef1b1d4986930924a9e3f012402386429d5300d401c85769cdb12842cb4e3395b6372c3ba87550e9237143bd86ff0fa21c2438a8dc71b1e196cbaf8dad1c66163c2cc99169c671b242478e6d0c7d35a6bf48b1298f74e949d84c27818641aa56dc775191a4dfc56d992096bb623c370834704c63c7c3984adb98f6082cc8c8adb0886372c3ba844f16262d7469497e911fa47ac7194b5da562243c3f197e91a4d2cc62ef921295b764646e58c7b04161dd43aa874b27be2b6c59891f7082e1ec447e91eb25623712598c7550e8e35a495a86c90daa1b5c6b58d390e1a309a56dcdcb0eea38cc48787e3312e5fa49d8874716ba2c9456d972f2aea54dc5a48b5f2ebe2cc25aec77516b938ce3bc89ad25624a0c75487010a6a38ca9efd3df323556563ba8b12a7bf64643ba874b27be565422a99238bf62eb2acacdcb0eea56545d684491a4d565669387790eaa1d2c3a48b132fd2240c45a85f51b5a4fce93d93f324354f7e3ba8d8f323231ec10587750e92565422484eb0bba4d1c0bf8d271b961dd43b987550e964f948fb92ff1afa30d458984170f5a029c48381c727bd56563aa87751b96646463d820b09d656541548bad31a614d42478b93120a233c46b865b1b8d56563aa87751b962eb4b92853504ae56546e359198eea323263dc77532323232574cc7b2fd22ba2c8fd27b19696466c8c991f32431dd46e6591f8eea17bc2f985eb13f627e46c78bad244236b2613d245184d647661a8dc72aea35f2c8dc7751b8964663ba937f1919645e3bd86c90cb65672acac6c92fc639b6aca87ac9ccf123c12b86429cc721941ed4dcb8ee61dd46e54adf866a2b7a656c6f70df232b2730ce611cda19647334e5f9cbe398ac8acda31b3e198c6d24eb18cb6195c75859138eda644a161c2c309f5644e3848630b223131425652f381260652318c6db0d0259f4996863125e61e72b43c4d12d0d643e27598d2b21b0484866590b81a6489c29884acb213048423d90c0a577641c285927785625f12910c14f0e32034c22d922103f203f493b826904c66424a4692bb0b22026424d8751065a23541e6590982f2133c040527788b649dc95f972509420ad4a5f5831824260c2c83c0d309d6) (ReplayFast.packedGroup 6 0x47dc20b885b109619642064cab88862392650d2972562123c488858f116a4f3a64ecc871b1227944f392211b35081610281aa98ff19ac13f974698fb58d440d4c5f89ca48948f74c198eaa1d2c3a493f297c71d543a58be2980f166490d47458f4e361464a8c3d0e8a365a5f9c74b0e9211540c794af19092f5605390168e8b0a7c3a24bc38b4e082a5b5c911116a244c462924711922d3a5afc7e327d52d6e3808703190a63546444b4f9b0a5cbc6da4b378e92163a472c8b5119a048c183874b11ca5edc9ce4adb89ae62ca447c449174d212e3a591f727be36823ecc7731b4d1bbe3b98bb482471dbc42587d90be62ecc425860102461dcc3a4888f0dde1f642fa8c9c911f2d3c3aa888f060e1b3c3ec884b1b962b6c21186010ede382459b4adb8fb2212c30081230ede1dcc3a485ef15b61bbc6a34adb90961f642f585ef0c021dbc3b9874915b6063c9c994af1c4d2b6e42587d90be62b6a5a7c76f1b652cde77d8c92964b1e045a747d98fb22c92594c5e723992a8e367954a9127224cc034a9f8b3651da54ec1dd24b1212e3b787d91bbe317c3b78dbf0ede3694183888f10961dbc6c1888f02460c1c3b78aa3153a2314a13823108f6224436787a50c26365461d870109ae1b84bfc84fb153e0a7404f98ef19252a7e3818613153e4db2551ca9d060e223c367847b118a509c30987a50586327254fc42f314234b254ec53502450b0e44884d705861d1254cc6ab058528be053900a945b1b04c01499d855a20c243ac47b245120c6370979b085e58823ecd2d502451f2e23d86d124510fd62ab83f48e2f1d242cb46ef8a5a2ef21fac59b0ad90b062118181279a1cf49df41238ede369444782c10ede1d24516812309ca4d1c2ee83f51c5e2cdc2f985eb17aa389c0c78d471216382465543f58e92048c9a3876f1b7e0b0460c86f5060e223c9f58905116e1b3c3b785f30bd60fd45f58d6b1802195c38f43f5858217ac60c86f5060e223c3a4812309ca4fac48288b70bba1b3c3b7818f07ea356c5a7890b196e1c7c32a865729e23a1a1fac749024613942ee818f05823064183888f27d624149a386cf0ede35ac1fa8d2916ce242c7048cc687eb195c93441238246180438b85488757195c6004123945a1dbc3b9874902462ef47174123945a1dbc0918d9486cb13f4074872282470b040918c190dea15e4183888f0d9e1dbc3aa98d527d6241448188fd118a224444d91eb06ca4a0c95a873b1c222a7454c8b6708f6491c2b685750cce19940b096bd014613f21b2c307111e4fac48288c5024663542758c1905821dbc22187cb06ca1c641d583f50cae491c51743f5953e2a6c6948449244230021d5c7750ee61d1c15993e50ddd0d9622183070dea1dbc3aa874b06ca2d9c663844b1802242cac28d2886cb4fac48288cf118a195c94c928b248e0bf46504123945a0c1c44786cf05821e9c30987750ede0de43aa874902462a8c7458e3f1c2e367c3c085f90aae13ac23d89051206241c60395550bba231444d8825031e05fc5b59247284e15d46b78281020e242c2118cc931a6116c31783ab0f9a0fd2091ca2d111e0b04183876f0e922ca49d88905118a491c32a86570246389c74384eb0e22193c32685dd09462d3c1b294f1196d0d965398a7512162d7c6ad412385821dbc2fc8bb305821e043aa888f060e1e9c2ab95552762240c44d847b0aea041c48288c5284e088c451859f0dea23f48f59283248e195c333884306f21f642238365101220c40919801046d1f66516876f0e921f642ee94af09de38ecb988caa8fb31dbc183888f2762241446292470caa267416087810eaa1e9c2ab95551206226c23d8575020e23f48f592830bf2509c48388250d9e184c1bc817f031e1f641fa8b188fb31dbc694887518fd0fd642187a708460fd446184db09b21f624ceca9d29e226723ecc223006e1f64c3a882918f92ca6516888f05820c1c3b787491bfe37ac2fc84eb17861774594818f27d634ec482890b119e328443a98d31c22123c32b88d6945b223c16083070ede1d242f785f5145a39e4745934724c237fa516c2c10bf617bc183888f0d9e1dbc3a48a2d27d624144488b5b1d3e4d1cc038e1696b71d24183876f24c228bc9a38bf316b64b046b1890b197e382622d8360945f1dbc6c14a2d858217d42fd85ef0a2e223c3b7874909ca13bc9d68e09145a28bc5e18b2924366084705890b24de16cc650887509554eb6183888f227f1b3c89f534988860d82934c6f52b210d863b78360a4c31b1c89fc47b1d7b63649d84e0b9ab65cbc69d4dcb8ede2c62594d3471651367e3b787731d7a35f69f583069ad71c443ba876f0e92129cac584cf277134e638887750ede1d24ac584a70b664ee2661c6130842624c482885a993b1dbc6ca42c185821dbc6ca923916492b6e3b78bb285832b6c3b78bb30be20b0462fc76f184e36fa62ec65711d5309e3a49346911f1dbc3b98ddc85831dcc3b78ddd0582223a5c9c0ff0a99223e3b78da48e2f1dcc3a48bbc85832c9491c8c19060e2b6c3ba876f0eaa1d243e893d70d5e1aec35c86f10e2e1a3c2ee939917260b045e18e111942195c61342c18d9e1e94309847b2dba48a4447889111622414a1392470f5e08c432b84170582588462f4b938ede2e4a60cc76f1bad2ef62f39204972748e46ca4b5f8326))))) (q (q (q (ReplayFast.packedGroup 6 0x1d549f588fd23d64a0c35393712b2a34ca11bc0a511d2048c3a2874906c20b0c2f9820b268e17e43bc83070ede1d546cf8b2127d623f48f592830d4e4dc4aca8d34814b048c3a283070d9e0d843bc847b2762241447e889123d6029494186a509e902963a4812306c20b0c05294af02fe0c1c3a293b1120a231492386550ae6241c41288e90bf21dbc3a584430892071c11b93e523ee105c19f94f123ca2c5219fcc371b3e30c211bd4f11a5102963aa81230ef20d843a2830708f64ec4481889b116a263448288c5284e00dc923866b0cd219542b98907104a23f48f5889117e623a417d86cf0e920b0c2fd87a70c261dcc1bc874b0e8e13d426a86a50bba4a0c0bf84430892071c4c884fd014a4b6c3f5833f10ca20cc1ed878d1616029c11b822311ce15a40d5841723ee212cb998c24814b028c0528b0127ca2b5a4c8d4f1148926362d5878d02be15da474c1230e8a0c1c367874906c20b0c2f9820b268e17ec2fc87790ede1d549f5890311fa47ac64e88e9193632646cf8c9f19564ad2474c1230ef20b0c3a283070e924fac47e91eb193a240c45a889b120a224446283610d9e17ec2fc876f06f21d5423d9247284e15cc32a86690cd600dc4748a29131a13f427a80a701461a9496d928310ca110c22483db18ea1e349f28599186e305cac58c14931b26444c68d9f133128a62d5811f0aed23a65718ae51b3e2baa472d0af1ff1223e0b585908e8b048c1b082c30be6082c2fd85f90ede1dcc3a48d971b6a367c4478dd2878f5cdc93784c511d10b0e16183c70e92145c1b08123060e1d149a388e527d6241446288b714522ca465b8c7696532fcc2b985351b9d28a6183874911ca4fac48188b5120a23143a2934709d60d84091876f0e22367c5148b290caa193c38897ef0e9252bc3bc8be3031e267413692249653491c4648d7894531c443ba8749094611c4ab5864c933b27044c4890b125d23963a48745268e0d840918779060e1dbc3b98d85111e374c6cf8db50b3a437c29a8dd8911f0d8418387730e924d1c6c2847b0da2048c3bc87550e96196437d857327aa2dac94188bf07aa110c45e98aa8e8b1d241b081230ede1dcc1058bbd0bd61d146da8d9f1ba64d24650474582460d8410585eb0ede2f0c3bc83070e921b3caa598cb120622d4ac1852d1b9e367c6d843c785860d840918779060e1dd43b987550e8e0f1c1058bc30bde17ac6cb89df13c2362c367954b3196240c6c888b50f12560c32a8d9326a21c1c326862f094a1d146ba92430456317a3a2c4f308f62ca21e3c773060e048c1b08749268e0f1c44788c30e8a365c6c893eb268215ca461c3070ee636146bf93eb194232ac481474586c2048c18387730eaa1d2c368847b0e8a374c65093d508865f2a3a2c123060e1c043bc874527d5223e41893eb120a231446185f51b5e15cc6bc43c78e924d1c1b08123060e1dcc1e38831111e230e6c58d491ae9223e0918773078e20c41838749268e0d849f588fd23d6241446287790e0217d494189eb13de35e422192472b5e195469194f11a7520c66cb85f51b690f1e3b98749268e048c3bc8307078e36146ba93eb0e021d1648188fd116a47ac941844318310f1e2bc87730e924d1c1b081230ef20c1c3b7874b078e1d1441893b1192a3324b9b4831920a23f446291eb248e4a0c32a94f116b51d1636887790c260bec38192831226243c46287e3284e5f0c9d882311bb2365c3a284d7133a628469743c786c2048c3bc876f0ee61d2c22195852e6e30641e388f10fc64ec49938d2e85870d8409187790f4e0c1c309876f0ee61d543a5874911ca223c22187cd0dde1b3c5148d9f174a17bc1059347174611ec9d88bf309ae24144818bb11186231445a829d284e5d4411882c316f62ddc2238831173928a66b18ba8911f35bc47281230ef21d543778a29060e1bbc09187790e02223a6cfd8d5288a61bcc2c958a945352745148ba49adf2ea41b08123060e1dcc3a48d638bd6082c9a38ba30b3a228c5da48e586c2048c18387730e92358c47287791b3e196495889131222231445a857311924b846b78bba9b3f300c5f3859d0bd6228c1059347177d35be9a3820a9943048c65083069ac70c1c3aa88e51ac61b3c95a8bae9ac7239409183070ee6300c650c659194123963b98bb508860c1c9f5890311ca2eba650c7790eaa1d246504d498b3a228a69cc5351a71228e23d93b1278a228a69dc4471911332622d83c6998f19649d54cbf98fe0f6a65bc6cf0dea5ef263bcd810a6a35d25f9d7c3139b4d049d8488fab664a0a425cd451a92198c9454361909617ac2f785f30c02223c5d3836117e61dcc3a48747139a31dc4e58d3f197e35321b0c773060e048c42585f3174e369c2f586010ef21c0cad9928308860d846cd488f909617ac2f785f3196e223a65fcbbd295e4aec9024cb782460c1c3b98cb71b4d212e4258c87197e048c3ec8779060e2e9cad98c9c997f1f644258123060e27944f38c873042348465bc7790e0656cc2239282993b1c0c7db484b8ee6212c6d3488f993a2e9a425c84b060e1b3c3aa8d9d111e2e9c2fc85fb1b363624c6a92b51b41223e09183070d9e1de43aa949d256a32da425c1230ef20c1c221884b1a42223c586842310b6240c45a88e5196f2f8c6d0488f9096223c690484b8f9a110c09183070e96) (ReplayFast.packedGroup 6 0xe846058e8f1d6e28a475185f11ad6390a1d0c1230ace1cf445e8745060e0c2c3aa8903116a232421683af0f221bdc37c8c2704162f0c461841707422b5c522885e95af1bdc35383070d9e02943aa8cad1c7a56546b48d4b08865682522c76f061602943ba8d6b0d1e30145b491dd03fe500c8af485f814a1dcc3a38e2b1d1232e4a9b959508791e461858905116e0c1c367871e8f1716acbfe87908acf0c1c367830b120a22dc3c585670e3d1e2e0918903116a1d54185878917861d14464842d1451159e2168905118a0c1c367830b0eaa188c45e8123120622d43c587890b561e942b3955510be0f542b58bc30e8a232451486f9075e02943a5972f1d1232e4a50826f2e964282514c0a51451217e183830b2e8e088c0918c7f06f2097c41b885f197d22f63a283070616048c48188b5119210b405289cd041622f43798a29ae5e3a3a45ec755060e048c48188b506162414367877b0f12166446488b7119e10b405287490c7e123c38f858f1d1d1d1618386cf0616241445b8973085a029470c8361319e3852216c30b060e1d144b983070e8a10b4052812306c238544e6820b117a23f49f549cd8ef6632a45ec8bd0246029421683611c2a1dec183874506161d544e68e0327d6240c45a87890b322cdc247863f0dfa14d46f749cd91922d7c4784999a48e231447b85a725c21cec9be442d885a1d124c8c227057521960c083fe885b048c29f8bc304160c1c43283af061602943aa87490d9e230caa5890311fa241c45a854f0fce4b8439e84170d820a7429686050bba10b40bf840907fe2e82490c77b2b352196432830b014a048c18387730eaa309c6f088c39786082c367954b120a240c462889b116a5d1c970879104621cec1ea96cf0ae121963b980a51bc214fc183830b082e216c48188b50e8e5b941d780a50246082c970877b24861c1c71e85f118090ebe1858123060e1d543a38865131a082c5e187450d9e552c4828903120e231444d88b50fce491cba386231d521e244648791046209fc23c873b07aa15c408e83af082e230c4c8892113321c9c921499990ca2634091820b17861d1418386cf2a96241c3f3830b120a231492387551206226c75488b511921e44ba3827f0c4611e43c4873b0ae208c41ea811d075e105c46189910dbe1d1c8ef89990a021b0a4ccc9210e522192490c865024626345e187550e8a0c2c18386cf2a96240c45a8789120a2314ba382310f220f5444d873b0ae204741d7841711861b7c3bd80a512421cc43838dd4924326340918bc30e8a0c1c367954b06161d5448188b511921e441ea80a5124126463b786c11322476c928835693231aec296815f0616143430289912c521cbc02a901920d6068cb5b80e7209526461ea80a531da24866db87750ede1d2c3a4814f079e24842cb498d8e8a1d249a380a51b0e0c2c1838973939a491a461c3070d9e0c2c05281230eaa1d2457483611c2a58fc3bd8903116a23243c48c071c05219643280a51b6e053c3a48123180e0c2c05287551186240c45a879107aa49644b9845b192d25ce4618903029e029492c84511a620a8c185814f24b2110c09187450e92301c0528755116a1e2439e88c311fa153c1fc88e988462c72461cd7d0e89219618387730246029418588c911e21f8c43286c72a963782432d3eb1d7d0c2e18381230cb202946ea830b10c915a622293bc86171d141858361060e048c32a80a50ad235246db94451b3121960528da890971cc407f854a8d4b4644310916286170c1c0918659014a375432a830b0c9a1c1c352430b86161a9609180a50eea6312185c65526a2139436f864b045601443a280a50a7e14f4296830b094a1a9472e8a5f1c42317c2f88be08d4b0a7427283070d9e0294091876f0e92082c5e1954b120e1f9c30285dd013210b4352806f12e6172cb9b46a58e9213942ee817f060e1b3caa588fd0a9e129402880a50ede1d2c62f96e12ef2044cafb8acf1742108c35283fc885b07fcc6d430b89ca1d242ee852d0a7e1d14052830b085a2f8471085f71ca910b618386cf014a048c1058bc32a96241c3f3860510ca07fc2168bee86171d243b786550eea18bc383935109ca1b7c325852d0a7a12a400c884b0a1a14fc1ab854300a2029409198ed05160c2c040985b07c6050c16a925903c236a41058bc310ca46c48ad81a7202521965a985e91675212e2a186df09ca484c28a96c705ae63b23a2c773014a3782352c443079919ae0ef96ca8ad344fc183442d814a048c3d285570efa1674183877506f21d549f59555120a240c462889b114a22d4ab988c92ef6057c0838655318a32fc383885f0c9a204c2478587026e17dc2968d9886c302946c382c385861c3cc218ba285870c1c1b086cf05861d5497a84431a3a4dfc64193bd16110d863b98d84867f198c37c833525150b0e05295811b0d08de38884a730de07a429440a582460c1c3aa874b0ef21d14474823708864fac21682c3014a048c3a483610be6082c9a385f9118635e211bc0a502461d1418386cf0e920d8416185f304164d1c3aa8237067e4fac95a88fd23d626b429a8e0e867f08dc05281230e920d8416185f304164d1c2fd85f91bca32846f34237814a048c3a48361058617cc10593470bf608dc58f8237014a23a409187450e920d8416185f304164d1c2fd8779060e)) (q (ReplayFast.packedGroup 6 0x6440c98bf10be6302427592c1240e178c5e091f10322259c0c9896b252a2f742ae8bd31bae367c3bc8dcf2ab261b45fc4bf195062a147508e59252a082c6eb8bd38ed6482a5a7cb4d169e28b651692c0969f2d3c5f885ef17a52d3e2f985fb1c592d365a685fb169e37625e8c6e704825caa5a7c55d26ea364a5a6cb4d0bc262245d84b4d98122a945539820940f34ac5b58bd11bb630445a78c250bf62d3422181d3038e112c502972f0aba30dcbae819103264a5498580a518ee5d040178da318860ab4b9a841719ce364c6488d81140e2c5c50197c501421b9c6e34c43814a1d54b978c430f5a241c4128c7f09422cd467a842918e931fe3038b3698ef02943aa95b5082e1ec44838825162e368c0d5812119cd31d670f945316692d362ae8c3706de2d3405293ef117a186c30e8191032628140174c37809a01442cb4b4d8bf62d34c6a8d92969b5cbc2bc8c37169a33bc70792b3282130de67e86d5256a373a613d30b30ae22f2612cbd117612d3e612896b1bb62fc42f78bd323e2064c4b38191252a2b240bf855d261602945a78b99120e10a44128bdd024226540d54c259bb617cc6de4c19a7ba4c2a60bcc1717d217cc73b4c178bd617e45f84c15ae964e32608cbd116d6376c603cdb10bf22ec25f1cbe30bf217d45e94be397d217ec7124bd19a562f440c781fb140a56ba5e8c4511a552ef623d93c684670d9c052843d07650286090869b120e20940d780a1014606ac481889b120a23143b086d508f62ba4a1393c70aee0a0425f82330ab2156c5de4bbf8b325cda5dec16523e52e8623d8a2e96eb0dc43a94b6bb14634aa5afc6d51be52d6e94a80a50ea6158cac6802e969f4faca088bf928822e62594c9e513ce0202590c0b7017a1b840474b0580a25aba580c6eb0f8d2bae7a8950695cb469c859856b235d0cfe11f833e95c71084150844715af1c0c3994aa38dae10ac3d74a45824242fa514c3cb03d60f3a50bc1a31fed0f1e1e395c523de13c4c5749cd898612b24c6c333064d1d163c187449187029435e84f1302d22f6c1185dc912702942ae982523dd1aa62ab87810d511a7e27680cf0a5113f680283fe89ef13f434f84f690f3186430b869490d34ec49a094268e6721a4399873729691cce941873310d11f66c698e672e491f2e19997988f231b243d7478b8ed260c2356c6130da2135c3564775852a093a3b9c825120d1d1637e92728dff13bc23846ef8ed204841c6469b8daa4eca334d1eb2509188e217979b06d25094b0193908b57023401745698d365c74b8f87ae88f32f0c752859b1d2111760fa809303f10d8e052803f007a0ed21b0c0a5307d0cfe121830ba2aa0c1e32992ff0c9d0b0e144976282474b545d840a586c20c2c91c8363067e048c3a280a50b3a1df418583070ee60b0c86f88a325aa39021b1c30b27ae048c3a2830b0e924d1c105877306c648e405283070bda230a19fc1230e8a02942ce877d06160c1c3b9875525aa117486f88a3067d117618592d502461d14052859d0ee61d546f38ded322e37a21b0c0a50bee0c1c0918745014a16741b087550bd2082c451879106c61d249a3889286c30c2c96a8755060e048c3a280a50b3a1e443b9874908ba082c6ec97bb268e0d8222ec5e901490d863b983611c250d8ea8b830a867f3ad43c88e408613184c3e542758cc619646e740a58cd20294185877508ba048c3a2836304160c1c3a486ef0616117c229827506164b5418386cf0eaa2ec46958569162d09d6185845f02461d1410583070e922fcc13a9347174509d609187450416110c185845308ba1c140618123060e198c367874506f21d549f5833f251624144818339118a226c45a84792ab6189401c830904ea16ac3c5873b2b050c264678849060e048c3a28bf306161d24bf183090c464d1c1614275808e09d2377c6ef25aa2fcc6484669814a0c2c3ba845d08be114c091874506c6082c334830702461d145f987490dde0c1c36787550e924d1c68e8ba30ad22c22377d347190519a618592d52472364a052c30b02461d141b1820b060e1dcc0528db51ba64b5469c8dd91b2e5eec5a740a5860e048c3bd830b0eea11743a28363041602943b98a171426325496a86ff1bb22d3cbdd90df2f1a16a42d58337067221e42fe46239a520a8c647436386161f54185844308a6117c22e87d90dde22f45ce8b7b060e048c3a289cd0d9e2a8c4828891300e224c1bc875506c605fcabe8ba886c70a8c9b9836288f311e433486228fb317c418381230e8a1f644e6830b24721f443878d908fb317c418587730fb1230e5eb89cd17a122f618588b9a4722e92449c361177d1f6691c8d968eeb1f54185476f920a22dcbe345678d9e159c46e87e3280d1d163a283070fb21b3c18587750ede4b546d199150dee1c7c5af88dc8e8b0c1c3ec86cf06161d543a487451b1252bcacb8b0d02fe110c9b9937f190d1d163a28d2090bf4bac42d43a18c260e8446d85668f231df424886fd198d1d16c51830a8acf1bdcbde430b814a0c2c6d4442d8da2224c92343af8dc250c21d0c7a916090c2e3b980a507422dd4091898d1786082c2168773060e02941d08ebf0d8e0ebc608830b03fe17b474985671c8e22e4be345678eea1dbc6b592070d1e4774962915e87430c1c9f5842d075e0c2c0528123120622d44648745117a) (q (ReplayFast.packedGroup 6 0x3cf47c981a3032e3b74b7d8f2491e33bdc45883d51c861d3c30b86190e8e37346ea8f0907ca377c9ce88f711e223143f1974710b608c420b83b69e1334c4721989b08763dca77bcf0911623bdc721839f1d363d3430b8dcd19da08d461f96551e4a00f40c38bb7152648b479e81b51e293c2645893051def390c35f874f1ee63bdc784942108263784c4d8d309e13390c4588e9b1e9a3dcc35f86b11e113bde7218f7311621afc35883a31bc23d3477b8f099dba0bdc1658c3e9def287c35f874f25ae104c4748d3095d31b3c5744e8babc63c1a726d359130d392e9d2939c9bcb093c1ce82f4916322c43a78a19143a286c30b8dcd1efe3a2c77b93111c86379c38e861b1e5e0f34a5d8e4b176e061cae9843d1bca09cc14782bd1eda3cf47b08f9302c6533c2868e4d1f0211dc6c34e4b9e5e52ec3a783cd163a22c43a38e4b076a286c7bf8e8b1dee4c447218de703663edc21e8d3108c237940c0832325ae3b967848ee5037a3c62797c8b10e9e1d1cbba8e4a9dc30a3c1384e4b943622c47bf8e8b1dee4c4472186bf0d6233b421d8441030e0bcc5db8fb7245a3cbc7708e4b022641b2770cb1d03fe370c0cb81b71e063b842ef96729f6f1d3c30c861d079a52ec202844f04e20a3c79e8f15036a3c9277bc74f0c2e1d1c1d88dcd1dee3782745c8b11c763a2c3a3874f076248b47798cec9d1738ec4588e431bce3edc745842f245a3fe46765005a2963bc27fcc72f2ba13a2e3a78de71f6e22c4745836308753fde14592a89f6f38ec458874f0e8e5dd42204f7f9bce186430e8f7f1c7603ec0b58fb7051609c41a38ff7087a516c0ee82149fef379c7bf8fb70c3218741458271068e38ec1e488b10d7e1d3c3a383b12402378499c8f769f6f3dfc71d816b0e9e0f2c0f2976e9eff4c446f3874f01fa3edc7bf95eb079d3dfe35886b70e62134430b86190e8e3dfc14781790f3e1a527dbd3110e9e0f341e5816b1eff1adc30b86b10c321cc426880fd051e551c34a4f4984fe0a0c7a04ea59106124a458cde7116252b4af38f58916300fc9888de70e9e185c30e87471e920ecc4588e3b0522042c1279295068e4aa41e58ea5029e4b1c23048b18e9e3d2411893111c86379c35f86170c3a3d643ba82952c16104c30b8dcd1bc234c4ba388b1120623a442d4f598d6e1ac43984f498752390c3a786170e8e37348238de09e6b426c71d4e678e8e1e7a721c7470caa390c3ce8e669df70bcc21e4ef78d7e1ac41788ced1d133a2461f4ea98c32186c2c584ac9d4b186430e83111c764c443a786170e8e52b46e594850766042cba5967114524d8a74fc16b04293a4e3a787472ee93a2e988874f068e0d3417192a91bca0f2a744c4272099390e32a86b11bce1adc72187309cf3379c50f8a1b07ca33b4b0e86cf07aa1afc358890511220e3c61f95dd05e6423c04f85330a7a366490f8d86871f240c42c8905118a1d7c3678427046a3d24313838f0ad636a2721ce431ccf185c6e686191c8f375432c8dde9c87287c50d8e3e9c8307fc58e4e3fa20603fc8474e3b8e9e186430e83cd062252ea717cf351e51379635f874f0d620bcc7178347069a0f3c2308de5029207bc9b14e2f8d7e1ac41798347069a4aa2716c6f30dee38f2707c1610fe137ce6f98cec9c073bd42b58f589be708d47a64de79bce376c6f98f970c2e1864268939e9bcf1afc30b86b10c321d1c6f3868f1c061e7c2698693052a383c7ca95c105e630fc712cf4f1eca0b1c76f4e179e9e3dbc1c28f069c272edc2f88d989c231784c7f4e0f9eca185c30c868f0e8e1e7c2698693052a186cb4a960704e61e1430686071b9a28746d48f6b1e763dfc07581632661382e14792a89c13185c30c807900ee1a4a701c6190c2e379c26892f69bcf376c3a3879d1bcd37ce30b86191b9a195c6ea4ded992e0cd461f4de78c2e18646e68dd50cae1f5a6f2c74f0c32187413883cb145211826e5c6170c3a0b74148824e865b1adc35f845b2ba6078c1964a93952649026cfc6090431361611a8f4e9afb3d2c3108f7e9adf044c77b4d6b89a61a4a6b1c6170c3201dc29c86929a97598c69dc4cf0aa134e6c02893c99fb510c7374cef89a221e2664c6b50d761cc2663c0e702ba068c1034cbf814a482a65bc4cf260532ae3c88663293e240a650d1291fbe0b1c89a4c9f841636fa208d81d0821326e76f8f0703463cfa63fc44123f124ee49d8425137531de25e938898eb1b9c33a970a98871d243cd4c27a97e1d4a612c6d50eae196cac99378982f1a2c34680809823308c0538afe98171d5cc8b4c078aba165a5f8c55d186d2dae38a84e10a512d3603580670b852a969b4915e950b2734c694a71ae7e4894ba14a078cee193247fc4290f21137e01f966e88072dac6958a0709be376c2018e8d154a2a9c2fc98211811100e20188ff2f2a178454285eb14de29c4bcb4a8595062a14bcb44038806305c5a685eb15062a14c104b4d94de29c4c1044038bc2100c47fc18f180d100e47f97db0806600c5f144df969a2aac5548ebf17e2114426f4bf195522aac2ae8bf10ed60dbc6134bf198162aa4555855d06de61b46138eaf16de029468c8e6f02422fc4751972f0bc23864b9f925f08f6122ca8d90be97e339bc6eb855d0be2390c9038d9f0bc63adc70c8b4f8ef655625a6c55d169a2d3c27591f12582) (ReplayFast.packedGroup 6 0x3a2476181c10b0a5a7c46c408381ce3d547678f871dba038c7608f6d1d9a486476c863d01aa012c6b7808281ab3bf430b8619007e052c54740839eaa039c76780e31d823db47668f871dba486476c863d00963bf43a686bf0e9e185c30c8ec7010600f40b480d51da6104c69483f31daa07bcb38858f196e06ec1488bf70297188476540d59eaa039c76780e31d823db47668f871dba486476c863d1dfa185c30c8dcb1d9618846e2408381ce3d547638ecf01c63b047b68ecd1f0e3b7490c8ed90c7a012c06f8efd0c2e18640a58dcb1d9618840418a8f01aa4a5476a81b902922fda041cf5501ce3b3c0718ec11eda3b3476582211dfa3b0c082819724323b6423280530072020c4308ed503721f7c411818290c33bf47c38edd1d961884761874f0c2e1d1c0f783c11da20ed40dd83851729052e7638ec3032e3db47668f871dba1afc3a787471da6104c0a588611daa07bc1e08f2507623bcc0dd8ab490c318641f981b91a522adc31e80cf227e3b620a5cf6d1d9a3e1c76e804b0c32035476a83f3037224ac6948ab7252a18f40a589cd1db10f6e43083da9e13016402e8f089eab038c7aa8eeca4371d342c893011c754866292913e9eab4864b7d804b0b5600ec04592950202486c78981c11ea9486e2d58ecf0e9e022c7b692e503da0f4a90cc08b0d7a1d34b0485daa27f186430d96d481ab07bc18b80d49f0f134489f4f099e1204e27c2c465092520f641e81369eab04d402c805d1dfa145c2928f851f0e04e42328f09903222242494ecf81d63c24767808b2c123d7a6f2c273050a0a1c1408de51ea9083e075820e9e8312e496d4de58d7e185c358861d1e82379474d4f4781e23d1a909c7eb263247de0cc96889ccf399c43c51f38a8638225a0c6b70d7e186430e828d04e249341df80ff27852cb659e8b4109222cb2791cf23032e3c0a7c1cf2303363dc2427c84f06793b3e07580e71d9d0c8e3a786190c3a09c419183cc934b26946df4efd9dfa3e0a8f2c1552981477e7018a6ca34f03f410a514b8c2e18643a3853f0c1a1a3c9cf879ea27f185c30c913ea29312dcb82513f8e5e4bda894c4210f5d15d62ab8574a15f1c74349508380ce087a7c2cf870b0a3c4a788c60d2de93c3e788857d0b023c3a788cf850b0a3c42836c16b2d0116ae02681130b554136a6180a8a097568c0c14ea9898a3aa2805c74d0b2701340288592a00b012ca0c4ff98a1a179a7dbc175099e17227c6c4cf2c21269630b861913493e0628697149eff05c4b7e4f7380f6535a744c04b1d11273630c861b1399315662a80a71bf10cb62d68bc30b61085e3a7832d2bd2085a196d2a9065a08622d5c61d0c3600ec2d54f6d85160c4c9544f61810e03a40544f5982be58ba7a6c6d1118d3d2604280a89e8f0c5cb244f4381ea3cd60bb91489e5f05dcbb74f258e9e1d1c6e583b329593c5617496449e13038c0758ee89cd319647344e939d2606d40db8ee29e0b1c8494487909def01ec10a4eef81de5b4a749cf0b03923b9a744c03d0c3a186c049810d005d39e60bc93609c9720a41034ded9bda376a705ce0b1e6d38fe0bb92649c173cac31e8f3c9c073e5c7a9863d1f11379e1cf95ca96ab3e5c7c186211e9d2ba67178f3c91d334c44748de095271d9457448b19c063d7223bc1e7246d0e3e1c78de70d6e1ac44588a1f143611dc3988e3f25f911de1c78611187e286c50f86170c3a22c46f387472106093c3458a9308ee423c07c8e2488ef379c1c788b115261a2caef8611187e286450e8a1b143e185c6e6861d0e8e420c12787850f3e2d54749816f261a33b460b823501be150c7a38f431e52361c23b8f4926652d566f386b1071e1d1c45887bf0f3e181c6e186550c2230fc30b8dcd0c3a420c127874f2ba60f34a5d8bb70886382c2278d3116aa33b41da8b1d043259a4aec4b5592462d54a944a939bce22c434586550c2e37341c78611187e1b4c50d8a1f0c3a1d1c841824f0d621f0420b8e4b19da2a4c60b908f1e69392e3a3874f07ca391c1da49998eca2662723cf451c75390e8028df3834606647774d85853633ba478d507043e05ac10c807b2ba522c61c786110c2e18746e688b111e21dd461f874f19de0a6c14783cf1d26361467648f19eb2379a458c0ff1162186430b8dcd1c8e0e3c3088c3f1436287c3a786b10e8e23c43e087bf1b96181c2678f4d2602584411a83b519d923c645886190c2e37347238f8d1bbe0e3c3088c3f1436287c6f386b10e8e1f04a888dcb052e3d3411a8ced07c64cac5e18da891630a64677438f8c2e186445883d51b9a37846ea86cf0ebe0e3c20b88f11bbe392c3d748f1871e105c6f086171b9a1b3c50d8a1f11e222c47218de707ca0fa460b879919da2a4caee8e79240630fa549c333069e0d2c61f8c97046a248c14f9356871f286c6f08a1f0c2e373447888b11bce2a4cb0e83e507d2305c676838f069e3a221c7c8b115260f9467688f10f3258746f086171b9a0f5435f86b105e230fc1c792029527378430b8dcd0ebe1b3c30c8dd511620f546ef9355273923c66f088f11162390c30b8dcd187e2a4c74d8df2952718646ea86171b9a23c477b88b107aa1d3c30e874707ca0f846ef824f076e4e7420b980891e3390c77b86170e8e373450d88f1030e2a4c2179219046263c2549c8b1163a390c77b8f051526)))) (q (q (ReplayFast.packedGroup 6 0x15cc4b14205a40e47c427585e312ae50ac4a88963127e24a40ca923323f210c44a14203a52625948f89207032a25843d586fb02fe2564445891900620bec1f891f9082e179c494943d0a5a24144838967116e209450886c9116225b499b8943024206ac10282030e3e113432f865d25b621da458cbc3322d1f2e4a989590f9625bc2fa895b0aba17bc4b085e10baa1af44c38943007a643449447cb911617bc4b085f512b65cbc4a8855d0daa22c4a2d91f9080e05fc20b89290f5e241448388c5116e20943e58943014a4cdca1695c512da258c2b989648f970acc48c803b006200fc09080a1035e258c053893f26b21b9c17987cb12cd22c62f789610bea256c0ca89450f565cbc4a8855d007a00ec01f85dd0d661b0435e8929130e108c4a19353024224fc21f9576835b208c040937f2cca599c5948939035a035c4c1972f116228842fd8a309307260c2fd85f714f5260e52685f9147122c62ae89830bf624cc4ea8a4b116206544e385dd0892060435e89b1130e26a2458c9830bf6275452586d50ec224cc2ae803d28b647e420384170f5e241448388c5104a22c409089a9014a4cdca1695c5149229042b98a4293ab260c2fd8939008217844ab925f1482065423d844f20be076c8db49b186be1da436a8a7c93074dfc1c78987127200f4020937f1a72260c55885e112ae42fc23d8a94930f02941b397ce93074dfc49e803d137a34e434d842911fa241c2a788251162516c4ea8927830262949ff48b182fe06540d5844f038a071c80d41adacce59944118081165224e4018937f0e3213ac4d888b10aba47c40d6937502fe065449e838f124e2ac48fc920b0ec21b5420b80a50f5e26f469c89070142209454b81af24fa029c4c348b1904602044c188b09507195c8e1858521ed26c641180812cce599459489390a564dfc51885f9035a288a4c1c5f913d506b6b3396651046020459489390aba4dd450a882301022ca4b339665127247c40ca892f23f2105c3b092072e5e47c40bf89db0daa1ebc4838825089e00f40d681ab038a071c80d86070a4a563a0d6d72f2526276c22791f913fe048420b87610daa1ebc483882507e247c40bf8983014e06b40e38a110a6a100a4c1c9a327ca25e249cd37f156e2cfc2fc85f3193e298c99b91f12526481c4d8817f15021da44c18a8715d228942968a8312721b24508812108524ecc3b9c1c70ee606aa53ec41d277d260e27585e312ae50ac512893914fa48cc4c14b3fa6fe2adc2758719071e2a2c2f68a7b23e2481c59f85e33102255ca158a31127a26f454a9233130d2cfe0bf937f15160e3c5588ae9146249144c38195127a517c215930b03fe241c05288251a7206aa574c4f30bcd2ade55b85fb0be628f255bca4d0be22a2a508c6c92569255e3b898dc925702941b3987e91634dfc50d488b8eb61da44b693371285208e9bf8823143d2186027804d0ea20f4a427c04f00961b0435c83309047208c5f889e10bea27ba41cc83912be17d44ab48398bf217ec51d482380a2012c27592268fbf1194030888d29b2124a007c621001e53fa3edc0f30fb5130614784c70c921a4a243c84f041903662608486812f03640138025012a025c32597eb09551f6e26185250a9911de01980432b850fce64b81f1889231ca0f7d47b014a0e920b4c1b502ae3df20a5d31d040d0356903814f2e6e034c93640c1993e2cfa041c6d12b49017697385e680233c5c00880d501be23c4008405b8c12087a029cefd08e63a2a008c08307e63c6408481ef00ba05a40418f1900ba00ec06f86170c3a052c77380e501123cb4a428f871e52014c0088051139a130c90d40538c3a185ca428efd08e63e1c5748f1902963a4c01d86b70c32186c0278ff7062200bca2d81f1173e2b142118f3105c65b34b8a40119dfa020c79b84651e7a014c02d80391e56382c11080110fb6223441c964b018209721f9c08307e601720f7c05d03de020c1f9d6fb1e7507be02e80831dfa11cc30b86b10c3a1d1c0f7814b1dce039479694851f0e2ba41f986112e2a14343df43f39e323a4c30b81f317f907be041805d02d3008cb048f3a829700ec30e861b2009017676f80e902d2520c4e6805d1eb63c340748f5d0b060384774874d0e9e1d1c0a58e891179052e07480e11dd2020c79680df1dfa11cc77a88b1167a06740518f1d2c82077c28b938280bb38ec0a58edf01c2020c06f805d1eda541c773405d9c763e1c0b49483139a052c76f80e10106016402e805b01be3bf40f783f31e723cac7058f3708ca160c24b96a11116002cb1943f3a46e344c77641ef9c76052c76f80e10106037c3a78f0b1dc611dc1e941698296037c8938edf01d203840418ee71e5a48640418f871eda382c79e8f3700963c2c26780df1dfa11cc3a686170c32165c2c28e7f14d638bc98082911e4a05d465b414b8106052c30686071e75052e3a685911dbe020c4e6816903de052c785860b1e2507be79c860b1f1505a677e84730d7a1ac428a860b1e7d052e30080e901c2020c02c805d1dfa185c30c80d51dce3cb479b8f871eda11942c18e0b092e37ec73f888308f6229c2d640d58c163e52041c05d1dfa039c0718ecf1eaa3b047c38f6d1dba3b3490c8ed908ca18f40418ec501aa3b1c08481b50296125ca8e8a10829748642c28ed881ab3bf490c8ed908ca) (q (ReplayFast.packedGroup 6 0x644c4803f0082240c47e88b523d632744a58a2d13d624a446486db31e9018e00c806311fa47ac4b0898880c74ec403189da92c34cdc4d18041269626f4494c92913f214b44ed847b12c23bf445d8978937b28b44de877f193a252a4deca2d129617cc2fd89bd150214d452149bd871219dc9768a3d301e16d41e187a2935f111ca1f40638f56018a4bec6df0dc225f24c2c04126960e245474983a4f255824c0c6553171258623d896080c71b7c031497f829e0f424b7c6dd31fd259e09090c092c3480c9a091f492b71b648f14951a9e2086c1378799079e0f2c22d9532928b08d4037806d007a00fc0388073165224bc090909c927f1ba401d8041127d250e49589a2927f13942f18514927b24ac4d34939824224ba00cc07100de01b403980189253277c2fa89ea924701149c548f98566516c1b7929304de5c9447c49198c264c8a47bd0911fb6067488548238d921eca3fac1cd20451ce6882946721b514667d6908b033241da22ac1632151113606996ff2e4910663bd865b25c10816037806d00e201cc594420386ce0d8a0d6c6cf0dae261206ac08501c24134c824019840a06b4411808101aa034c22d8019321e12b4a78826f040503560d6820501a6116c0a781f901aa087a102c823010200640d6845b040a053c3fa841924de12ac30c94f1089a1152102c519040a208c0408a350bea294228cc205104602049bf8a5e88ab261cb364205835a116c4118081003208140a787390832146400c845b029e1fd420c85b508aa4afc1b383ee91171d949be4455803209bc22a47f5879a0f443a8826f0f9712ac2cb4739835a081422d80d5040a06b4411808101a6116c0a795cf03f114662e5844d08ab12ac937444da9e209bc3cc83d08833053c2c890b90ea25f52102c1ad104602049bf8205089a115420c85190a5a1ce452685e90a7e2a2a39cc52d0bd617d429f8a3c8a3328c42f585f5144a14d45104419904602040d68205089a115422d801926fe14645188a270bea2884c8780d3095a53c413786550d325c941939337053a0aa41598333134e25f420c89c48a33208c04081ad040a113422a801926fe1464b9884a90d261ce43e587f50bea290c32b8a468feb2aa432b8aa08f971f2c5268aa10bd2124454585df23a51f2e3b2803b008217ac2fa8a3d1486291c27285df0df6145437486ed149625fcc78928b058e405239cca970bea290228cc1ad08b6208c040801901a61384542826f0fe9115622d801926fe288c53384550a3253c413797310caa1a64b9280d3266e0a7415482b3064e26bc4c089cf0666106649184191dfd146622a8a6f14ce29ec00c84ad14d61bec34986570a321384542451988aa29bc53d803b008228e42f784e514c6177cc0f8515139e1ba43768a771302330c28c91d288ab29ec2968a390bde14fc531444d840a06b422d8823010200fc020937f12ae113453d8a2314ee1b94bd586352a3e1db432a89af14e6115453586970df64d6420692031301115637297ab0eda00fc020951f08b60fbc6b4444d9046020410281ad08b6006422685eb0bea1ce4a78826f2e6219ccb9280d308a91ce600c803f00821ce43e5876d0c721acc3728a8514411f2e01f8041193e1a5c3e586350dca288239cc0410db64d2cbd58c9f0e921f2c9a38a20889b00fc020937f14621b94bd586350e921db4556844d0d2e14b452685e9268e2a2a226c74b08b6086c6b49451091e1ce2102c1ad08b6208c04080192cca599c226820501a613ac54294f104de19cc3fad72508ab0c9c154835a840b255c279845b003200fc020937f2e62115453d8a3914ee29ac380820514de4d6436d934b2eca2604bd5863514e61fd44d7420592ae29dc36a8701007e01049d88c25120a08145394455803212a4b9884f326fe222c5268aa1092215344ab8ab1003201049ac8e4d0db64d2cbb297ab0b8e2ab44de874b0b3a109c22a843f2355222e2fa89de8feb195420692028f97006401f8041150a14d435997ab0c6a1db434b444da6fe208c04081ad089a1f2c3d38019095a643c3fa8a3914ce29ac26b847b0da21e3c9ac898111165f3445f857323ea29cc99b89ae91170a741509803139d1fd69bf8823010206b422687cb003212b402085f50aae290c520847b0eca1fd452386930cae470c2be937c8feb17d4520847b14860064256804126b225fc3fa857d1116171c52486950cb2471a445c03f00824cdc4d4823522d51fd623d804123891f2e00c84ad0076010453d8aa1152a11ecc878a4d092240243c78e4d014e24f23c7c4f30a99113622d801929e209bcb9880d304075c9419382a90e5e0d6a0d6c82301024dfcb329667035a25d43d387cb12b2222c101815112b617ac3c0855712c214ac4a8844d12c611ec48c94f10fea19544a1924706ce4cdc1b188c512da0f5447b859d0f1d24664b1895b0032010425689650a6a259c3498a828feb184c44594f104de195492388bf0fea0d741af83d3089e2512226c95b12ae25bc226896529e25b4432a896d10ef31ec464444d92ae25bc36a803f00821bec29a8967184a4ec44b68905040b1db445b95870c6d080e4ac888b09d61c6448c80310aba47c4949817f12ca08144b782030a56254449481950daa47e420b87af120a241c4628825089a250c09080a1035e258c053927d127d113699b942d12da) (ReplayFast.packedGroup 6 0x1be00990b6807b285400ac03d002a24aa01ec9a3002a01bc01f807106f2189401e825922ce0e141f7919c84b318941bc806f00e2096201ec62506f20054037803d00e242d412cc3ef1082192a00bd1871fe20b2c8b14015802e005426d895700e201cc99b92d50d31005e00a933709b6005400c84351fa2096400b8957141a26244fc8275140a25e419a919a8077068c0cb8fc2802f4bd4bda83bf0405005626d82c912ae01c403986250da61c8434a80150f7a24fc91c8437002e212c1b18a04802f0064036803b007e01c435d87091265005600b807100321c8413886d30c4a0054477891b8f7e1bac21b48ef89b648e4038806f07de1d2cc1e88ee802b136c038806f07de005448d87bf0e960f3caa483ca923763a426d43a18d8e0e82477c2c913e2252c2f889de8e434f5c26d46d380e201bc31283ef09b6006400b807106de114c1e592f504e1190626d84530faa136a312c06d0592136c03995992472152a2f2c1d721a1136e0098a1a86c70b2403680730e3a154a167c0a529c10b260098a1b05924b54279806d00e648e42a642c98fa2276c35c86af007601042f2851484b31b743848730840b11ec5224013933a004c12c82c9140a08144bc8335266e255c4fc801900da01c41ac803f09b6268a102c99d0026096416482cf13e20064036807106b200fc10297ad2536268c20b89c10a3e1e043bf89eb13fe17cc2f7894b13be053c2ae986e859f255c4fc8a05003201b4038835900de00f402080732db22ca44ed847b2182464419a8979040a24e44d142c9941a1de41648913116e0064036807100260d6412c8957133a1c0c01f8a0513f21b1c3318721066a25e410297ad2536268c4e084170a3d0b2612c899d193a388c4a58443088e270451689eb0bd627c42f0976880c7067488a4031916e00fc02097ab0c6e1b14ba7401380c62854167803100de00f401d803f00e2004c20b82c5059224ac26c8fa713460fbc1c18fe0802700c44ab89f90da61b741678333133a0a7c15e8703003200ec0098017007e389431289a3125610c415d89c1088e1f3ca5c88ef09aa4cdc1b386c3141a0d8c38383d5273a27fa312c95713f2251401842cf80620b3c20b862512ae24ac26c8641057a0064037803d007e01c47e889f907de08d48b083832131210601e803f07020e0c84e464b807a00fc8b2838721551906167841712851896167841700c6189449589ba8c4b018c167803106f224ea167c063059e285228fc35f20210b3e167803112ae0af400c803f1fa2268c4fc84db846a458a167c99d00620a7c381806f00da01c403980a504b2255c495843113f224bc4e084470f9e2104477933706ce0b3c506836313b61de43ac83d527761e345e18b288063018c0188a150dba136c4e7897889b7267401884db1256268c506835f0ef2404420d892e89b700c40318a1509b31b741c4c76b0f8100c60318031142909660318a14806324a44bc80310866105c4e089a3133a0d7c8088779141900c64bc8433138201cc36e89790ed663fc1c4892912ae105c01d803f0c960bcc6648655127e2674223870305461f3c45f801700e20064138851f00621dfc4c28a2b248e295a018c99d088e1c0c15194b90f9e22fc0188e232022244c39b835f119e269c48d89b3136e136c26c86250c820964c3a464b933a0a8c22380730dba1dacc7f83890c22255c20b870305aa192c385852d0d86147c26a94b88c972674151844712ae1c0c49f851f2972192c808835f134e135c4d4464b8efe27fa28fc01700e20064138899d0a3e0d7c808877f130a1b44515451f934e1b444d943898e0e19dc7cd8389140e0b543cd864b0c0e147c280884a925310d44bc4205803201b4038843506b25eb2031c99d12520dbc031871d040a24f44ac892b266e0d8c20b83d512c227924b1c03f008231e24acc0630dea256419a86c90e4623743f1920313452566031871d040a24a449e897892a710744de493d803201b401d803f00e21bb4156893386b20bca102c20512a6276a102c93d06de24cc102844312564cdc1b193e512f9254e49789a300c62674499844b040a4ec448288432f92252c49e8979126b0ab4c01493380c624cc49a895314b6260c4d6495393b624cc49e898f193e24d403186c9276223f495a91eb135a4a1454d878114e628b44b685fb31aa292249ac7570ec2296a499c9db266e24cc48787e3276226ac34d89349267018c94292b10e761e044f5893d06de018c516893312b2259430c8c192b8a254c3b6926112c524ce49e85fb1266295c51a8619183124ce4ff893d266e0dbc03186c90c323064ae289a90eda29045de8932933b00644c4493d8032262403186c9138a24f422389d4927b267449e49cb824255ca4cec9cb276223f42a7899d138b018c364892b082e27044dec447137924f603186c9138a111c4de9707082e24f24c7ca21125324a403186c90032263c4e58447137a5c1c20b892b135528862f589eb0be628b44a549d5ae0e268a4e7d615055a27024e3c707140d26f61518ad68e6710843994063840a28140318928933b27044d789a2925300644ce406380c60dbc494892b06c610bc4bec41707aa25863b08019141a26244bc87790e061b5c93393cd1206112c45a894b2ef628b44f54929941a268c49493b1240625e44be82ad2c2a105ca1e49298ef2))) (q (ReplayFast.packedGroup 6 0x1d4a062c77f1b5d001e13b950d1006031400280071079282e0df813c936f0384bf089b6940b5bec90342b58e22194c25180d308b60cc415a82b1152a00bc0a497d4940719d44fec76d0f3927de26185252dcd27a63b586771f365fbc97e879b099e05ec020458f912e215c3b48121071655942b840d981b20c6cc1a858e93c74f5c5d749dd84864aaa144c2892fc9117622e8a948cf7099c33d935093b313442a949bfa88a4abc147826d094e1c44bf7858f30de05340b78a31165214a227bc0a71122210c8fe84f68d031a0449249a181f215324bbc08d032924b6264854c923b284c4ec892d082e10a4211842b123a26844df897706d25e6c963819115ad27665058a13006600d44f1892d0ec227a44ec86d516821ebc4ee8903120e226c41297dd035e1554c5849e993c624b43b089fd006600e401a85df2e5e27a42ba88a11136209c48181af10b61ebc0bf89f70d925f6c598876d140627742b28a05007a1a042488f6921852d0636a8b4125221eba313c6cf0c4e216a509ca1314162d6c4bb86eb1c212d6e5ad89e296eb50d421b4b5badb21dac01b89d90bc24ebc3e189f7082e1f9449648459e8a0ed21c6c21104260202168c38d108a0b42313d3410c4d29ee37684e50bbe522453d4b41806600e4bce4627806e00e43af8626967f072c0ac81372d06492a009c01316812ca60098cb6960b004c6b74ae98026305a449c01311252b5e0098b5a9187004c4614ab780262c12558c013184d2ab6009975c878f004c1e34a71802629c2554c01318bd2a8600999129537004cc834631802618c254cc013283d2a5e0099796952b004ca5f4a8f80264892545c0132e812a1e009981a9507004cc1041878026061a540c0132ef129f6009975894f7004cbe04a77802656ba539c013259d29be00997a294d7004c9524a67802656b2531c0132655297e009930c94b7004cabf4a5780265baa52ac0132dc129460099300949b004cb2b4a4b80265b1215cc01305712926009922e948f004c52a468780261a1a522c0132541290e00993649483004ca46456180261582480c013120128f6009929c9473004c8474a35802642ea46ac01311a90dde00983769463004c95b4a2b80264a8a513c013253d289600991e09447004c9264a21802648fa017c013005d02060098080943703f40f08219042a16fca1a4a15896a1f7a163cfff058e459a506c4050875281e0099220940b158c2ae84b093ff004c26792f093f34d0c0ea81c321c904de0ac813693531d849b84281814a26a20b4c10902d1003e140800e93e301248a449eb8d422a624d3c75f134d0b0e05282c28e6b516439a41f1889607c24f2c4d11ccd277e36b912893b713448a549d58c3a2dd247fc76311fd273e3ad941487171da41c54939820a24e23c7c0f30f1d271625a8f8480df13b403748f9889e23e24e0c0791ac5157e2af94b693771bd465649b781c264124d9c0a527f90ec605283b0876f02941db43b3814a0eca3bbc0a50eed26ae0ef8ca68e7f1d1c3a4839484b71cfc12d48538eca214a4d4c3672c19269e3d29554859b1d6416649a3814a411a4cec7a52ff1263e052955c87170d7c1c549898ed25192470c76311c126162df954293071b2cb6e42998026134c14c93168c570294315497d83ae0554081858510be57d24bcc979176925b64b6914d03b641124bccb9d08422dda4b6c1c7038a41724b2ce130be6258e2f78ba491df23bc21584291839258690597d892b336fc1058d9c92af1da4a3c494b8026064c35c84eb305d25163b587c6839343f40e4906892870bfc833493f82ca058c3c6493da68e130c97c493b82ea53e249cc19f2c350ed605283b492674c7c196492fa6ba036c06b85510a96025438696e29257004cb4349298066484a477d47f15e1217e4028889018e0024249484b838a0822420c03301c21f823c7c52501ad1cd60ba84cb0b96170c3cb87992d5a0e54a90855f2d691c8603c80770d2d1b4e009879b22d20a6c9f0464b87a250dc1e646418eae1d8c67f4625ab5659ca2bbc0e723ed15be01a80331f4907be0ba81ee89b70f94052836f271a0ed421791548623004cc2b97ce8593024c47d427181fa5b4a12cd0b503463ffa101c0f329d102ce37682af01660bca0d6c1a52c3503460098751186e52dc0174073806e518a038c15b027101be15a80d1013901b62bb87350add00fe009803e8083004c07f803fa45e4c043ce403d8db61a04b854031879a0c441e740198026013499f4015833a58ea009c0150406004c50d806d141a00c439e877b003227fc22192f480630f5403680151256105c506803d00621d7c0378cab1409006600a892b082e19044e0801913120a8c01e803110be0fe2018c64113820054020803127f227e2018c015007e0104018951f13f100c64bc8071002a4cdc01e8421133a00f400a80a513f2283436d8757140a1ebc37c833500622412038c03d002a00fc02086c52a3e06b2036d337002b005450a807313b601b44bc80191312268c038865512c60b24b8889f880e301bc502899d00e6268c00a86f9142a276c3b186c900da25e421383351e0901b600c806d00e201bc1ac8015127a0962039c06d00e601bc138878e86c71d8cab0427184e2136a164c06f140909c60378a05007a565c4d1801913121b24221970708a6270212cc43b2f59) (q (ReplayFast.packedGroup 6 0x428e097965b004602d428a4fe98ea20f3a7d4d1051fd23ea40d390a2a20b44bc7e981a9210d43de5638ac1157e2af4baf8aca800f05640034fe9834606947f44ec783d6591a05cc08d01712cce37986f7166500ee763803b03323ea2870c4412585435e58585f7161d3e7e7cf901c8a2b1ac435e8514a1a7101421e50d195aa0cd457050c3809a591c0c68a94a17f0d9c1d950bb833e443283aca5707654126779930897f701145fd4fcda6fe4c3a6e2c07f1b893f061b583b49f6b01e403a85c69e57134c34b8dc580f6171a4bec97d1b8a435a172c2e520913c167608dc891c73f3484081991f69146647185191e563f048394ec7807641d2761cb9d08462ed2721c3851e0937ce7218ec91be63b0c0cb8ec6a1732ebc32b8baca16f106c2148d2ea15b1ac435f82f6a1530a44a6f83b90795426604880b6a11f0b5c17386c2a11b1ac435f82f49ffb1acca024ad98d5e2b627eecffd1fba424a7fecffd034e06947da4fdda1c23f725b0c71d2b8e2d82845c4c5095d0bae16c82ea9f3f068c7cf507b86ce0ed283cc2a12be141de30986151d59411e36387592af2560a11bc237191938b637a8e2ca0631accbf64fe582ba4b7275cc7fb2d6d311e36486cd188d3ac636495931fc93aae7588eb91d553f963b187909f63058c96c4f2985ba0d4a78ec035007200cc7d84dc9ad26537c8234bfb80923f9239cc7392bda37225fbcb7b066a2dda1d5c3ab17f6196c5fb41d59e5207521d5c66307551ce633195cc83ab1ce478e903103aa4342833c30f06a52b0e0ab8ac3040d032604280330fde03243fd83350151417e82f918f096a464a82fc4bd09724632826c0df0aa5411e30e8752858b0b1461a40c990821ffc064428b809e0a2c0405035a26a41540de90ea93f327e482e914d037a43d222ace7f08a940ce7b28752a043013c0404f299e3a3ca40e181bf204140a608496baa0474154a628ff09f3b3e7481d80e11fa5406e12783b49f3b039c0718f9ca02b2ecc3318bac84930f3c8aa867504910db61b5836d14ae2a04238497b93160cd44bd50098e265fba802c5092ca53fde0ae82069fcb010c8144f9981ca03a47cc4fe1820604ea094c15d24c604a27edd0ff037a41aa725c0c70ffe392a7ebc3e100313d060248f409fab30cc19a8c8a9fa303cc76a4fc781f2154a59fc109167d3e9e3738fa58eda48527c2c045006a1f847bec8130b8615e446c4f6d91b251b4a714f69898a162c0b785c8873702941cd875281ef0b7c07b42779ed23db4142827722e93db67b4916f04f645fa7b4c279050e0a0c8b84f5da2ee09dc8c04f5b83ca567a7aac16f156d3cf62328f089e73055463e96189e6f327c72c48e38a32069c4714f2da9022bc2795c19f03423e9228ccfd70a313ca68699105037a40ca78ecf1d039e06e40e590229e3b1ce40db81b5204d001e17f80069e1b1624b3b4f0b8332065c7dc497d837617923fac51b12f917962f281d10fe917962f290309e0b2e3467181ff15e13bfe570812117013bd691591269dd3079ca394ee3b1223b8a773d8e90f7d3b8ea7b87d4858f09fc1419162802f005c7f282c680c7018c7f84edd876a10da76cc5e9161d3b5626485528dff1bfc0174ed19da251c2769c65b124118c63b686309da3127413680810c9e0a6c1e54ecf814a1864a704ecd8c1e3b2e0bb80fd12553b1615486170dce1b0a399c2a10e653b06052988495c71b5c5714b2980962ca224ac46510f621fca8084949d13089c1264e7f82c205940b390889ccf03e4264968a944f03fc39784d10a9913361128315009e1334316915505a6289cb2f4e4d82265d4a71dc1032cb138be0bc85c29c571e94a144e138052008c15d47e9888e1fa2708c5e1270137ee83c910503463f1a6e2c13520f606d40de90349adf1ac43df4d63833a06648464169a12e42147dc816920e134e6316956c90e3013c147808090cb07fc0c0887110c92f665ec91fa8937129c24d93a298f314dc298808097df1acc357804b00a214a25ecc59517961e6c253939e942f0a8caf846218c423f6489e81a92119188650b81a518f10b2e165862118692f3606988629797617c3cd48c78be217b471548bf8ece2f645fa85e917dd1d9e5e685f30bde17ac5e546ab8ece0d7c368924708f622fc463854f0d560fe2190c32126ba1b0a689c655301533fe57487a29987106c28f4a17942e42b265bd4f322aa3272656c22d0d8532ae05283e50f39329e151844707f9230e27788c2993b0d9c1f283b498f706947ef4c79a11a069c7d74c5f83523f52613c5570b3a222a60cc6e90dd65c547ff46a98ed20d7c35443318e260acc227826f28b623e4bb380930661305e03e9400977f0a5414d83b4977b1b2cc674b9fa6963732518ca8508b61b0451882692e4924661af8918856b09bc15a4381858a0e0460e4169833205a25cac29705260bba5adc08f2d612d0601980e925b52cc60229709096e4e224ccc15b0b624cf4038494b8aba26fa11bcc871332325c4a582372f76320cb978a138bea32224ccd891046d252e642894b2472325a4a5cc850ef208dc9838c871912167486f852b190508de3318c8b046e321c88f8999190508de6458c951296321491c8c970be617ac5bd8c8909d647c42ae8237191e2efc605494baf7e23743f19552909f0acca2d844f109e252a41ec6170eda) (ReplayFast.packedGroup 6 0x141c05590f900065aca69dd24d225e16ec2dc85791e7a439487b871d2b823f0c7e99101210e236440a8819263220144448feb01be3e648268d3b0a0e145c2929131138a44ca7f5d69709e644a42a480f30a2e593481d4fc3a21e3f7c074856f1fbe425c8af88d902aa0a1440a88191f0a3d0498c84bd22ae5a5cb7891529e7b400438e85b9249a57042bc90d901be039c0758f991a76154c7df8fc30a2e149428381091fda3cf47f550d9a49a44bc38e85b92b82311c2bc929f21b213cc95250d9a54243640ab92a9840e20a441588132632597409c52a5a25203cc0f9512fa25e51ea94fcc471571436686c90e1253d4a8e8f88548a5433efc94e8fcea53f15dc98c96f8a53b055c084814b02714836abe85e697f72fec906421d81ea0872597cabd167617cc597529ba9c6202485dc81314dd212e071884a95372a6c8f8445582ba1152463c5f3118d281650291f093d31b744f44a0b82ae282a420c04310813f8604a90ba9e370554a974b0581ea3c6a537c1551fc1138e3cc96988907138c24148938b6a563a39ecbf11125157e0258b0489d313a42af425b8e7a096a313c5df14dd028631380a0a52f133c0204b5d8e1a2d72160c449058145fe01a93fa86cb1b2c1b24a7d889e29f2896c17524ad24a6073892891631d6c4584c258de63092873d15d0376448a0dbd06922ba06dc89141bda25a439c0de90529ed707040e2902c888b0ef4c7e43f38aba1d4ca73917e83e30fcc0f884451a61390e7b58f3b1e06390c7a55295809a162455852938ea20f3288cc08f22314a462c4987aa517455cb209152a51307dc1e081f2a4f340c49284145828a07ca6b7c7471add49ce7a281f28f671ecc3b098aca4db1db4344879ca4cf05547c25263a7b25a342cb525381fa1542926d207313247da0a2c145099e172a811d5152045492e87591e52149092622d836704923272922c0f31a7548be46c881310523fda912cb1d161617bc588521b8f3a4bf4052843aa43303ac7d8c2831f6145de25c87f4a28f532cc275143afb64d6c2ec5119a28e02d285dc31f24a542ce22d8862868b0d141a18080a10342cc85d90930336420285dd0b3034a42ea859d0b32286065c88c5171ae023f72886c7810a3d13b627696c0a1ef400488781cd21c9435e07993a8a00306ec90d4fdba2ba405c0cc91229e574ce4a524f1b9e3654b20a9c7d102a61adc0f74bfb838a07048174153a472054c38e8bfb0a1a44326e2d10b22692fee0a992190fa21ae4a8b85d50aca628c4bb4b678e960f3a2e3c43d08760ba41da4541848218e2235d4cb03e5054e38e846b22ee054c0b787d12472171c265917085c3039c05541538e3a11ac6e2846b02a6181c1ab415388d645dc38e93d71e56545c80090d7244a14ac84585410a564f5c170815316ce4d749c185d896cf2fec7cc860121ee48bc81a8fdb241a0a145b39334a47f0aac21e522f806a00cc7dc52258c0e613a5b3c66d0cba2d9a821c4b916813f6e7ed9042a41b43940eb9044a3fb0c844865177a47245da8a4c4cf229145de38e846b099e3ed42a650d788d60d5a800d51708d605e47da821484b309648a24f2985de005c56a4f0ba002311e78591772109246e48d843a88d7311c9c687d10d6e311c91c871d1e5245c41f28c9d1d8211ac4fe50719f7e068c8384f29988e4dfc38e90d71e52327286bcc470fa21aec35793d70e3a628c8fe85bd21ae624421e50d7814a0bcc1ce824504961a4c3ce49fda41a53444fe4f9d83da4e62623c7d11f3a311c38e923922e248942838fdd2a2e435c55c4f9d8e3a48e43e88c471f3a45c68b8860724453e763e88c470d721abc3ea850731fe28342ec4f999f323e72912c60d244748ac69d5161834e06947dc4c47988e4dfc91c871d2e1e2e4a886c6070a91311e91c871d188e62442a450e182ba055c8384f2d897a12e48e24c47988e181c2f34c478fa21aec35787d5188e283417a910d1d8e48e438e8fdd23ee16f42a680f32a2e438455c8f2d2049443691c9660a15705740b190aa988f311c3e886b90e921772623c7d10d721aec91c87d523fa16fc90c8609221a14642ee85650ea255242098c472a2e4584910c5e51571311e3e886af0f821aec3ea844326fe0bd46238b1b15e22b84b838afea437070486c510da21a47f42f092198fa21ae42ec5213a24643340ce9016a3fb48e48fbc71d0a91478e6568752a3c3107c2118c3ca04b40948a251d39de62bc28e3c17b0b85470e07180e71f4146de0d18ff0a3270dd40175111a222170a8bfc08d080e06527f1cfe3219923865bd8b9d176a23845c65175832e069488d51478dda0b6c361403b8076451a772d17523353a4e7498ee49f3303ac7cc4fe3a2ba065c891416982d245fc7f1518f833a067c7ff518d8dda0bd28bfc169032e45de0d18fcea2eb45cc31e9194a2e31abcc54400781ca001a8b7c76b289145ae1dd879ca2cb1dac3e141c98392448a8b0c3172445452e14993c8837f06fc88790e5039645320dfd14b223a06fc86c514b83724ed22e4c06b00ce17226e2cfb51b8a54628a4cc170b9144f605b82ed011d44be052839f0f390b8e17197868bcb17940dd9037037a4362465d37f11951a96352919aa253133c2a95127a5be060a078c0f1007d238e471915ca21b512c21d510ba14a065c88a5105849632721cbc3972791)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c30c871d20ca283c70484d3074e020443880d50c22083cb348bbf086e10141e5420fabae00020b4ce2515a9035638e80010e8e134c8328e09141e02043a780d52cd22efc188843a828b4c6c46b40d1a2f60bf4180905280033c44000409b83b2076c8174063829e0862002c0632149000638e8001000a134cb8c807b0d2e05bc4239663180e252c25294cc800b00140a7809a819303cc894409ba49a026c00280010f26134c38e80d10bce15242ae8189031a1744be787bd0b2e498c06440d1a49a141c2808001013600143c984d30e3a034492295030aa207e4032855d26ee0634be790d3141a4fe41b6869281a3141c280850b0f2615740c4818d2f9e165c064c523195a0342059d1b7214902b63ea92248137001438e957d25490266073929c800b00043c9924d082e0014056800d07e6179c013809b012602640c9855d2f9e1ef436180b300063c34a699291064e10dc179829529be19d44b68b9d171a2edc5d7887316f502ce2ae96c30b2d02b6002871d2545001600087930f32134c926871d000a142c059869301920034b7986470c8a05a42c4920b1d9e02b2059d24d00021e4c896850b0e3a1e6414a9503028a003405996f30a46083c2c4920b04bb327421b420f851e05a67f48596828b1c748f8950281ab483492640c9a49a178c90640ada6ee10ea002c0050a1a4932002c6e5000219d434487930b76134c926871d000a01342c4858b000602042418b290a5e02b40068f0d2de6534c193871a815b162402e929124164a542738436800b000434485bb16522fec00086890b762ca47cc86e50f264934283863909a619d400281ef0caa02b40b4800d004e12ac60340ad882e2ccc2ae93771d822b347588ab4801b539c0ca84072f9d001600086890b76134c594852f01022fec4a740039e1a1f52000c003249a133cb08871d2b8215e4b318d4b05f2172c2a9806702de142c28384e9000a06cc056814503f21014064800d15ee1c7426795c105f23e640d98d4b2cc6154c28384e90a16172c03384e10a2e58442bc877700021574554852323c503269c3941d0c6a10fc1208aa8815b000c002871d1a9606cc92684cf2cc6154c28385cb02de019ca2282f92c2257042bc85250e2e5f7c05680c915ee0352006c00d21c9035628384e90a162aa40c7923f0a410326623800d1f7502b65b080c8800b493438e84cf0006598c2a985cb02de01ec6a582f92c22570400285070a1613cc27094450a2e2fec056941d0c6a301c29186c305d63a22056c3ab015a457a002c4cf0aa600148f840c9a33643fc8af90cf01d648ba057c8131052331a039d8c91819000e78880028017236442f8818800716ec2dc924d0af2000c2c4858b00160324897871d2b8213cc28380731f32453c2b78fdf212e457c89a915722a64114142851b00c24a2c24a811f1d7101ce59482730e3a491428b914f0ade3f7c84b915f226a455c8a9928b01d2125403987fb02be047c89d80af05263282064c5e70ed6535497e406180921fac030887d111a1112039c0491429002e9268003001601ca000c0c900023fc48ca919101aa4152064d01923ae473c06a906a80033c747968285019200040ae8fb92182407c06ac9c5010a201c063400180aa1fbc00087e11006220c06389c520c1032602a90c5201e0974831815d019102b680c90cf31c641aa005c71d0b724934ae080030b1644bc2bc84f30a16141c00581b3066e02b419d820f038a071c82a80d523150cee0d981c5038e41ac06a91c0841f3cb414280eb00923c74a7a87e10fd620b43fd888310fa111480690c10346083c05585f100010cde0d981c5038e418c8dd80d5a48a03cc29391fc80171c742dc924d2b8244bc2838f1d09e6000c2c585bb001642947f891952322417c0ae81a301ce012481192451652145c13987de801744bc2838f1d0b1616ec0059019219e475c8e7815d0346012425a849704e60cdc19d8b2901aa41aa24bc0eb25b9002e0758507225e3c74279858b0af23cb414280ad0016097402487e10fd6220c43e844508ff40340d190c0888b1194a80849684bb43140d1900e815b162412e90aa80170a14075800b0b1616243c280ad04bb1e5ca6a40ad81d63ec48cf40738bce111497e400b80924b72001d24d225e16e438e85791a76000c87295c11e7a141c005800d8ade01147ef909722be44d48a9815511b20a140748c76800734ec926871d1e7a000c005c1b317f6001628592450a4e024c290878f0812165c3a498548007493438e8d3b1e7a142c2838fa50b72570489785bb0af2000c0028157008a42947f8919b2322236407381a3097a206492580731f0a0de48b1827b077245ca002c50b0a0e3e942dc912f0b7615e4075815709e61c74ae080052032433c0d192a8800b03ac0ab80450e3a57042838f1d09e60a143fe8fbf1f72430425e87ed0fd61f8441f931910fa204c09c800500160034056963908fe0af419a909d0cae455412e90a09f7f055c02288d903462064b59900c9e7b44a42a485e701e615743b587bd22d6165ca73942303f2148c67947fd81d6055c38e95c109e6141c3fe92a91f711ff614280eb02ae23647c28813097a20a492e900c800744bc8708fbf21d6039c897871d21fe41c41428003105e4972001c033100a3d0487d80030a9227dc28b967f205d000e3fe803309e6) (ReplayFast.packedGroup 6 0xfce2148ce287db370c6d585f917550c261f68308874f23bc58d8c3d084a33aa1a7c34f23c2308c2158d2e869f2bfc56a842116350d362a1853d01010d2e03e98d6866f17bc2f58d8a86230aac017430da2ba180c8ed42fda03e0bfc850425d81e624ba020ccc11a1500fe0bd91e8801b1c2c294400380061d3461b80030d7a4944001800d0492086430886b70d621d1c00085e3007e010419b87308083092435e874d0e9e185c30e87470b7619543cc868d0eea2ca402083b5086e0c442ee40418c2e535c7a291f11d2610b45d3403f9dfa185c01f804084931af452391ee8083396474b847b1c0d003600689f500820922078c2191c850036078800325aa0e3c30d861d0d7a00343a140418bce000c07885b90b761d1c02086b70d621cc48f9954684933e5400140f1800236f4001861b0c3a1af40068001007d003600687de807f08644ca8f3e801b2fc455440038b7616e401f80030ed603c41a5930b0a5d000e001803f0b7616e4078800d13ea0fca006c0f125aa00342dc85bb007e000c078843d082e0d1c16e83f3132e00f454489c3151a3ccc53f41d584da00ba078c4830007000c0ea80f1000600fc2dd85b90aba32fc5f883f3088107563b5930a81e3000c1f88001080500362ae8cbf0881000e006803f0b720bf491c876b01e2000c2ae97b10b2e4f5cc1540f18b7616e43b580f11dc657ba006c03f0b7616e41d382fd0ed625bc0788e79049209741a68347069e0fcc2309665009a00340ea894e84bb00fc17e876b03de5f3c186825c885b2e8c5d2842d175909261d3803f0b7616e4124834b97e20fca124c1ef04910d261a4834b010110e621e83f3869a0d3c04043a7807e16e41d3876b26ee544a1d3c0011b46000401f83f30b7616e437783a70be625ac4c3834508711bbe01f83f30002105c6ec83a7287a0e5c47e91eb0be625ac2dc92b1066e26e49ee8dce88bb11741e64483800236f201fc483314600fa241c03f05fa1dac91c85b90aba5ec49eb951700065ea43e5403f8dde3674241803f0ffa1b743b588068ffb1bbc01f848305fa36742ae8cbf088222ec4b246ef907e120c01f86ef0dba1dac3fe91591b8620fe24186ef0dba1dac01f880792ca1ff638591f12de600323efc55d2f011bbe377803f1b862eac3ef988329f91f7e01f86ef1756370c241852d29f91bbe377803f09061d0e2f987433106258a377c483082e37843b087df1b0e620c37747df890600fc3a1c52d12c91bbe6cc86d50f5e241444898eb2dba11cc5cf403f945a00fa348c76319f1191e0fc840503e5191638680cb285d15be2789609206114be4c38436892f1b544de430987d6020201fc4830b7600fc17e830913ce367424b85ef1b110c2624182fd0dba3e6c0f7876b007e16ec2dc852f162227d46dd86150df62bdcbe78d7b092e0c246c698351b72135c368847b0ade10d44b38ce28adf0d7469289f5082e10dc6198a6b02fe41e2297c48305fa07bc2dd85b90aba2bdc61b8309306a14bc1248435092e35d45858d8f3212337224bc6dd092d14be2f7803e8493092421b44e79216322a01fc4830b7616e450f8d3105fa1b747cd8dd515ee0c246e6803f1b32125e385853915d21cc201fcda91b0e11ec36886150f521bf42169229007e19541519413192d0c269a5814f24c500fe6c387a91b5230fc01f82a106123732241c4830ed64c2c24183a7130e00046de8d2b0ed6105c21b891b19ce125c2e885ef1b26252ca158dcf10e6324224bcdbd23e217bc6c944958cea3e9a124c14f0491120e00082fd088b0fc420143f3a726063c17e43a78002376a1cbcd2b088e3242124c3e519560924aa8403f8eda1b6c01f962b24d90db62b887430ddd0cee0129492863351d480b403f807a1db49a5839727b500461da84408003000401f8dcb1f0e3bf4239871d1f2e2d546888f870c2e18643a38011066e01447018a90862f41c4872430d85220e5a078c04b01e10bf64c3843a80c31b244de403f80021c7426795131372138401f86e900c2149c172906680c31c7400084cf1372544c270803f00c203fc17e84cf041e0cdc2e542fd80d20144913835881ab0c3418c86c280c31a44a15945c807f00fc38e8001099e26e417e80d52a26138420b8061009614942938717066e172c38e82e50d21018638e84cf1372565caab89f92a26138418b8060866f16ec94b406180c20ccc1478bb4862f129c3888528807f1c7400084cf13720bf406a831701a6517401f85ca862f3c440fc42fd8e3a000426789b92a260bf491c9393080a61a486942fd8e3a000426789b91e220354a8984e105fa07cc90b852705ca0d4a17ec71d0002133ca8989b921a62834b3482dd05fa54dca2e42fd899e32742e542f99ed64102147c6c92db6208a01fc0ff099e012c01f420f8ed6172a06ac0d50002133c0b7804d01fe0a2c5248a510b964d3490d40d58b161c7400084cf2a2626e427080d52472053c230840523e1035618b9226807f149438b803e80c31bd43798c048023133c3a385bb00261e72000d24d00020354267820f0e3a570477e8f1100c23e5c76f8f3f1bca12f478b80451e0e004477e803921c2068c0e092dc841f44bcb084061800203549268f110e3a133cae08efd0072516435b86bd0af23aa47a2954509e63d947cb8f3f1e0e3e240758de51e5a057403040d58002)) (q (ReplayFast.packedGroup 6 0x396a020c0cb08861e247508e7b0f024a14487886b01aa116c221943500811e263c48f370f12108c065845b1cee0354a1a8b948f13108c06584430d9226f422d8cb327d21e04334c66911f915fe3ab8791120a240c46788b50afd1a462238b57194d15fe32d88d70afa1e22065c0cb12b115ee33a879a81970d4406580d5286a10ec8d88f751b7a1a4473e8d671d4e34342bd857f0d923052348c35101aa50d421d8f7523623ddc55b869107d2596c85a8c471b821b2461e4c4799ae04846a74c3d9b56338c2bd8c158ec638aa348c0d5286a1e8c3cf86550e960f2c48b8691026618ac3da8d0a97eb1e943b0855728165fa2348cbf50ec21a425fac6c90f2209be934890481970d445fa83e507d20f9c21d91a5151a53c410d826f1442032c07f832697eb03543cf80a5087646946b48a8c973f2a3ca5745d780ba175a5cacea31ac232f48868d0896db5394c0c826d09462a3a5b3c76d2acd035606a8356966710f412c4b23835231ea577cf231e752bb6b028f3095bb42d48a2819722352ade3c0877f1ce92ad691a9134947f008c05b8fda868b034c1a248e78dea515a3dbc4230d921eda2c7cfd51b790d466e084231a490d1638c8345285d0ade20b841f160230ca116d2ef1212208a06ac0d502a64b546de4145acd2613a06acb112a1e48ac5a6822d028a3bd406a858f056e1dac26c8765147e1c2ca5784eb13d20b942b18a8506a11c9e6fd8d631fb2065c7d7458fa5c607bc2c742b78bce01743a681ef0e52139492182b9056e10f49f18518856f0b54847851881ab08b40a28ef50312063415b88e712de173c2e88ab70dba13643b5950f24564e9c2e1816f0e4e035418781f88e4f0d4417287270f39239eb3482b724562d3411681451dea239c55a8fdd22e20b5c53f8b84956b29c40c7843b06d60e7464e48e7831e0adcb3485cf1b8236746928423059e10ecc298ce286d710ec21e836b047e0ed2116cb11028a3bd41168b4d2456543c1ac921702de27fa116c1451dea0adc915950f06b20d6c473876b0dd608b4c7f48e7a456543c1ad83592cd22b74a9b9222845b173c2e8990101aa0c3c0fc816f2222430a0a2cef5028a08b4473888b0dba16645b348e79622133c2e181752456239c2c7d2e30b1d239e59985e69117178cba247658e9a2ad2116d22b045a447c894458f91c629fc2ec422d96223bd45a68dab1b8637046de8d9d0f021b243b087ad11fa47ac9428aed088629da0a2cb11056e06340c4818f15de05fc5a68ef50b322c8c3b584d912de1b7488f84cf1f36105c2e785d10b8605bc5b6870b2cfa1cc436198450caa550414e822d06ba1bfc24789f703f2110c0a2858f28761d942ab8daa8ecb222c3d483ff10de21b44678b9511ae239c3b28e98972b316c74a8ed71c09163e5ca85570b1e222e6af888b1a6d163e1ff886f0a9e233c2c78d0d11ae341a5cacdf91aaa340c3558e72828b39746a78e57028a0ffa5b6d22b31c92d9e6d58d7b1b3a28fc2ab870b2cfa1cc46dc865511152c8e5778ef5169a48acb348b23166714b451f4b23831e179ca658a711fba10f421d86e1055649c255bc76b2a1e48ac5a6817b0b862adcc8084cb06e21bfa577caef223e48ac8944b079c4647fc6534aef96223bd40c78aedaa1e48ac6d58dc31b8236f46ce8d250f0217d437a86c90ec2242c2118d8d279a322c221990f1eaa2b9a56ec5e7228d28fe6d5954f1b851f2e059913486eb1f2c8d942b7871e28fc523422f856e0dd4117445daed6117256ace571d3a242c65d48e78c2a239cbdc877f1cf92ad63a78a4711792aa635b89cd0a512a4613394e4951b34946e184471915144e3a4879c817b144c89e80bc8a27144c88c4a89a37e43f48d09199167e448a53fc6b30d721394bc84a158b0215f486e4a0fa5aa4dfca8449f984f20a0c8b949f5a386038482249e7904650f45ee42758e72371c13a8dd68b4f0a4c12645a38b4637c42d38dfe93b336d4691841d19c10e8e5ca82ef07460fba4dcc7470f411a0e34286830101265e4308a38932b13249ec496789925bda4b1c08701123e82396d35d0e5a1ca4b6f49458cee3b821d7cad905de0ebc37095a90c560ee41128b23255524be296870b2cf6122a48ccb670f3d23be3c780272d5522ee07f872f13b1168e2d1859b1be9073e8879045039e453219bc3371b6e17a46cc487394d60eca2d8c57d096e16c242fc7671cfa2fd42fb8e30908f4c84a4b467d8cfa12749e5483f8f461e7c3b6956a8a831b9c2a0480f8ec60d7c27e48078706203a3fed1db21fa160c8ea4421960e2db42108adc8fbf45740d390168f9745740d290cc8ebf1c64762474381f2532a377c7611a0116ee0718e4a89071d843af876319f5109e210842715dd0fb65768c6f19010dde18683ed0e860ddc2dd86ef136a36745888c9f128a1ba424187ca8e870c341f689b50dde25644a284d90dd21d0a3e5d51b2c1e3f723a1cdab1a4a370c6de8db91b3a35ec61985570f021d9423d874319c61f2c9428443088e53cc2418c8b04d229c23e5c913118a604492347438c261ea41af978b23e91bbe580876b12b116ee0c783768b7330d423d8c2a8a871ea448c453d85260fba297d4911b36169c6d94483982a11e61b383e5242250ca216c4791caa168c2cd8e7087db0c341f6830d1a4a3704588842323650fb61bb818f07d9) (q (ReplayFast.packedGroup 6 0x224423d8a9312b64f1c32a941319563082248c557149e38f431887831c72150c549849119ed125e3868e2114c239ac31886150dfa399442d8905119e2d6447598bf18a5120e2118def1bee28cc70a85570c621e0c706885b120a240c467854311d6124467842a7819614fc24185f51aea108ca278903116a226c6c48d951a9255cc0908d8f054e3372241c53f090617d436a84231b121d843d789030e1a278448f8d910c6260546c7835f15263374248c6551955120e2fa8d7486731de471140cb8196322429f80cb1b6e108c24b890b1be1032e0658490854f1b6cbf940cb81960a9c19c853f0846361c36a84d71bbe1d5c6d492a70f5e1d044828903090623f2273c35f0d0d120e448889b0a9e55cc273989c8197032c153853f0672361c6d48761254e18546ea40cb8e0e271c33b97ef127a18c40658cab090617d46c398cd254d032e33b8cab1b32108c2238d8901963372248cc850bea325a19cc7050546108c3c0844720221f3c39b88fd0f610a9e6cc82a308461e043818447121626f471187cf0daa243c47e886b11da05fc44c42a58eda1e6a02cd51700b109be2ce8c0a84b75afc3074059892201646db411f8d9228a202cc4911b6a124408f803b067201646ac8d291ab61b243ab865b04de558202ccdb11c5a36bc336877f0c2a108c36489bd1046241447e8891119e22dc8f58f1f256209bc32d865f0cba2474728825b143215542ac855b268e37fc9469799133a1a7415382a500b21f74426466d8d92389c70e865b04de1eda19ccd231b5e36c4211877f0d921bec30a8785123a362c6cd87612fd24f3448289ed112222dc12d8a190aaa4d1c6bc926116b2260cc5c8dad067230c2248c66d09223782234d7a727f2009c0168469144912561f282cf195650d41b3856303de42fc64e8bbf087a27f49fc8d6a892300ec08f866d1bb634c42488a4b084628c45438a8d120a2244467988d18ba23ac7598655124a319494684951c352a3621197e90f221d5c7384a878f061854364948f0f5e2414467988d1a3639c42ab8c149497108c51886c91d761d5c3d789051206224444d88b51cd61df42ce88c9139e55ccac1865508e604847568d1718c250749468e1494631b247168e3d1c8a28a63ab865b2b261eba50cc7a50ec2502c3db44918922366247fd1ab0b0243b2248cdd509221e0c30a84230d9236a42ab97e9182a24144678c5d11d6195447f8cab0eda345247fccab0f3610ec84591ac8cdb23fc336811f11ce28a42fa84230f0236442bf8d948cdb239c08f866d14512266ad58de28cdb17d43c087a70cda116c6c487610aae1edc48289031b22278446797b906ba0d7c48b8cdd014a0f94a798765074a0a0412b83b5087a4a641258d8e8cdb108c36489bd1909047e08f8db71b6a36c469186c9084626f46cd87b7120a22dc644898129e10ce62398338823f00ec44c811f1bc112562ef893d092a56aa19cc6551f4d047e08f8d3084db5fdc85f411f91d209b450e8a191bb636646ef86f70eae1e44481889b116a36a4bbd88c92ae60a1c32a866d023e0484a7896370672325a136c8e904d912568ea85850a3643f40f4906884db376c3648d991b521d843db890511fa22442a7826d1b0e4a344c18c3f31d611cc24a8dcc84db287c54395ab127a05fc1358c97313a4dcc1af844304da53cc6764899913223fe2fa8d9684d71c4c135865291332264473c5f51a3d235e47f8e3319a522664738899088e17d464288d71d9d226644c8a298bea364a44cc7811131239e211878108763dd42fa8cdd1b120d7c5fa48d78ac65cc244cc4230d921bd494293cd121e1cdc43587e31f8921861258c7490931d843b18cde8f131b2cc3e46a388461b2494289bd121e1f8c9f4469d8d92135cbcc928d09f2028c9cd433986720a3a343c121113100eea8b803a8c5b111c583403b80762c42273c19d09f1114621885c0856f5ddc1e9418788a2061c5e98861149500ee01d80d588a203520fdc44301ab063c0fd8a76808346c42c090f0807734946e18041007603542f1896f12b103566d589590076035402082b716ea136215bc03b0082139ca1d878119c6330c645403b9b56256401d804101aa1dac15b85e309ca4dac34e843708b60d9cc069551122e4c947a28c9d196e18b4343469d8c2254dcaa742b781aa50d415b8d9d00821dac21b8c1f19c604846bd8c332466029c6dc8617021e5c547d642b780821bac308803b05525f14aa7403b92b236ac020803b19161e044738a8d0bc64a0c487886b0ed60adc653817f111500ee645869d0b1e0d4c020876b0f022a3447380d50d460d9c1f2980d2506244c424927504ae53cc51483cf03ca3d142688fc700751a8e06a8437183e460c7ab9185021e160487481eb03ca5c5428c469d9916010434e8611086a4e3460b92568d3b1e046618ce28c8b0ad451844e788b60d1c97d864501a64c4ca09435192364592065c35f0d3901066928dc11b86010422d84e71b3901064ac80d5286a0104065891f156e338c6dd8dab1b3a0d7c30a8bf4819725641a8804101aa032caa894f3301a25141128f451939032e56a8d9d0c2a032a1a8c04101aa256433b8a8d301a108c3518d9d0197242c659878112162fd41af8c6a8083370c0658443008235846aa8d650dea1e04941890f0fc655843b08d4e80830d443c48041193e) (ReplayFast.packedGroup 6 0x66488d425bb09a2c8c12c40cd814a0332119cf451e15084638c867d04220e320a2c059028a00ec2958537056a034c38c853111f602dc22d84eb321e642c028973f0c162b9c7a28143068a10f48f0825883ef405c8d981a92199051602c803b0466018427581450c1659ac994825b237d051602c803b0a5608cc03081f72fb6183c3a1814483ef14d499481f71bc237746e98dd90cb609ba0fbc535265214ac29b81f704da19546f0826f9b6a37746d3826f1bb109b638897ef29ca60645b683c90a4a07ca0fbc1f70b9e3b3c136426fa90e2322119c03b00b214c429b84eb0466182c78892052d7e265c8b4423380760164030823284db10ec136423389d614c429585370a6a08cc994826f286a10ec14094af22d228e4025928885035424a1a874304da546c7d481eb03da4d9c56c852900a212b451c802d0f463b8448c426f8a5614d430385bf2fb64814a6b87430e9a3f7424a843a83ef07dc0fa8f450c4a1c9a136d4cb2a361882119c7112fde14c4136838d046509b6130867f29ca0a343d142338a6e14ac298826109d61c44bf78a3904662d9c040848d028605f413680cf0a4a51c45128a7104ca173c238426d83e650d4a8d42618e225fbc3038a4d14e219fc13094e484cb2a3c51242338cfe2a42108c2650cfe193a030c0592e4e016401d853500c10336184879e81970ccc5e6406180b200ec03080cb04da03346b88d5d1ae6354c364877d0b3a1eb4481889b116a55cc4e7977b2b060474090847307aa35b466c93f9046503360308d2b00c200ec02c80cb019a34a46918d2d04de3482066c7112fde1864108826d019a105c214834f1a4634b46908ccf14f616741b383611a3a437c1258d2684231de43c08d5a819b1e4448288b70e225fbc37a86c9279a110c1408367019a084c1088ed10c1629c2066c7112fde03344c08b6c8503348437a843b199e048428290b5094648b4af295cb08b909b63b087571aa1099e3a5835d0f164fda065cd311a56348c1338d290196105c2148d21199e1d841f28a1108860a02065c0cb04da1e42065c2671a521dfc48188fd23d64a142218d2913863484c0a835d122e032c690843b199e04ccc29426d8ec23482133c2670922235a133c6f50d92241445b849104ce09b42148cce84db1bd466785250a0901863d28059007601842a183f704da3adc7478e6f1bae18543c197e909ce2fd44818d1906ba226c45a95732ef6232408e83d51cd20ed485f97f51d5d09b66ef8a8d120622d444d826d1b6d0fde1fb8dd70ef2125c2958db10ef2108c3d281b31b46373c6c085570b3a5fa430a86d510ee643c3d9890309ce198424788a5116a161c79c977a87ef108c0d986c9137a0fdc3ab87790f2261ac48289030886233c44d88a5116a1564295844d1afe36bc6d088770aae1674bbd95730cde643c09085548ab31de4644857f191d0fde21186c9137a324c6d984230a56208c47e91eb120a233c481845b0f024a142758da51ba2360c3ec981505520fdc21e975718751136379865b2fc618fc12b848f0899150e01d805900c2150c6db8ddb151a377c481889b116a09b66d488c92ef655cc32a98c507aa0474090826d19d9150e15a87112fde18642ac8c9112162b8c2a18a7b189d156621181b30d9226f464484230d9226f49f48903116a229444d8781190e324c2ab859d11925decab986550cde048432685559e72609a2a1c423137a242c5af40cd83ea050ca5785630e225daca5781f70ea2159406780cd1da200ba282d8190caa3ac2030c05900c200ea248c7112fde32aca1a867f1499018603084911b6e0e3c24a8da90a0a376c6ea884919da155c36486151c551246248842309d6366c6d78db10ec21edc48586f30efe1b249e689051912110c467852b321e642c3ec89cd00565cfc15494b3092a04c43058b328923108c27584910e32643cc8589cd0a6e009c015973f092a23d4098860b08760962248c4911922242c6d144918f02108c36489bd1316323c64386150ec2155c7158c67019702943b2849480c3108c15a80cb1b6e36c40308c88819713ac15a87112fde186421184911bb6325c6d486c90df25fa448288fd116e153c13380cb019a1d249db8a390f3a1e7c33f8a3489231e04248849799220e5c24b44918f02186421186c90d4626f42218c870aae12445fa89a71eea323421e8861087512461ae835f122e319c92b849084cf13ac38897ef0a5214dc261871f14721954a7287a304ce28d215ad009056914163c087831ba9125e48586a31b4512469c68c9d05d610f2065d4af059e05fcc4f8cec80b30164c258059019600ea241d4130caa3d32065c0cb10623782153c47b0d5a227c4e740cb8196348c4738d3081970a9c0658db70a7e120c211845b1af21b546cd87610f5e24144628d9b0e1a362c6d98701092236bc30a857316b236b461886db0a0a0d1c21d976c892353c4c148655152636b2241c423123e35e436a8d9b0ec21ebc482870d1b1627bc6d787010c6218546d68b59152662fc61842a7819614fc1538483084636a43b08d870daa1ebc481889b116a377c4e795731192352423981210caa3734a0d8cec89071c34211891f08b6120c36a84970ec2155c3d789051206124426b85430aaa4d2c99686310042438a2aac8cf20ee3ab437e874516b2095cc478c348a871b543b087af120a)))) (q (q (ReplayFast.packedGroup 6 0x2fbcb8a8211309e0e5cb5f91be840b0814121871d0bc24814bed94ef0ea214ac11b828d050236dc644817f074209aa146c5e1240a63fc9d7831b17de084438e8353054e4664130c335191108de2f097db29de14acb07818d02fe48143a8871d04c20a0438e85e129de0d4c2b2973f046e37b461f977f1b0d08dea77878104d608da140d73f09d61c64c878a8500a20904538426b888e388c3168913082e107c46289b5187616e4aad8c34846f08dc4c586e32e7508de11b8c9284c31784a7797db2db263fc8b2960f17de105c108871d06a609846f6919882231d3408881ef0c1d09863c0826084235cfc275821084c35f6c0bf862d19062f54609425baa36532c12d42059b361c7412180a531be50ec2f084eb240a5f6cb9f8261275e1efc3a8856502fe0634b0786af17de00bc1028a8506165eba130c5e109d65f6cb9f98ff02fe583c5f7820504232a1413082110c1d081638e8353040a09ac6f68df73116314a135c7810c5a321a121c5e1240a4b4c3a4891a84830cfcbd74205883e30ba0a2d84f2b623f6a030d51700c2016401d8145048235c46a985e12e7e447c9c09887275e122c69e8189014a35b4098820519b109060a2806100b200ec1208d591a9a1784b9f911f2702621c9d7848b1a6a06240528d570262081466a42418bea34fc6a285e12e7e4e0488f9887275e122c0c48d33014a350c098820519a105160308d3100b2447c01d805900c2051412085f51a45090669f8d41139234cc6a385570b3a1784b9f937b14e2350c01280290dc61dc44da973b026210dc66885410242438c8634145828a354cb6c8d3d0bc25cfc9c093af31fe122c0c68d6d0dd602ec23d8a2f185105160a296d90bea353469a85e12e7e4ebc245938f1aad0516b6c8d331a7e1784b9f93af09164e3c6a14061aa2e016401d8241014a01842f094ef04d6621c0a283451556116c53893af0f7e0ac4ba486af2ec1051612080a50bc2621c146826b04820ca403085e129de0a0437a871d014a0fdc6d989ef071a30c4538845b0462089c1219761083e1b346d686af028a0b343e383330c4d0fde03085e10bea0a062268d8b1b2a0fdc6c787810b3a08c4331904684d709042f094ef2e7e0184b6c93af31fe25bc9c0848b0d8a583c135828118c63abc7378ba11c310a06b9f848b08ba122437b87a9187e0a8414044899bde312c5d08e3888bb298422e426bae7e122c4b794ef04d612247408dfd1c9e2e8462b4489ae7e122c4b794ef0bea38d46248de92be628ba135d8ff0d8a53bc37a826b1b3605146c542a7986a4e3c62041458f5235e46188dad05420512135d73f091609ac2fa8379054d1176538845b2fad0a9e1538d751742363a1d0c7791b650ca66cd826b8bea3622120c24100c21ea42f0835104d6375c1948e6f1d1e346488f93af0aae1df42ce835f1c32214c757432984d60ca46d8426b8bc20d44b9f86dd0e1a14fcc6092d127024ebc21b86c1068e504c99d84d10e8629c425482f304d608f434a43298bea0ca42f083512e7e0e8467a98c1275e10dc22d973116b90e863c085e10f520d7c88f93af0aae35d46ca8d8f0b3a214a194c5e106a20ca42fa8e4f14a66304538845b04d2623c21b43298bc25cfc70f8a370e1a29c422d9731275e0ac4134974916ba4c541944241848201842f08351068b36dc2f08d992e7e36a46ef975f2e623752120c0610bc20d441a28241086e52ac4da83a10bea366c22e8d78848317841d084912956139437585e12e7e17d41c68241091112462fa8d9b1af2090422ed7bb1b590d162f08351068a10dca5589b51b1233746168d752466363a1a2c5e1068a11721a8c76b06a10d1637585e129561394b9f834507ee1226174848888bb36546c587791b120d146ba8d8f0b3a437a1c6c9ef071911364f083f7048629c21fbc9e1071b5d24538424193de09021a2c9e1048329c41209748854f3374a1d8c2c80c3447c2f080610f520a9c1a28ccb1972328c65886dd12de155c3df93af199a0294662877d0b3a31c41af8852868b0a9c2f0973f275e122c1a28c87190647342fa847b19690d1664c8ca5271e32a2153c061068a0a8c2f087a9071a4ebc6d48d990e0a377c6c38db7054e37321c6c5e112de376a1a2c345082e4b4a1a2c345088e17849c0817f071a1de4583438da70205fc653886f275e375c36e92d109aa0e342fa8dff15b63a0a1c6cdeb316638da1a2c5e112de0a366c985f51b61018688f806113760a3464b85e105465cfc3d48ddf1b0e36dc50f8da90d9629c4140802500521b8cb9d8ced0262139c0908f00851b17844dd871d0ed64ebc1a898ff270253bc36283531bda583c1468ca32efe306a146c7a905460a066c38d991b5237340a2c61310e901864dd806129565b64ad58417051a05fc2238691160e1e046d940618bc20d140a28061051905162f08417083605144da80a519ca337c66d8ce92f763372030c38d29de0a040bf85d909aa018436686cb18550e3622382a3071a0e843bc8cc30f12336a1d0c5f51b650e3666e8d8b0d5236221a2c5e10ed60d448b2938129de105c0bf8281051b284c6424281994e21bc42182810bea30c4bd98d78850335d4bd98c2c84df105c20f8b011871051620b841f136a2c046158c2d1876304c1d08c3480c30a8c22394b880b3018469780592e4e0512136d1451ffe) (q (ReplayFast.packedGroup 6 0x1c0c595a7018a15c4351418b831603141cb80c508ba19bc1ba96fb15b9062e32f80c4800f03141cb80c5029e079400398890189001e0f2800700c20314304818b018a001c03081e50c1207720f2c1e5066a46ca0f2c0610c16001a0c5c1e1031656d424841dd8b2a014418d4061818a0e5c0628a2d00c2546c1ba80612a3619fa030c3350d51001e0628301075e001c001843b0b721e7c0ee81e50679001e1d781b100c20cd400383af818a050434e843b031e48347f1433d8e961042180c42d018a11741d78007818a15e40d9919d230e0a0c35181dd03c263dc0ef90f1234a42d482c88d91e720394003830110361ed48bc88512b720af419e43afaa2e03141cb80c5145a0ebc356817f03660cd48ce9187228a0a0c0b180eb0d0e36f46e18d251b8236fc67186910d92203c15084868d0f451430191b30d0e46c2356c0c5072e031422e86a9818a050456e465f8bb251ec2c843af818a0e5c062857903661a7435481dd03c263dc0ef83af074e5b2432f91a4875f1a7435481e1018a0ebca7d838c875f03141d7897e8d531a74351c0c52bca4834316469d818a4e4ca8d866f2df60dd2343d47b0cff5bec337467da2ea067c887466f84b219b68b08fdf0352425a330d1c313ea3f7a32fd19d20b243c47ff90b501c2021446c881b1032219c4028f592ca2459cadc91788cbb066c842463f8f821acc8f7462da19a448c0cf91b28c4f056449146259f9241f40d19108883f107c47b46219f020c3230ac5230e3517663a4874d021d16e600191fa8b4741bc0cb90d48aff12dc25d91c48ae744840cc90128ae307841c6455b828203122acc6491dc11556099813100ea5a6a2a1c0f916b50c6e2c884890ea2290a124c24924ee2a6a153c2a71f560c6c89b451fa9160f3a282d1ef049229fa27ecfe7213e068c89544e78d7a29fa24bc2db05da1b0a24ac02f0ac239b2248c59500a22902244c7490b211176516833488ab250c8be444da19647642b591ca885b0e5c06242d181e60b4220fc41f1f66066483f441f8346065c7e543f788aa39fc1fb42d18a4a0b421fcc14f01890fde89c815f02c64242185c30b22810e8633a8fa4872f28b421d4345829e0d140fa438d829e522c93d438b808e010c8284345829e116cc2e433f9e423cc218dcc5f211108de3088236861742c40d18ffa828304cc098947b02810b462618550846f0ab43758ad91ffa1b0a0d8c0652105061e2d180a718990316a8b80c5066e0842062d727046e031410886010362447c1ab852f030e17ac6bc8c31014e5c54809418781aa061a11bc0c5042206c422083a70c020d5c29791b08363084406281b105a25e3c275942b046d0b4616881b0846f17ac6d9823719c10b460628211126a17ac3008357087614bc4ec91b0846f1de41a241b1926a031410881878c0210b41ab8ddf19da36dc6988da90f523e3c27340c5830e14b40c384e105a203146708c311b361094090831b088248f485a817f28f6572c8b485dc818b0b440c384e1036208dca55888b067e50ac4f7841702fe0c2c6918c89018a18b211bc18705a206c46da8db119c208dc36489351a4610ec4a98f772a6e322218dd4ab1116063c21b41878362084418d8186866b42dc667842319d50c6e38584eb065217ac19a876b0dba136467087650d8627a46d7877f063613ac19f9733068b348c6618c88866b17ac27583290c0262f40bf818f148e36d46708d791a4627643b186d506be26f427e8c8905425ccc618431b886e063c15c42d1842217ac0d841878362084419a831b0ed6061c21b85eb1af236c46708c31014e348c15086cd1b3652041af81210ed248cc3f482d1183236b46448231056a643c9048638866b13ac0d88211066a1daca15833f0bd6348c6708d791b6232246cd841b0dea111c151851f02421da43e7873b10ae225c46d838b0ae2344cab1433f855a063cabd843323cd0cd60d8831b84221804c5e818f04220c6c2f58ce0863710ec30090b706360b3660b96fc856315f42c290ee836313ac166838f0422287c6db82b103621b7438584d90d8610dc20482b8836333b41088db7059a0ac46d489571142209c44b854f113a210c0908c3f084a376c0c384371a6252ac1af82a12a52361c1ff84432f6606c40bf8c9703fa5d6a158cc3f19da37841589202859b0b3449a8d3119da0d7c20d8db70ed6084430084eb1b5250ac4ab8c97112e2284151854f10ba0fe41ff838b088605fc1ea85dd0ea2245c3cf93a70b850ca6025805100190c6e8a28603236251ec3a1825886171bb40c68189249e0aac5388a8f0b9e128c28386fe859b33b41088de11b6e5044158c9031136255c6d4426b84d63782153cff3214e44da146c8e3080a400a140c5e1031e4e02137c02d095909ae2148cec83ab6064a7284a303a9090e37b82418cb61c7a11bc42919c1084606a8058822351f4a30944f188901860c78a4514cd016601d805900c2044411b89c30e32178427592052e7e090c108853514e21d441208a84846f00ec02c8061022208dc10285350bc25f6cb078353184631cc6958d1d066a30447f74237a876090a088c0612e4e00ec02c811100c10816c6f8437251d044610285e1240a1d24c438ddb048617849028749310e04446eb97db02fe09bc3bc862d0ea20a0464841118bc248143a4988709d65b64c7f81110dd6) (ReplayFast.packedGroup 6 0x3dda162c6bf0d620bc477e84730c2e3dc47af8f931e9635f416243ef86460fba2b5cf9501e219f42b540038b6a000a2b5c7470ad61e7432a80190e9e185c30e85ab2bce1dd4589861113462c6a2d5c56b0e9e0ed400c8e1715e115ae07880190e8e05ecaeb856b12624a5a2b5d6fb0f320e761ce83ef8d7e1ac41798efd08e6185c2ec412b8e9e01ec095439d9dfa11cc3a686170e8e0a4c1ce8dc8867f006477e861728110c8e77e84730d621874149970c834b177cafe419f88962ae2078d4350e8e1e7cae580191dfa11cc7458b0c803303c4788801881e30064078819f067e067c07880190cbe19e4b34856a833f00640788175099e197c00185c281e303c422a819f2df63dc479d81a51e0503c600c865f099e000c19191c707de03e43a78aef24760ed400380f08647006432f8003099e1adc34e8df306461f4430d87470b55186e1c786110d6e1af43a786170c32187430d876705922d34a8791c714aa093c76e45ab969a1d92191c69d1be61adc3e8838f0032197c00186bd0e8e0c8c01d87650bd617bc0258aa914750c8e35b87d1071e186430d80190cbe000cc8884cf0d7a1d3c3a396470ece14a402580f30d0e10ec184879d177e0c8a19fd669067d006600c95d70b5626e47b989e48b5700642d595d682570a541d8812a8b570f94924456b9f063cea194c50d01f2580449540198e9e0064aeb856b2bd20ca22b5c0190cbe1d1c2b580650eca08622b5c65f2a0d0ca632f82188033197c77e874d2bae00641f78f8b0b5616447818f3b1e2615ac30185811c91014e2f585ef1475006634e84552bae1adc3a387d10f361e7c881829b00a60ca4a4196d713820062194c6110c2e18649cf838f0cbe1af4351803b0bde1aa42f5832914751aa63a387648d47185c30c939f071e197c35b86bd0c3a186c3b382c913820ca452a8309086d014e30b87470f3618643cf9103273e0a6c7c3869d08aa197c2f3852d23e65b5c89f80191e1e014a34ec65f0cf11a462b581268cf33fe43088f808cbf1d343a787470cbe19e432f86170c321d1c3cd879f22060a6c0b9939f0c72298a191c3232975197e7ca86070cbd1a1e35e861d0c36064c52a465f8c16197c22a86170c321d1c3cd879f22063e1c14d939f0a6a151cb6b913f00323c3c2f080538e8e1e6c3cf829b0d0e0c240298a528d0f2404220467d8e9e1d1c3a68679acd222f232fc65f0d7a1d342ea400f906621f4007465f8c0e575c3a3865f0b9a276c3cd465f8c1e0bfeb7d95d680231d3c30b861d0eea00420dec2ff0379067e57696051e32067c778433f9e420cfc76481a11e311976b3496030f3d192e00382148c7f01ac03285528c730074033812c8bb32d547128c348b731adc3588d850e6116ce035806910f115ce79f8f07032e068c79399031dbd15c663280a71c35156e6eb94611d7d1416297849689db2ecc5e18ba689c751b478d44978ae6456a24ac9911f820aea243c5070bcd073e4fc8f5c8373073c0e181b9206d11ae3de92bc88bb185c30c868f04ea3e5a22ad5f91d923cc40d48ef0856f0adc1e6442d8fbe46ca1f7cedb1e750f1ea8d984e8713009400d8023055e2a621a2c4c304090bf6390868f016e18e401397a484db2b7433e865d212d095690787be8427453485e81972239083e06e98f301b5081628695be83cb15acb2041dd8c3213aca3541458002054a062d01922be0664892406183ca09b201fce8925020952003c0c500c200fc00385b504260512003c007007e062607e9506828b053c2ca84890b2201445e586d280c3001c01f8177018a01848f483ef145a0a4c1e3814524f210da0a2c007078e572c0fb8061818a001c01f8aeb02ee03d41f7806903ba141201fc189041e05140628007041e018421685b51ea2053c1fc852b068a05ec2d98a2327761d2c95f81ed08b6062429f9517007e4ebc2719199040a377c64b98c508a9081600383d5041e16640628061085a16d45168f51029e0fe429593bb0eaa0d1494781891ade140c10284970de205ec2d98a230e964afc221803f2b9646640f6845b071233a46498da502420bf21c4c7792ae21e320c4c0610bc2083ca3d8061000e0314216814f08ba000c3cb838909b21464358855d031206345f883bb13aa125492281f888bb001c9d0820e885b4e8400187970c7e51249b5960e87f359cc23543c7800e083c30393a086e72834337433d8c064322107d7370189033e06784ec800f001c0628a2d041e0cf41b981e1071a49ec304874b12361f0a1b9c0071c22083a19ec33d041f03140a7800707f2083c0f0838d24f61d442cb81e124f60dcc1b895a703be29740a7818d30762a0418090b30c95083e06283f90362314400383c72e6e05e410743f9818a28b40a7800707f210b422e8a050cde613c21b87bb0c22539c2ae818d186e275424a445d818a053c1fc842d000e117433785b9223e5cdcb3198e488ff11fc8a9445d87f20314003845d0602447c375960e88bb0fe40628007223e5cdcb3194ca885b1764ad8859087f303141fc91f106890fe606281411e150ebe2028436872f00d401c90c0867b001c062911f0bc205049c08743309d0c6e2da943886031dac1c480030f3d07960f28679221d07960cd81a71f9d062e89d911703323fd2003c3f9018a0e5c2ad818b000e031430581f70c5a0776b9785cc800f))) (q (ReplayFast.packedGroup 6 0xb42778a248d5b044cac781508d532cdc985425784ae197e2ec8ab884af2c3458485170ec21b549d889051206233c45a855d1632197c95a844304ae0faa351cb0f0bf217d455e4427884e2b4c20e8ad08d3b2c0c20e8af48c875184a278e1a8a7b60b463f425780221bec2ae898726160dbcac7859112421ddc24781470caa1b6c321863504ae14f41e54687838e4ac2215cb7708562ed233ecda92ae636da33cc9051122256a1bdcc0b0afa0dea32fd8c316150dee3bd837a841f3d1410785e48c3b180410840d79e8a04cc098951b00ea008c2b294af01ae17921bdc6f306f5186e81f81c5038240aa21cc4390cb62b1a30cd0bd237252548de455b9bae3a3c68c8e6f0ab64f144e546179b4a04846744611942226b460045d98bf62c2a2e4c3ef161d0286003896918122f745e082ff173202845fc45b98bf6365a2d9c4a514b516ae2fc84031a0a3a347278dfd089226c22b5cda9143a15ac67645978bf236d22b9d5610ec22e9a2b5c0a11b99157e2af85f512aa2f245dc8b8f01422f3a2afcb91177625745ed80a117c914562fd8e2884c3098461844ff80223e8a27ed5610ec21d5c5a144898ef22c9222ecb791706272c5c044559222243c44d87e313ce2e6c5f68c0d13962f7a109c7790f022faa0dccf0b042659cc0dc443995962b0455d8abf10ee2b321f7c5f51615033e27580cf14490fae55c844915fd030632a8b0d018219d42fd8b13167225cc58f43b7802259da1d8c01126150e2e78e88e5061613f41c582792ffd0e76008920a871f2914535843a870f2ea41c0c5f517490c8eab083630ec22bca18dc74b0f3d0c065da82ff88522e32162c2c515750bd62238afe85e317e46d742cb8bf217ec6c542c5957e2b145668ac924c22af214bc0d116f5094e008920b0f2a24620dcc4430371085e20e880e834b0c6c180419d8c1a555a0b4c4ff12cd056e1b48ad6825712245ec40f182ca24ca060c3351629016e0ad8b3080731d2436940198aca29f2009c6d70e6500467ca801100ce0064032805b0026004200cc01100720302009d00b002616cc028804f009a186400c40c1802616cc028804f009a1d3430b8619186e17247878a7514ca29a453686592c3e382a01cc013002216cc028804f009a1d3430c8c370c0e006678791de802300e400880f11df20064060819d002203c400983eb025605a200cc039002203c477c80130072004400c80c1033a03c40098169aa2205a46df4039802200e40788f7e8073030401c419d802203c4009874d06ae58442628f450b2d03060098cef00f6004435e874d034900e600880f100261adc35887311e7e3e347cb8f910c062692008c011007203c41d8403980721afc35883eb05ea030412986b70d621cc41624039802203c41f580c100263bf401c86b70e9a1d3c35887470fa20e1c398839d071e40cc7838f971dbe3dbc25e8de5134a03a40ce815f0be617bc2f58f27042e3d4c02387ef25b6200c40c967f11b23bb42af8f1681830044078801305fd0046078801107d60a5c22a8f8701820c8c79282ca8183004c06042978022372c3a78297076a3bf423986171f0e15cc5aa8e1715f10a5e078801100260c8c2b980c1818205a679f86031f21003e00787ea802303c435b86b1002205a439882c504a6423407c850d22520a5a0b4c6b10e8e004c3a686bf0e9e361467783b3052a0bc47a790331eee0e047b74011802203c433c8c9b070d00460098cef052a00443088f81193605a2008c0f10026361400842c59f2e004c77e84730e9e185c30c8b55076e0b14687432381fe0c8a1f5c0f10cf10ec607d88f08647133c52842538e9e185c30e832304a50e1e00986b70d621cc47bc42ff98a2297443c4011802633bc14a86bf0d623fe41798010825757fc16540f181e203fc09583870a8a4954723412b8256181c1d885352dae44fc30582ff08aa3bf423986191d162cb47c4412b8bc203c46e583b10a8a1af43a6874f0bba1a1c21d843907c60ed2078c6b700261d343a786b10e8e0fac1c385450e6216e443c80f1025622f20d2d4d70bb903c62f083eb034a1d343a7874701e222f20d2c3eb0d620e1c00986b70e62151443c807b0a8e06921f5c0131dfa1adc35f874f0c2e1ac41d885450e6214fc2dc8879177e0a5417f82f32092178435e874d087e1a1c2ee43b18c0e0a5a1c3c01308b90a5e0098efd08e63a2c3eb80130c2e186472f829686470c8c1d9433f9d862ae214bc0130c2e186473040f18d7e1ac4a8d868707523bea00cc2972931004e009874700323e1c3ce401981e20cfcaff879900323bf4239861716aa2c4a165d0ad05950cfe1f28013295a15ac00c82c515e10b2e77e86171eee3e5c76f82cb1e9d0b167bb8f07070e3d3a009c56b01e23bf4239874f067e0fbc28a84cf01f2004c16283b3076205d4b8142c58ad6004c19f8efd08e60fbc28a80f901e21ac400c86bf0e8e1e74af382f123a605d48514013867e3bf423983ef0a2a03e407884cf0d6e1afc30b86b10c3205ec3cc80130e620b141f58309141227ec5008b292676195c775898a858b15ac078879907de3a6c16243ef8ad60fbc35f86b1067e143417a80f10e9e185c30e87470f821e743ba83b10bb259a42d545d98e9e0ec435886bf05ea3bcc00b8c1c87df15ac35f86b1067e143417a80f10f320fba2d5c4131e56) (q (ReplayFast.packedGroup 6 0x25b41e58403174a2ecc2d986c904862eba0eac0cd0122157429b84eb295e1ecc12d958f0a4610ec220839d24fa1dda088c5950a4a2fea066c0910222224cc0784c32d1a3d14066854d13422e4c07981d5000e19bc3e58f0b087628341f8896d0806190c3d183c3064e0a5a0eac1d50cdd0336c078f451126130c3c2855d0af2180429b958b295e149406696fb1472051c18d87a307ee20f443884df25ee06e61e58f99141a0bbc15383a7071504466ed8091022206e43d980070282563c261854d134203cc785866f141a1a9a0dcc55d0af2180428b853709d6562ca5796fb0f66001c0a0825b037210ec2208a0d0bfa25b480388b30a4e14940e3887b24fa455cc2289c508fd06e65e38c0f184a3012088c55d1126603c261968d1e8a06e42a689a101e611fc3378f0b03aa001c21d8a0d06de25b441e811083ab02943cf83910f2906e6c078f4511265a34261855d0a6e13aca5785250a46033412d96fb000e10ec2208a0d08fe49f44b6811197fe2f1c23d8be0817b3c2c2ee80f9213102462ef8091017a04440dc8b170d7a13f447e91eb09124a142218ab914ee2c3c94282f50bea2c245858b1915c2309415a8b1483732c5c35e94350646241445b98b90caa1e8c3cd83e707d2572c3b68c79308a0b145418b0d087661941f7869c8223024458e40bd81222c74050c5f9161d02463008211017a04441c38601042202f408880910a6214dc05094af0ea215940dc864105fe115409886b71e1609b4481971529660bb421d889b082a077437f84430c2106e60dc8f0b04da02dcb8a94b305d20bb4012842f076a1d1c0ee8fd708c20ada0dcc2131e8a13fc92c8443176219a42b940a18c02084405e8111012213ac29b96fb0b9e0b3c32082ff2a36096c35b843b08822834482890307e2064c0c88409200e22dc44d84030f9a1b24147871f066619540ea83ab0ebe1b9c86b8bb308ba0bcc14480d0812318041088111017a0284c689435026606e47858be301f202dc0488643188617720dcc2ff02fe5bec2e7855f0cde20f4203843a814318041088111017a14c429b943514720bfc18d87a322d2279c32a94af107a24140bf80a1116e1b12088c601042215ac42d80bd0c02084429b81110c82035c1758f0b04da06e42fc971529660bb420b843b0886077435083f111fa100c8f58a11135a3a1a175c0d702fe5bec12d866d0876110450685ab0d4210244b686c90dea241429088ef275222dc373821b0e721c7a088c5370a620d9c08890f71e8a3f5c33e4111814a5bec2e78ecf022217e41758e4d289a0edc03d90070d2e071c9ca8db285d719bc2758317080a434c23482ea822305fc08e8f45021a2fec04993a9032a47e4bd08417022223f448391eb104a06ac34382f090b71804108885b0ad763442b5485b8c0208442988537286a28e406b831b0f4645a441e817d295e513412d8aaf0876283447c90d712d9190e364865509a262e44d088dd0cda190a37fcbdd17d2375c4e58b988cfb3c2c13683b505d25c52321c7e313cd15c686b8bfa817b18041088bb7017a634430082110ad7218487b8f4510d5156e6db85f71b3102f63008211017a2eda17ec5cf1d9d02f629b85310c0208442b584eb0ae21ac4a5790f7090a1d243a885651e8a05441368f0b02da105cb399715017a0ba417685c7085e1c4417e93f70ab61ce4552457189d65bec2e785712f5212141758f45022619bc0ca843b012602941db896c85d75ea419d8bfb11de024c29386ff152a04343378317087610f405282eb07760ed22b8c1910ae23d140a88e4d0cde01ec202896d200e23bc9d481c70436456c8ab86970afa4e54748457182fe2fec9d491f9089e105c3218903120e226c4128317023a035c0d7867d27ca15c22b5c5370a6228e48b494af02fe1e7c3b6943504d615ac6c3417d879e05f4438431790b60c5a435c1511e16008ca58486190ba51345fd485d81e64e0a42dc1d9200d0e265958b6f16e630945b4401180220e2242bc0112a4d150e0088542807f004401f48538022611a05ec01101791cb6008872c873700441cd484d802249da424c01130f520c600892b8904f0044679480f8022508a3f4c0112cf11f7e00897908fbb00448fe42e580220b92175c01105d51f660088f048643004419044cd802213323ebc01127e90b4e00882d284bb004412e47cf802253523e3c01112c11ede008893a8f6700444c341ef802207ba3d8c01116411ea60088ab08f2b0044be7436180220d823c5c01132011e260088a988f070044956410f8022043a3b3c01125991d9600895748ec70044b794753802261423a7c01114e51d3600895368e8f0044be247458022490a3a0c0112e651cee00892868e6f004465f408f8022023a290c0110a410c3e008830e8e670044a7343a580220e921c9c01107250eee00883ba872b00441ca47218022495a38dc01117091bf6008953a8df70044a9c46f1802254fa377c0112a09045600881148daf0044a7646d380222432361c0110d851b3600887528d8b1b24c5c46a792da2eda33dc67b14c51a863d88823281912460a68490858326a43b086a10d4e0b0235fc6f50df63ad21b1d56106c61bba21cc439159513f63d684fd28191af636486d5164d1adeab0937917811aa600886a888d311a4bd497a7091511a62349784859f004416746b1804e) (ReplayFast.packedGroup 6 0x117607380e31fe251a482a44398872181c8cb4439887243ac02685990c1601ca21cc601026a10e489a919907de181c8cb858108ba01cc025801b062e58244af8ff100b2069c323918688bb10e48cc8607232e16040398317126d11560b88133014a1bc221cc60b2331109e7be88288843038c5949054883b59a48524409883a2bfa1f7c3ef038243aa203c27b077e45ca1f7c1b3038a06ec0e39055222a462c7a283ef02260f0404990a52302065420289b3230e0e0c57843ef9e8a1bec05943ed82ca058c0ab815d232e460487590a5077b042cba583bd0e7e162436640f981f214243d843cbac2e4d743a09468878b01f41d5d199074b58247c095c1040a0046370801087270a6c51043919fbe180c809438b800e2bc21bec7b3000d03062da837d269e1d242c980c086fb1a2c1be868d0cee16d4449980f0a6a12acb9f8a5f00e50e261be85b506490e1e1de859086fb16d418b4373963610745784363888e2c72194c5b502a50c96039860e8647426c3f4431b89c6236218bc04d24d50c4641e876d0c6e015cbfd839322950bfe27984732d1a13d426a82f19fa214a2176c1ef07650bae655938d286a1a2caa642cb8eae1de4c3542c583c25e6a15bc2af06210ad63ab959c856359d48d64247848e43da153d3d71f990a5e8a681c121e903062a385450181095e30380728373113cadb418b87de2c720bec74126ba4bea088c15d2d4903369428e23192101ce2f08072818b0d7c09095e0817b19fc136407380e6545c03992d5017a024403980c524721f4435c85df2f621774c6887490fd1031691c937f26de488205ec07325aa06e42e785df2df6024403993d7017a0334a5180c508722b22066d7a927ae48e4b6a98d10d5903160399239019902f6bd493d724721f543e8937f02fa0b3c42e96d531a22834ac786ad15b202f41a78257158102f681a8ad9204a109c2108adf07d9024603980bd03161ac4c5192d527ae5ec425885df31a20a9c9bf87d126de1abc35c85dd0e921d444ca83a50fd22fec06280f9016e2684012807f09a23f3490a83d5052e0444048429798122f146068bdf17ae5eec5fe411197661df43ab86b712060444a0740c5852e024406242a78fa21c8435c94350bba10ec3a491690a320ca43cd42978222107a0c5c5df017a01cc96a818a84af0ac447f418b8b9e5becc6894d70faa0b3c1b9417d81fe283a062cc0d02fa125c030818b087610f43c393f90d1e0312048cbbb17d602445f441b9b14601ca088c5810afa168c50a40bda47201ca048cc2517cd01ce0398091163501ce03986012e6e0842039c091163602445da8257012202f40dc85b90bbe14d42ae91f112965bec35f8111178a2f7c6068c0900e6300c3ad86cb052e1c7a088d1f102223d1433787b32b1e2834292896c852f237c46688b51241095e05e80910b2e2ed20dcc0bd0122095c0dc85b9176906e6c0781470bbe224cb4684c3286a05042bc87850c0214d429b91f10a4a31e451c96fb06361e8c93683f70982137c52481b884af02f4048829717da095c2fa8bd684af024405e829717be177c5e294350a6214dc51c831b22d220fc41e94af17fa5beca8d8256852f1454a1a80d70bbe14c429b8a39063645a441f883d295e5bec2fc8e011ca63a1412bc47b08fd091e9d48bfa817b3784048c0bd2e6e02f404882a7017a024429f8247056a0a5c12b968d0d510ad629f853516762b3c5958b470daa135c3b09379120a224444a96dd08e61ecc35482530282123c25298f916d20714c704247817a024412382a784a6096ebd486b0848f02f4048853f0a8a151c2ae82970f660ec4129956f0b221ddc35881470db6298c3418635048e110412d42978122151c05e8545301e28e40a38cfe84a7157429a85452b1e164425581470cf502f6048853f0a6a180405e8253042217243d28b53168e2dcc595877d0b3a155c6a493b11f1e2d8c48186db113622d41be8633014a2bf2129c0910a6a084e09f81dd870e2eda0becf0b1bce018209fc2cb0ab5033642e8bfa817b024429f85450a8e50d405e80cd14722a0c996831b0f462bfc32a8ae9122e2c245788b0d1626110c20e86aa819b02f4048853f0a6a15142a38a39265a1e8c32a86a3019902f6a1a80910a7e15142a38601042228e418d87a30e561c9457487b1017a10ec09f8060817b1e8c392872b0e5e45a43cf817d152e1774220856f0c5602f4129417d8ba2214c12d40bd9e8a02f209fd51b104e04fc0be41d5a6de0c9419040cd968e2cec5b18b2b0ec211ec26b8f4c8123177c04840c194721e8a048c091019a1af406084fd120a22543d981412e6e563c247968d03aa197c5958b6f168e2cec56786f731f2135c0e2851c83ab024406680c10aba563cb4697370f66050435e84fd11fa47acac58389161a63e455c868716290306048855d019a1af4449980f2d1a3d143d9973903ba0754109843b07d618641e283b7078220f43aa87a3058a4ad406098651619084e1ce876d0bb20b120eec091301e03340a387b31126130c2ae85372b1652bc63c8a392df60c6c3d1926d10e24bdc14a83cb141a3ca20eac6bd16562dbc5a38b3b06c6498437b890516c622dc3b6871f0caa4d3a066c0910aba03340ea87b3000e050405e96fb10ba19b433786a1120a563c2c888b70986044c2a6843b141a3d441f8836f0326))))) (q (q (q (ReplayFast.packedGroup 6 0x15e400291350306445404291992cd2429402180e3017e06cc13790eb03f223648f2881506f24c641d782bd2df63d247f8426f829e082602184390076545c102cb0f0bd62c72054d1870086001489a80e30366201c8c04085800a44d4021919702ca180c425882d115620ac98c88290ffe060c88a919901c606cc21c8f671ec65bec7f88085015602a44db967f0db20a7c382922909760cb42bc803a8087060c88a804321d6001489a91991e8a02ca021c183222a00148cc804323025bec12f4043800a44d40ab800706f246640c1911501c6010c1029669232e5bec7f881a7230e0ea48b182c71cc653acb1284b723225ba48ca413d827a4cf41964205830644540029135233202ceb7d80b2830702fc002817f03e63d140029135214a05fc6e280e303663fdc002817f1b8a06cc04490a5020a449a09bc81f030502e60d98ff680ff205c0ab949a80f7131c2ac864904dd00160028f11232d001626090eb036610e42c08005222a077c0f0905500f605c40bb90a511b2205440c9319100a01fc1e28ff080ff06cc21c808501c259fc28b834b09e602ac92c800680f7001488a972900f5001626090eb0b0206cc26090eb021201c440a880b01fa05fc2cc8439043e541c6288f7f23020014852893929c64794b1d9199230e63ec1bc91630a0e3b54a53834b0e1611ac398407b83c2462c0ef9055098243ac2c08599002a429408180fd09ea0204810831722e60c9c1828992802b10e403b807b043e04dc88a807f226a466405c8205214a00d48cb8167002a09cc03b81b30872180c4f9820903d24154071820d105a20bc9f896252336464423385072ad21a1476a420980fe465c89a8603041202e41ea843921d616041c68daa8413081485280b900fe465c0b38137222a06cc0f081eb03da44d4875919920aa160430180e31c76204cb7d882901660822102c1371ee6445203fc07b00fe10e410285ca840f0de418d4205826e445405c9669214a081c875810304e606cc3c28204840f005421c858b2a1d0816875815907bd04de10281370a1a4662102c13709e605fc05c81b31fe213f489a8ab502c615dc98c882b24b904de0bf8015017209cc03b807f036610e4102805520aa13f489a816301c6152c10385171fe22ad4b3f80330912200c40086030fde46648cb87b7026d081e7e395bf0a461ec2102c015087227da09bd6e9214a46440829524802b005427e9134802b06cc03f806900ee01ec13980b9232a04dc1029115040e3fc491a80e70066012421c85530536466c14a868322c6005425b84b5232e60d48c8401581ce00cc0b184392d4a4b6c301880d232e00541d5429b8172058c0248273036612e496e4207a33201fc21c83a4840b081409b919500f601dc21c94cb1fe20a6c89a8207096e12d425c91972322466cc30868930690a6e7f880e7006643ac05c82730366161414d81ed20aa146cb3f8803102e27c471d841d232d0a6e05c90eb02b209cc0d9918b14162b0c40d800710ce5a8a102c137232a02e403b81b3098207a489a905502c6146ca658ff1010a16ec7a280b2826f466405c8205226a130487581590a1a3fc401984f3232a0f54139807b00fe06cc21c8507232212d42328207222a042414d8585026e3c2440a851710fa494c23e832f232e63ec5e1813306f240a2197c07b00fe543c2e587170d1a1e7214dc4b5009209cc21c92db103258f409c91970af2543a103c0b9098243ac0ac82730366077c82a80e11082146c19742058a1a3fc401984f3232a012405c827300f606cc0b180e70a0e464425a8929222a535c85280b31fc902e6103807f087202e410291988173460410380f900fe10e40d984fd226a02e4ae091988173145c149829b0d4a464428a9163006e01dc03f807b144645cc023919b04e610e438e852d0e16576c05c845d28d2445482a9497100621ec44387ef2c9619c40ab8165232a1e148758f69232d03e621c8e672b921c2c07c4515a33610e425e84b92322465473395c908ce24ba103d18109fa081c12fcff1226a02cc55a81a72caa461a103d18109fa44d47f880e70526458c01b807700fe01ec5119173008e0a6c8cd8273036614648cb8207097a12e48c8919508ce10e414d829300f601fc2e587972d69081e0d98273230201dc03f807b144645cc023829322c600dc27e91351fe2039c10392dd226a055c1e090ea840f13f489a8ff101ce0a4c8b1803700ee01fc03d8a2322e60884023829b233609cc0d9918b0a2a415410390eb03d2445455a8519232e147412f815d08fd147625e84b92322465429284670b1659d212fc51520aa039c8b9804708721f84494883709e6097c4fb8ee48a33059425f86032d49081e0d9829b0526458c27e91351fe2039c8cd8157040e465cb188819084f160409e420782ae3fc4073829b233601dc03f807b144645cc14982730872146485280b3084e081a28cd163006e011c21c8735232212f496d87eb103220cca4d8239222a595400b451581ce45cc0429651100620eca9e44fd887229721d5c7b72149001621c83ab000913d685284b3099e13242619197232263ec8ca816108ca146c2be8493110a202c092869109c70de400344df8006172a260c439096305acb7e44ab88720862252c10b2a59122607188471095031e82580c688ff3d14852443988724662234c2871e81) (q (ReplayFast.packedGroup 6 0x94e00a825284af005412b4091802a0242039c01500e50d2600a838e865f005435840cf802a033a193c01510e50c7e00a8eca849300541244265802a099218bc015173d0c2600a8308860b00541bb42f1802a0d32168c01506910b1e00a907485730054766429b802a31e214cc0150c8900e600a8038851f00544ff426f802a590a12fc0150531093600a929682b700540ad4241802a230a104c0150f5107e600a8aac83d7005453841e9802a281a0e7c015154106f600a8a96836300545454019802a00620d6c0150e9d04be00a8a6a81e3005452a40d1802a293205fc0150571020600a8a4880d700542b04069802a28f2033c0151471019600a88d480a700545154051802a2892017c015005d013e00a8080809b14bc30d404b814a1e5200ec7570d921eb448288b70de6090200dc01509d602e4078829d055e0ff40bf8a24802b019c03281eb043e005402981eb0c7e006c02681cf2ed60c5c4b580012955006e0e7894f002a0134498806700ca012c0038601212a016200ac1e9035a014c032806b0aa2005400d801d1556274c55381cf00a625ac4988051321e07e44cd401d80ca007402680670097087cbb5401d80a601940358551002a006c02681cf1262019c027804b00d225c44ba89470d921bd421189bd051e26344a0401b80a602fa00ac06500a60134027804b00d200549f2835b064e034200ac05300ca01ac2a8801d126206c431f81cf000e11043a68783002a006c4a0401d80a60134498806700ca013c00e804b00d206c405e812f27ca5d341aa80d1800a03444bd899a809b014c032806b009a07ac2a8863f037a07a205ec0bd06e906f602980bf1262001c05284e100a2634c0bf8443031e2fc49bb8053126206f455589d313362a9c0fcc90b14b106f649881cf037a07e455989d7133e2984364876126e507e60fc85eb14a507e649885eb13a2264c4858a7883d707a40d6c04d0c02014c498806500d6063c02c83172e5e157430392050a990136498806700ca014402681ad03d618043068595042208520f5c1b10359047e37b811e83d3253c0e7c1e900ce0194b53405380a6019c03296a7039e180402992d51262019c0328051009a01a4035860d0a6a1654108883912e9073e0d8805380a60144025870b09d614a2029c051009a301c029860103d224c4108894e80a707a40e78bf100a606f20f4c04b009a2fea0e7d2d5143d06b6025804d03e606b20dec03b175506b6025804d0bca253a0cdc36f079d06663638914802b0194034806b0e52154c00a855082f719540bd401b809e012c026801b000a06f44a741978daa3af20c1c119232606520bdc6e51f4905661a98ded000900860108027005600b415d801e8297482417840b989c202e207cc0a514ae1b32078c6ed05561b0a05fc04b00a22dac31f40b98dda1b0a05ad44502a61e82059c769302502b619a8b1b011f0cd4204833515e1021689d81bb222d01e6047806e8087214c413401f8dba1e2200dc01f00ca006c05b850d20d1007e7d08043003e24c2021c639203d007e00f905700ca068c83490450c16541a00fc01f0c72407c026902f0086013c537815920a609e463e401f80ce007400f806906f201e4827824d010a0ba482c8383075902160348379003e01e4827824d0086013c026905304f240bc0ac805120c601547d08033010a407c53783831032416416e800501d22d047a084b520d65bb4830407986f201e2042c3792abd01e6033801d0c51010e0289063009a161481740158e9a0d62007d663000648aa002c00f226a0014255400f8086003c88a8015232e4664b3480b2801f00548cb800507da07f421c817f010a010c0cd8ab522161beca3d91872c5a01541d48de70f6e008c8b1918100f212cc26584d3016e02d401b827f2322466c27982bd001d01fe03f87fa810b00548cb80050872039c0718ff120aa133c042919881535d2c9168589059d021628683cb2b81010e1f78005157100561f780050872180c5d54005887206cc00291350086415404290eb008a055c00a919701523fc401980e7015a445404991990c06160405c89f705a2080c28585010a0e1c348c886c309760c7c078832d04be22b40e792da817300548cb8085000a44d430184390b2a00ea056c04320aa001489a80a91fe2039c0569319002a465c04290eb02ae06cc21c8109033215dc27989f7232a052cb1e40a9808602a482a40ad902a00548cb8005226a021487581570366109a00ac005226a0214875804320aa00540d98b2902ea05ec85291810206586440d88151026219c40588291eb206b46639163230e3c547f8409781e627dc16885250dbe025a054c08b2c124662042c47f000a44d421c811d010a039c7f880f90152465cc7d86031b3902a60029135002a05bc2104085810a010c82a81e9222a001489a819701710216002913502ba0474021905503d244540d98439105620b440588ab2a4602148cb98fb0c062f0c8cc85b1232a5a3427985110ff23fc2042c04320aa00540b78b288087001489a81b30872038c0c19115008602148cc9669214a02a487581eb1fee20a43ff96fb1fe259fc28b80ac8153082400291350306445404291992cd2429407180bf036610e409a810303f202a40bd826f0b961e648cd9177232a5ba48c884bd080e499a137c4b3098a1fd48ca42098412) (ReplayFast.packedGroup 6 0x1424283842d1621016e004968d2359002600b9145006e46c40b28603020215e407b84b7065a229c45488832632271424991a908c600242648485228a13cc28485071ffe10b41704037829e00da024c0e7040e3ffa01bc589020205bc00b914501c6016c26785cb00c6467405480bd0f0a00dc2c591ad00920b3c0758793236a12e414382012432461c14780ff0516194414891790f6a18f45cb40eb8f0a05bc00b9145049a0edc00291a5038e4862071c017228a058c0ae919d216a053c1de405b8202162c8d68589006e3674105814f1b7e012400b91451756619c0e381bb234a446c08a8f47078246d4002919d097203ac9974037806a00dc02d90b4818f181c8d9408b81d6039c07180c7230e3ffc82c852b011503de07b8101802e095c8d940f781ee040401d810101ee3d1400b85e90bde02f4a8b8b52820303dc7a28517002e04042f880bd1571040600b8bab10be232cc3340f78a2e005c8a2814f01ee46c43018bab30ce071c0dd85fb234a446c7ce937f1b8503de0a785170b1646b428d9059099e0972063c0eb01ce038c8c38fff20b259ccafd85030a1e0c3a00bc45d06ee053c00b40898a4a46b2040c3a5231d005e22e837720da446c00b81e320b2129485a91b308ba03f40068081231e001c2868f81014a51242f34081a16a04148d88161011206cc092813710110036c3281690992141c76a854b2d1a003200bc0170c1246ca031c7970f9d005e031801720da05ac0a881e3010254b485a4081a9f6446c0829059011206cc7ff918f018d005e836911b02d6042c85a80f702020e34b428fff005641640e880172cfe145c28d82b0802f3ffc82c80e100aa463c01488031002020498c919d2c2652a415e85a7002d0406836911b01ee3ffc043810b216a463c08081b303c64164063c0e116222c3c2f480c681ef052410e4081806a0f540af80810fde12cc2e14081a33a09e4141828704fe01948bc9187236a459c04091a881db13143cc83c30f9e11b4b5c4065a33a09fc0b3916680b7459c1cd922c80673d14136402d81fa154c38e96731ffe00cc29291ad0b0a149c02285170212073409c881b1032214444489c5235201948ce805b0e5a001401680e9234a11a41ad872b2369016e28b8525235a161408481cd0272206444489c52352206c428871d2ce6079c8d2802d117646d425c849308c662da016cfff006600140748283167e11a41a0805b06f246d400b802d2361019618f8065236a00141429042811751a415e808b01da03dc16b82e722ce1484afd8a2705f60d1c18991b5125a1f6c8bc91a9235a088411c94c92a55081e07580e3230e4164b3996450dda140c16b8521061e57ea0e5d145233a058c01a93350c020d5c3c2933282cf467413c8283050e45e48c391b52d3a133207dc4b7097646b423391a8810304043158473052203ec12f91b10976020485a986502ce46740bb83bf072646948d687330dfa446c87885830396081c3ae408182e202020b3c25f2362059c1ea84bb0202008c0158225062a11cc14890b5058e6194adc8251057a0b7c169861f1ffe10e427988bb08bb182c8d94439890221fc44087fb1022618c0929059000e4d72113c22705b21dd220ec3ff0c1a05e426f43ff899e183471743f389921424b2796a884df133ca6e402d8996097cb768d39052a00b4113826f231a594a188c311038207147de86fb204d0c4686d8fd903ae1bec81e42f59b5617e46e1424187e63702116c0a50e7a1e540bf835d045a0ffa0fdd0d1162d020e2138b1b161610e404182410ef21bdc4d685fb157207ec58682f50842309457086550839090648787e327622c32041cb1901062c745868b0b0d961c74120926108424ec42fa8655120a2c3c44896dd08e6157422e85b506222c4a22ec4f30a9110e658e8083a7ae2c540418b0b084e2c3421c8b710cb61d6c37b86cb2f8e5d7c46f8b51119a22d42ae8ed28873020c6128b1888431b2c3b793b0810713cc21380830bce182c2104333b1a2469a041c4271636020c58586f70d960ccc58693b1120a224445b89830e3e11cc32a8b1906521e8c27f9872866713cc8fb4241884e2c6a041cb0d1616109c3ad808309ae1bdc365973f163630949bc8905112222dc4c184f90e3e1c8c239809f0caa0ccc5898b1525ea5ed4c1b843924a21574bd886b30482283431a8ffd2b7110e626184a88107198c3ac84d70106159c5a2442788722c2c213877116265eec5864427884e2c6221cc4f30e3a15242f081eb96163b9c58e85f50bf62c3c55c81eb0aba2752213c76b084e1efc21c85e1162110e6279871d0c021522213c427244a178438e8b0b084e13cc3b587c3163a11742a680fd0c1e000c21c445d89a24d3c21cc5f5161d109e375871d2a164dfc868800488430ca403941fb83f64a0a20ed4f1162910262b2802e880f1c543c143fd8c1601ca1f7c347055213721f6c3470552116c26e83b9311d0f7ea3d95e500e50f2e0c980f0878b030c58543ad8e6625da1d5c2a308360d7c43241f183e24d145db426384c661021c7d15105120bda1c6c0a50fd10dde0b5935e86b703cc3ee43598d761ad407986d2851f05bc147406d824201b21aad7732c8e0d362b294ae83071ba4413888a802b00540c140f9802a03e21a5c0150c61007e00a801e864b005419242b7802a0ada12dc01504b5))) (q (ReplayFast.packedGroup 6 0x1b749c287b301322562055c7b301564ebca77808b014a1efc36e9385059a0262057c0a50f7e1b7458b40aba75e53bc045895881334524186408f86ae0c32045d43503de32da044c57f239212d48e84045887e0112043c0db0e161b4a040c56308e101fe1308db080f30a347ee4077885e056a029c053079501c63e481f080cb1d8c03c40638f56023a02fc0070601016e30383fc809305cc1d1404783d20a62022cf2b0011010605286f1064d00fea839258806f0e7c1e74017802e5d14b394017a246005c7ed40338a4e0c841ac8520802f005c90980ef02e2079c10a4017a4263f6c80b81a1002e00cc1bc8399073e3d1487e817101de04d45449265042a180493d8210806705c4077864a805b000c3cf400d81de078c74f400b80ee3bda004c00b001201248a24009801600b482c80e5230e03847ff80df006e00248788017216a0104c2491b31f02182c16f8e3f001a1ed418d402d805a59cc28691b2805b00dc00490f1002e42d40aa8fff008200b40d981df2236463c019402d88ba0862005c02d20b2016c3008037236200248788017216a040c0aa800b007e46b402098490c0601c48a291b3102a206440e80fd001a0d1440588af1eda0c6c7ff80650b5e0de423b83d7000e48dc8ce403f805a416401b91b1001243c400b90b5096e1fd2005c02d20b200dc8d8800921e2005c85a8517007e01148d685833092002a022c517005a416402d8601006e46c400490f1002e42d408184c30082612403891b310322014b3f83a51ffd00fe016805b006e46c400b90b5001243c42d085a500be61247b6402d80b6180401b91b100fe00b425984b701120972016c07f006e46c402d80f32366180c8a28009008218048788017216a055401a8045005a61942648507299e018c12e968d08c61f8428b8ea5235900b601b91b100b601fc9ae80f32366180c8a28009008218048788017216a040c0aa8035008a020428b85250a4e46b42ca803f0932124c4e2863b08c646a4264850700c6052c245802d0fc21b6c88d8813008e01c201fc037001201048d890f1002e42d40818155006a01144428883111a202c453881d024a049c2d78071007e46741eb87e08103005c85a800921e219aca5e911b231e07347b6407f806e46c402d80f30c064514004804121e2005c85a810302aa00d402281b300e2205440c880b00ca4b6c03191a930ca54c4271812480c713240314065806e46c400490f1002e42d408181550b4a017c092406384e601940bb804e80b700dc004804100b600dc8d8800921e2005c85a810302aa017c031808104e6021c2d695d51152202c0938379007e40940bb875c807f06cc03f803e810f018c02d805f006e46c400490f1002e42d408191b3010e26641fe8bc2810f00240d9807f007e409203fc00900fe43c2040c06300b6017c01b91b1001243c400b90b50206055401a80450fe25af43f08bc3102646cc038807300ff61240e681d901de446c79a91a480c7016c02f800921e2005c85a8103006a46743138037236200248788017216a055403298650b5a42ec453405f806e46c400490f1002e42d4081815500be12ec25f80fb235246d405e831f233a04ec40d881510ce202c03187b51e3616a41ee4063aca6401428381f680b700dc031805b001216545874063806e005c02d806323665ba4c324063801243c400b929b2169016e01b8009008100de0638036807f005c37d8258806f00dc7889144806f133c01f805b0092446c00490f1036a46cc1d28fff010e00dc2bc922b06ae01fc05584f30bce1364894405ba236005c85a80810c59011e0d9800921e219ac4d58527064207648d2403fadea00fc2bc800921e2005c85a810302aa011c09c88131052451402d8cc71ffd016eb7d91b2808f451400481c121e100fe00b803f2dea02f201fc3ff23665bec7ff800921e2451402381c1235a5ba48d496fb1ffe451407384cf002e42d400490f104de0d5ca8791c70f0a467402d91b5130a4864a3784eb0a4600141bc87b505a600fc45d405ba33a005c85a800921e2011425e82870395011e8a2800921e2070400b90b5020616140579658802f115400b4037836a0262019c0871041005e8a280170c02180c8d884cf0f6d005e0f78325001201048d890f1228a07040ab8bab007616548d996e9235212ec09e4009802e00240318033006e5d2c192803a806f005c05e8033002e0c940318b10806705bc004971300c600dc01985bd1b3900ce02d80630066002400b914501160f0c3cc80670f2e0f948bc91b501be03b4916804704f646b485a84b9006a0442045c78500b6018c01980370012005c8a2919d2432461c07180a50eda48b46ce90b5011604a4b1387b5020a42a4763911a81c705bc12640638012005c0319144806f002400b9145006e018e30191b3236205bc1374037801200dc8d8816f00c602a626785c280c700dc06391b080b7002400b9145036606ecb23911a8067002400b80330422591a01bc0170b320c9400b914502ca166400480f70416256401b98652366016c8d684b70afa16c445388830926118ca67405ba78248248f694c72b7a539201bd4352459002600b9145020200dc8d88603001246b42c6805b00c6082cc32922d1b7e042c05283950f3d018e00b9145006e46c430181011b39016e00b9145006e46c4301810100b6) (q (ReplayFast.packedGroup 6 0x1574a5786dd0e161d8c4df8baf174e036405d8bb3169e2eb43b887c681b31cdc12d80f8808b006c022860124721522022cab90f662e345db8141008a1b8c3b88965157247c44a584eb175e1ccc06c8b7b0fae1c6441340d98efe330c1d88b9c808b2e9c090801b17462eb423d80d92181006e08f8bab008a2edc00d85e33132046a00dc045023e2eac4b2811f17562ed45d3801b157204442ae91f1129605fc5d7852d176238cc45889071766209439b8141171a017c075812100060cf40d54111825601160918bb509ca006c02291ef0aba1cdc55c87d5171a10a42028008808b047c5d5801b008a04445d24123823e006c0228ba517562bdc0884045880e4b545d88457008903265d8804586a6032200dc01b0246006c5d88ba702562bdc5da8bb7173a2ae44858b7b0eca1ecc022412b823e2eac5d480638bd62eda00dc11f1756006c5db8063023717ac5d440638f66447c0318bb48037047c5d3801b02362ed43648b9d09ca47bc0bf833f0256085c1168b8c82570a841518b770ea62dea08dcba7023e2bdc00dc01b17522eac27285e30bd2222c2ea8ba502361c540c1401b97562ea42cd8153176a1d84719890311362a7c08e801b12f22ae410c843d235e3e04185401b976a38cc2f48ba50e2a23f42a78b9d067e5c6c00d411f826604ac5db8135174a2ed49eb8baf26fe1f54c518b7b25aa110c5ce8bb10d92047c19494352e0e2e3208fcbb517660cfc08f4135825648e45db4133825662445db412bae5e2ea42958380824f049c5d24129800603c2093d2d5176e447c5d185ef175604962f08031157104462f48ba880af2edc02b85eb1755015e5d9859d0aae2edc5da8781024a17d45d2852b17464de443b890512061954467889b114a22d408889cf2ae61e345d88473050e0dec5d7871100ae016c90240578e9218dc02b93970c9e123cadc858706f23ce2092cbb30b3a2eb43678d49056a2e8c80a853f176104462ab856d2ae611cc7bd80a502222e32033c0670f4504460908ab8821717849d74109a9160f32081c1db03b240b207fc3a700920cd207dc007234d03c63a8838681d3075c82d40c997ee001203bc2ad2e5a0ab402485cd2e6a078410c80f51e8657ac20583cf11e6089427380f1268d01260748049055a463411b85c1037a064403b80c92ee616d42f340c981d2170403b8d9f055a4634c5380fb15722fec12b80c881f703a42e081bd00ee367cb34866e80ef0bbcac48ffd046e0ab48c6804901d206f40c8921d0b8217543a480fb01e2157419180770b7e08f4075819d16522fea075cab900be0022074c04901fe1e8c1779589055a03a407e822901d6103a074c0ff00921e8c0249723055a629c8c6958905de08a420783c101d2183c2a4812b060903a6156918d046e03a207fc0492e460ab4c53918d046e3ff456c958905de0a542688693020604242a49545094e03fa084cffd055a4634c538049064a040e26896ef063e016c8b485d481d301cc2f3404980920bbcac480e902060ee4916819a82070bbc7fe979b047e1cdc078d21d01e2173cb9f40e980920ab4c538ad92b120bbc15e89b307720c1c347827704ea001400491a32032433c08180e90352057ca6d83da820700241c190ce82032d845b28dd681ff179c1824049855a562417782290826103c02480fd1e690126ac482ad05de08a420784130782012496491f90cde15c455c40fb846206f40c8921d0b82179cb9f85d5005e1d2411f810f01f608647ee40fb8aba03ec59e8b51169221a46bc40fb8b822ae42f68b108087174402140f7878e3f6a076c6e105ed03ae79a841280cf151c2a2806681c7151429f8a2705a216fc3d1403d807a0a4c9a5967d01fe15140b4871b06120b4c74440e1804600a424840df88ae0262065c2cf086d018e3d5843b00c60022063c373001102ee26c8003265a1dac36e852d0e16611427591f109d21b0c4298733056e10da03fc031223e35da018c07f0dd61f1401882db09e61d0c2a186b904a900c603f86eb0f7e4ebc3e2843300b2001c06397a9067602ec3a5874931fe613c10c800b2efa5e7c0ce8a5f26ea588c2ea859120621ae425497170c9a00c2063d213017713cc02c95e52a3604cc0988075147d02be186895880ff13cc02c807f03fa02bc03f81fd309e01fc0fe8fdb00b2546a057d60f0aaa3f8a055d2331b39029e07e924080ff457403f8059000e029c27993af2efa1234055408ba526175203fc4f30632457202cc0af00fe180405287bf0d666254218938531d2494402c808b1af2361c2fc8ba2815730d49c78c2e81176254218807f0c0202bc05287bf0d66494402c9385275e5cfc24598e90dba53bc04580ab1b5237346ef8db7318a309a055c0ab271e2eb42fc8dac8157366c2fc8ba6811702ac04540afa70a2c240579895014a07aca7787bf0dba026421893af16262c340638b1d01962c6405d808a81971bd4c3b978d0886032c1f540c7a9de02943df86dd26fe0262055c46106ce0f94655943503de4e9c08a8bbf29421a4a03fc0ab014a1efc35780bb0fa201fa05dc367014a1efc36e938529de62549d783e5195650d40f7802d177e35ac64e824f22aa009401483cf017625447ad984f01330d4c0fd800480ff02ac05287bf0dba53bc03f845b013101fe1a98159000a163c2f587b300fd026610c80a50f7e) (ReplayFast.packedGroup 6 0x4d62f08b1d0062447c6c340ed821604dc88f82810bc24b4c02c8417086e246c7088007071604d437580ed02fe2cac5b1835f25a22cec21386d10c26135435c8b6f0a8e1f7c1f68ae10e0a285a09bc281026e178402c4137800e042c88f85e125a62bc457f8b09082e246c21b8e1106be2c4c3a487b902fe184c36892050baa2c2c21384d50d721c0458b95f10a8e0a8c3ef83ed15c104d60038afe821305ac084411982321e52014c019109e1752011c02900461ccc02841198ea20dc408c81b0826707640e390e4825701641a84127a8760e2a092c3691089048e36b8742823f51ec1ef95e50c1d046e9c68149028604b2083c5d10d8503ce3108f0a80cb1c44275884d321e0194251826481db1d249ba40eb81fa215c275931281cf1ecc1ab40e3abca035a037c84d00de0142066c4f1005d03160c080c4816b029432e40878b8202d41b48057010e47e4066896d17f60f04ba589b2819b03cc9d483590825021e07e924104e226ca026d35d01e61d9c0434045809a0112064c369131e104a063c07324a102d605283b081472fec02b409f82ea0c12027c3e107c6013a038c5eb161d018e1a7843d0011017e21d80c680770df401d40578026015c00d8ba92472018a00dc0570026180400d80453105015e01e92d512ca004a01ec013008a2ed400d8ba3174e2ec47198905112200f42cd8ba900be015c5d698eb12962e9202bc05f00ae00f42cc876d0af5017e02b8ba7007a16640228bb5176238cc48288b700362e8c5d78bbd0caa0a9485c403d808a004c300801b00be2edc4b285eb0079017e5d38045176a004c5d88e33003618045d189051122015c02f8071174a065cc7585e908e62eb45d483a10aba1accbc04071974e01145da8bb100362e8c02f92f500e22eb4451894b175101c638780570eda19d4bc183bf0169017e02b8ba7008a2ed40098bb11c66241445b88910c02006c5d186d5175e2ef43798655217262ec02f8ba50e2a0bfc7d3937f17ed017e00d8ba3174e01145da8e33120a22dc5d786f331762ef485c86551122015c36a87a5032e135c90f97d108e60afc7d38b7680af004c5d38045176a006c5d18bb3280e240c45a805700be2ec420c89e280bf006c5d18013008a2ed45d99407120a22445d386d500e22e9490f89070fce1804276860501ce027c23d8bad08ea11cc48188b510b2226c3b0894d12921b6c05192e10f1a24fc32a82871ef618d496e80a50462017c0d1836d1719028e02b80450026006c5d18ba700e22e945d985e917521f54221855d013e11ec5d6877b175e19cca7882cf0ba62382038d23900af006c0098045176a18045d38761176e015c2f78070813f006c5d18013008a2ed45d994071206226c3008ba70ec2065c1fa8071974a00f6c418ba88027006c5d18045176a1b545d387610f4a004c5d6861308f600f45d9877717e62ec406486550cb22ebc38380a3176e015c3bc937910d22ea448288fd0462511424f889123d619345d292f909ae1c043ca88d309f64a0c14e89eb013e2ddc1f780ed00e2203c1a440c9808a2ed40098bad174e006c4b98ba2807b2eac01e80c90a6a2e92064cbab007a03045d480a30bea2eda051d2d5007b006c5d18ba700262eb40228bb5176200f49308ba4807b00f45bd8bb10df2006c5d18ba700262eb423d8045176a1d844a6894924722edc9d8897310d2241448188fd0caa199433390b9112222dc44d91eb288a0d945d485570f02228c2ba89a7250a167c111810706fe111c3f9403d80362e8c5d38013175a11ec0228bb50ec200f45d284d70146120c5bb8ab90cf22a8a051c01b17462e9c0098bad008a2ed49308bb0807b2eac0098535175a01145da801b17462e9c5d889730caa53c485c4013975601145da80a3014a03345ce80c901d600f45d880e3174a48e42758bb70ebe1bd45bb8013088604463d9836707ca0c8c1e640e3819200f45d88045176a006c5d18ba701c6249432a842081c7006c5d184d7173a01145da86d5174e1d843d28b770542277c48297d12da22eba01ec70d0a6a00f4071967c81d72eac05180c9022203ac0e780c10a6a0772088c01b0a7503ae5d88b7b019a2e745d38045176a1d8400d8ba316ee25e44ef890510865ecc55c40c9974e01145da876100361ecc5d4805726fe4b5429d80c8819b028c0528ba7008a2ed43b0801b1746188c55c8b7708562a8c4828843019a2dec14f97b317621b6c27b40cd814a0442051cbab01461db406680eb022300641ce40eb808a02b421d8008819b2ae45bd876d01d62edc5c68ba7008a2ed43b0801b17461a6c090805f120a240c47e8843113621648f5854f135e2e741d88ba90f0215d4239934b17620334bd9844316ee0ab413385410359028e5d580eb176e2e345d38045176a1d8400d8ba31766015c3bc9379120a240c47e8907116a47ac41283d902222dec3818339088601c40fc819102fe04c455c812100be06bc0d580a3041a20a442a85ff0a2e4e6402d901d1e020c0c4ce411180362e9c0228bb517461d849bc8905116e2ecc36a8ab900be002421d8441109e14f419886e70fae2ec45d78243174903ae00d8045176a2e8c9eb8baf0fa21c245d88c2517661db419482a50f3e0ae412b8ab901b305dc07d4045808a2eac00d8125174501160228ba90bd62edc2f488b8808b011400d8ba3024e)))) (q (q (ReplayFast.packedGroup 6 0x14843858c170fd20112015c0bf296600ac23081f1004900ae275806e804702cc018801f0f761ef401085e30b9e008c00780470ec6010c0158208808f00c43859128804702cc0188021043248e42f18047182e008c38887190c2a149c35680a2809f50ac23040478e16008e059801f0f7613ac01087bd0046010a00fc0b30bc6011c00f951b29ae029401887c10dba305a00fc1bd009e00c405980471e8a008410c92390bc60d340968173025e007c0df8056803f00c423083cf182e0c74134801e809f011c1a68130808f01c4027804700620084032c2190179013e0188021043202f4018895900422ae408580710f662bc2023d38d15e101060cf8b1c804b46f4301914c8043008403880b30716178c27580310f660b3c2b28563008e0094020804f286a003c894404f87ca0d9c052943302360bb423c83cf0dc62d9c4ee404180621b7438582eb06961b0c6559435044e00de0f78c9c804b02cc038838b00420b3c2e7856307ca178c27586eb086a511c067811b0082099405883f88043025403880b3071648e42f18031004a00dc21a80210f663e0460b81fd00620d5c4ac83910a5e081424b81a329ae4322010c0b3006e1ef4038838b09d6019404a807101660e2c01b8435004213ac3de870b0d8614e401281fd0062256491c87b30a66013c03e85cf040a013c01887b306ae0d9c21a895901e603b47a28fe1079d01f63d994af1d9e0c5c0c6822b00fa125201bc085012a00940fe80b300622564038838b0bc650ecb8a80370012069c1c84085816600c4038838b014a178ca1d87c10dba021404c4065849201945428563059d025603884510715021606992e9216500960128071071648e43d98031040a2562012c0b30062178c01282cd006202ec059895900e20e2c2f1803722b63e047ef87b3030d00de018807101ce0e2a012c0b301761c2c27585390dba1b0c01280370b9e01c4167838a80fb3d14a6b960307a201f40f684ad2dfd00de018895900e20e2c27591ef295e0cbc09783570aca2a1404a8991057602141b0822b01e63d1401b4095812a1a7c26188fa804b13ac36e870b0d8602ec059853900e20e2c2f18031129601941ab8e13018a04bc9f680d7004a02540768a5d2a5a541c80d40ed80620d5c4ac81f31e8a03ca06bce130062256415d80850456194c079820324e5031617e80b2817701c409340b3a47202cc0388059071502ce90380310157037c02b4085806254b4a83849480e3021403880d7006236fc6ef8101163101c606b8379006201c4003805701561b8c91893af082e02ec0628dc31a4a61e43d3835f030211241fd886d10b226241ea8a03034a36ec0598daa818b02ac1bc9231017610dc20b86e300e2001c02b80d703fe03b46988da9018a07c4154874712c903b61bc80ed00e104061bc80ed800e028205dc07106f2001c06b803100ae1dac1d880de815701c43b580d70156136420b80bb28aa03b46e68c3f26ee08d46c387e51b5103b61bc8071000e015c2f980311b3a00c46dc80bb28aa30cc038876b24664ddc6bd40bb815600c41bc8071000e015c06b80ed1b8617ec2fc8d8d017636aa076c0d706f201c400380ab09b210dc20b805701da17cc69840ed86f2001c02b81ff01ae03b406280570be636a2076c44302fa07c2055c03100e21dac076916f26d604046dc8c33015635ea080c0ed22de00c41bc8071000e08643b5810f020204846178425001104061bc800700ae07fc84b40ed86f2035c03880ed0ed600b40018031000e015c08085f30bf6363424d958e82031dac0168003000e00c46e1958f09362592076c03106f201c4003805701ae037e17a85ed0be636da038c03101ae489401880d7163a2c441bc8071161a1dac9bb8b0912961e5405d8b15162e037c58986e3246204a40d240df8cae491c460819881af0214018837901ae037c58c8d2d000e015c0c08dbf03fe106c1af86170756578464984432595035e06b80dfa472566401892d50a91035e06b808506f2001c22c8b190fa6515406f408586f203b4003803116220de40768085000e5c9c08092d5000e2c5c57b813882035c9c76c8b0a810b02141bc80ed000e2c7408c8af7161215749378b0d0bde2c2c8f8894b0942063458a8209169e040208cc08506f203b40038b1d01da0de40038070810b0de40768007010903de08c977281db1e1406bc03112b2035c07b80ed0be248e4585410b8bda2c3a080c771162503de55c80ed80ae03b4c5180d681db17c40ff80d70faa48e42218d891a3e106c06240d7814203b472080a1163a03b4050803104320de46d480d72e4103b65db80a18be6015a042c031162101fe04283c121ed00c6c4880ed026a01fc2f081373182447c0188e110bc2151cb9f860d2482094cc6098870e9641b402c83af079900c6b8a8059006203dc58440318dba0164018915d157210dc0269069036e070c1d791be80ff04d4076911f026e178402c807f0142047c2f0984f2c1e3842050d11f0bc22ae458b8139240e028203fce11026e042c88f85e12efa0164af2848d00fe2c343068ab900165df4bb8810b02561a64226809929e20402095c0590ed663fc8b2812b0d5e0ebc09d953524fe2b840fd844b231104ee0bb879e80ff016403f80fb02f261ca09cc083161104de2f0911f0dd61efc3a4920500ae176401885fb1ae9) (q (ReplayFast.packedGroup 6 0x1b40cc8eb108e605ec5c341218ec21b242f9855d23e2252c39b8ae102fe32ec63593e9256a10a40908772826f5cbc6414115ae5e2df2078c0f101ff628c64b40f180ae17e464440b986de02e2076c60d01fd01ae217806a8053035401440e38b9e014206dc34304c5020602d80f080e3016c076403d89de0202011c1b3048d004e6d1801300460df458b40239b62036c0714013807a111469581151b6201c400986010be617c46ed8d93240e47c4acb817f0886234461c8b1700b226a414e8022822b17b400940db8bd6004e09b8ddb002617e406d8db082230d9c052811119560b3c1f2943508c204541e7856509a607bca5082c3220a1a4a06dc137002636f403880db16de1eccb978d1919fa386434d88fd120e153c41280710852249c20140db802636f403887b3162e339c2ae84290242050402180db0276100a06dd72f0366095c03080db24be4d743a181c51f3d04ee6eb877900e21d84224856906be0b0457d4137962e4dfc64898a31a560a8c3ea8443002626a4038410d836601fc9cc8bfb078244ec0e2905681c7545c6ed4013962e004c0948dbc81b7424ca8d922d002d03660d980e2818f036c2f240618b6a031a02ec5b501b20c92012c05d03661bec02c84f30aca043c03081bf2e965dcc393841f03a6071c83980250be217b428388ef220e079431240258e920092030c1b3002a0162012c32312b100562858024801f1bec20b800f1dde0182007c1371dde105c37d8093021a59a40ca80730ba2173c86b878f01e20acc2388015081e3d1c043800e826f3bbc20b86fb085904d67a380488267180c8ee401f803e22fa097c295045d04b65ed8e550bf63872084c059240d036606c810901f503a607490f2825704cc14b41298c02001c3d982108193028c39b804480d70ab416780c9047e01aa060c0c1161d02a605481f908a6037a093c5f31621030657f80c1024e2b841b18b1d0f02025c2f585f516222c2c5868e23121e1f8c9d8852b1611049e0608b1d024e17ac588412781822c743c0809715fe04a458b86c9024e1c642758b0d0aae00c43778ec516122c4c30988a312e630542cc865515e253c4c068738825314d4093c18b0183545c55c92390bee2c2a02fc03101822bfc02f802d814a00dca1a836707ca00b417640c18a6a2c2c0608b0f25aa17d458e411f8ae243da08cc7fd0a8a12ba07ac11927321052072c04501960022056c70d0e820aa41a384ef09e24d74195826901f101a60568069001100d616293e4804f484c7f180f5016e009cb3980550c5a51d417482bd05c6001489190cd20d245b401a80e504fa04ac093811f23b605848bf87ed30e620d4245861f0475047e7f18179242603d4094811f043d049e2598485239a12ec0934129a4263f8c07a80b7004e18b4a3a82e905c60014b399123219a41a48b680e504fa04a48ed812b025a12cc25d8485239904b686691db2ce601548bf83f330e504ae1bc838501b24682094c3ff1fc5047e2bc811f1fc603d405b80270c5a51d417482e3000a59cc02a8601316e0e5c8e690cd20d245b4072827d0252476cc3984bb1c1d04a63068fe2824f10748ed411f960a07bc307411b8392015a08cc2b327cd00860108b1081ff1e7c18f879a81f3102407c400f801e03fa02fc00f00bd043e007920c8217003c1204101801e14f2056c00f01590246007809081e7003c13540f1801e121a076c00f1ff1035e00798bc81a7003c1b540cd801e175a065c00f074d031600785c6817f003c75540bb801e434a05cc00f082102ce0078a0c80bb003c02e40b1801e23a2054c00f2725028e007843c813f003c64a4099801e2d4204bc00f163502560078d96810b003c6da407d801e3782038c00f1bb101be007877680d3003c21d4063a1020eb47ee4059801e179a010c1b30041011e1e0974b217d00de1f28037047e016485f842f00d20b3c023806f25aa018a037c0a521365542031c46100c61d02023c03700d20d9c0a1891708b6117c0234069815250d2031c46f0aca033202cc03707520baa027c171013d00de01b9434808f0d9c1f283cf0d021b840528245008e0a244a28707138e1e8402790bf09b60b642308f110c5e1f64361809700d207ca027c4c52a99011e1b897e6808b003c2204017802e25f2021c0fb0b6e223a01dcb1f01062cd2019c08d080a0122018c00f00c500ae0078d23084636d2012c03303a9008e38a80b8801f00c4007802300762c42007c02500e2003c5788b0b0f663b62012c0252a2e008a012c00f0046001c3d983368047003c0118965004600c402b800f29fa370a011d2d50062003c2a485e300b200c4acc895900ae01c400785f119b900862f88b2e803f231c42f4011843225b2007c4eb00e202cc00f87bd0086003c21887d70866214c3858353318e0012007c4eb016648e4010801f0086173c007802303e250ac065400f816600c400f800f0042010c2e787bb0bc60b3c3e38437002244a2011c4eb016648e4010801f0f76008c02185cf005600c410c85e300e20094022879501e200b2022c031175608640228323062101160188b111756011442485f91a1901160188d03086a3152021c0b3003e008c01091f10f760c8c018821921ee008402b402b859e0e740278436804700c4059802323e20d5c4ac801f0f761ef401082192472178c275802b0d86) (ReplayFast.packedGroup 6 0x45a441e90af129623e4388906d006a057a023c0a501d900d61e781b900f5009e1548713316a5cc410d94f1093a036cbc4806c804b158c07c401f803e01a200ec1650271004600e977d0016297c008805b003a046c0779142804302e4034401f801a039200ec01100ae016c873401180ae02a400e80110bba15942ae815102da3d1410c8751065e01a406090bf20f6009405180d3018a0b6404e802e803b086487b80568023086400840158f6601a2008c05721ee00547a284e5003a01a43d981510182567c03a84e70021007627884eb09ca516c06e821900ae01640db4015822e0332008c05911c50036006844f002a2b84008893500ae0f141b782ad003a104c00a803515e20084008800d089e24d402b83f1004e083c00f8f510782031a00fc36f055a104c07883f1009a007c81b402795e25e7c774903704e2007e15e95bb203e413c08282e905ba3e844b180051ec21fdc0c2401d801a113c00a8ae1006a2bc4008893500ae10147ce801d2f3e63dc0048b0b0186407c1c19056803b00d4a8d800d0022113c7ce8405002a2b8401a8af1126a015c086800907060f1480f401586de00d4156801f0826064400a8047002a0dbc156801f08260644963801d0042177c039962d0cde050c05b401586de0ab400f8413258e003422789350022007401080f13146015c01a979f0016058c07d816b002a177c083969101fe0e3c28f813e802b00d400e800d0042027c00a401f806a24d4006844f00220074059801f2b56016c00a401f80ae083c02d8fe2803b0044006844f314624d402b80350432007400f80088043628c49a8057006a009c010804900ab002400ec01d0be603ca024c027006a008449a82190022003422798a300ae007e059820f1fc6043c00f4021804e628c00889350042015a023c13106e9009e02d8011126a015c01a80472b5603640138138808f5cfc008800d089e24d402b84051f3a0644029804700920c9407b8bfa8093057403b40478e924d1c5e8806e80230044275804700b64942023c2ad02aa0044006844f126a00d400d815d00ee02cc011c05b2fb5006e02b832506aa008a00ac0fb02e201d401394cb080a07da008c935001a113c275821900ae047c00897db015e1752008c05912b2003449a80570432113c08f83c9078200d49168011057a13cc39d80150a0e1434291805506ae198400d823301120fdc1c8807f222609e481c4011a3e224d410c800d00ae00d4156801117f648b400d855d024500760858b1080370034c5189350432015c202866f024e2c72008c4050df604d2006c93506de0ab420a800d05f6006c86b80108037007400d804180b6481a00ec041003a0dbc1568415126a011cb2380910c1d011e02089350256015a020c01d06de24d401a979f01f605ac1e6401b806a24d4c51801d001a015c00d813e8023004402b401b80ae0dbc17d80f512da5e7c07d8147079900360238041001a0ab449a801b02a9011e49a8057008200342fd8c84801b0ab49008417314624d401a800d008e19041988057020200643c88e2d120a240c46788b5009217ec09f8ed31b2101262fd8d94808f00d40068641126a0cc41569201082e040442787910ebe241445b87390d8900360238719126a0cc4156920100ae012442787470ebe0b9443180bf00c247040e381d922be003487f4049855a0552023c93500ae17ec04a4041b146325cc51807d3146377c01a82ad126a628c3209201082e040436487af0662375448288cf0de6196c206837b076236da00ec2ad2402105c1b78415314624d402b80350326011c0208ae10662040400c8b1d0bf217ec2f98b11268e00ec0648db3013200745a5404185f6010406e8155163a025c1658b18808f628c49a805712da5df40058219008e0104570860b0051011e4b6905d03ae297c87a4035885e00ce0198035008e3cbcbb781711365011e2178077006700cc21782ad2f36496c7a385c500ae2fec1e08f45136500ce156842f24b65e6c019804923f21714035961700ae011c5fd40239f6a008a081c61d0181021604285eb00f9021e202808681d3040c07440638e92173c03140af82261d242e780f7015d048e09196fb31cd05960b580fa82c705e407d402580ae1bec01288e282c31ecc060415fa1ae14a2064d1f90aba13ac1d880c90ebe01ba088c71d066500b638e8110802700b400940ad815a004a08cc1190025017e02f8012806f00dc009403b8e3a00ea0aec71d2f2503ae075801280cf019c009404d809a004a080c1010025056638e815882b7629c00941578e3a494a0aac8310025053e1788012829756a400941438a8e004a0a0d839002504f666480128277271c00941378a5a004a090c7450025045696a801282131c6c00940ff8e0e004a078c6e10025027e29f801280db1c7434c40618e3a1a3a021c5350025006e07880ff013e010c3ab86f50aba2b849f48905120623f448388cf116a47ac4128ed3135a110c0fc817f00361ecc2ae85fb038e01849e98c69129631b2030ccaf137e3292021c061170217cc2fd80431b39018603684f300c204245bf4061803617ec021cae1190a13ac64987b30aba010c030406d80da2dfc08a85fb2e5e3262036c6c90dea04dc0908b8b16fa2eac2ae91f11296552c39b8ae102fe2e244828903120e2de445b889b104a3bfc21481ab0c06))) (q (ReplayFast.packedGroup 5 0x2564000830d0f6601642868504800300047db4023b0e20312009c013000e007c06a80a30046079c0f08a5d18a20d9c07e8f7f1e22541c0699435076a031416e82d90496009c07f814b024203aa013c69502825b040284023896203f401f401381aa007c00380a30026007c051800712b2008c1d481ef061a02043d9805900e2139409b8027055e0aac16a813d04ca038c01e8ecf18b1009e078810905e5008e00380e7003e256418680a3000e009c83d82452fa6008c1864027800e0f8c1f08023829e016200fc005000e0d9c00f83b3031202f200fc01f0c0208440f780e12a5a0c9200fc007003e17044ac800906fa545c05885eb00550086003801f83de50d200ec1e11539006e0628f0a80330b3c010401580aa002e0028b11002a17ac587855d00160b3c00f400b800a2c4400a800b0032017a00ac00b022a2c72005c00500162c3c58885eb00160304c518b1c8017025c0058b1d002a00145888019945a0282005c6c926fe628c3ea97b115c201a457f8443009605fc151835d08024bbc484954b1619001602d80050092497c0234005ae7e001408a80230036015c008800b2efa19acb9480fd0c1a027c3a18a5f248262dca5184a90032019c09d8039023203a451385d514361b04059815b01962b9409640198022015c08a8019003a01a423090bf015a028a00ec00d010e0392002c029003a00d40028069005a00c200ec03500d202940148005003a054c013879e806b00a400e801b00ae628c09f4029803a006c081861d3146607c041803b1af217d45954019813641740eb90f4800b0074011801b008e0044836800500160064013c0a700450066034836700220cec1538212800b008c00e80470022006c33598a3004e4d1c2ef8019002241b402b800501d1009e00e80470046006c088401d80461ecc00f87b32e5e006c00e980e8047008c1c480530047011c011801b10ba0042011c023004e015a011c023009207ca013cbfb0047011c00896470649006e91c80270082013401a80430036008c002c15d000a015c230800d02b217e41304023806a009c02680410036008c83684eb00b614dc920808a804f01042988719009a00d4021802300b65cfc90280290aca01a497981950592009c01840538f66007a026c023009304a40c7816100d1011e09480d5018100d601a804704ae5f6a023c0470092016c068920507ce144a023c0490b7a16fc026806900b6011cb9f8052809b0124b34804900b603449028751177d012601a8324808f14dc14d8871025d00d601a804700d100d601a818f004500d601a85b507fd00d6021801100165df401a83e9234d00d61b784eb0f46) (q (ReplayFast.packedGroup 4 0x47a280050432015c004800f17f5000e002800700060004006801500ad001e16780030066000410c800d000e000c03187b30b9e013ca6b400d8002001c00180572e4601a4bd4833b059e03e42e780050126086417c8f4500c5001e000801080070014001800d000208640088069014a015c39982cf25e602bc5fd40038002000c002800731460004055400780d250d401b81450059000e00087b300d2000c008840500b9000e3d9806900020864001805700261014227800723e2083c0388f0a802701a42ae80190326000410c805712da1e3cac740078aba000410c806900ae10142ed84f109de005c2218069245a05341e48079005e0ba41174001800a03540008007014a1bc400380010026007c051836700460624069801d18a2033c0ab4001800e1ecc00d89590002545c01080251fc60cdc28680d6804b001c00f80a300362564010800106ce0314013973d014a0234012802902921f3c2b1802e804b02340528025077500a6003836707a5009e1b380a5077e0f0c0fa878b011d0086000800706ce02940108f0a8037000400f800706ce02941f280c5003600863c5984e8003001c01080b5004205fc08e80132a2e007c0518417000e2564000830d01021ecc9fc80851046241c41281ab05fa018439c81328043007c00380130042) (ReplayFast.packedGroup 1 0x2c0018007000200140324003800200140018057008a028cc5187b301bd001e0018007008a0e7c051800107520494002821900ae004405d812a800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38745 : (runProg 6 (evenMask 217) (s38745,get4 s38745 0) p38745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h91 h96 h104 h106 h109 h111 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s38745 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,Z6848,(R u1 Z4 1)⟩,⟨Z767,(R (R Z4452 u32 32) u96 96),Z767,Z767⟩,⟨Z1473,Z5048,Z1473,Z1473⟩,⟨Z2454,Z5678,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z174 68),Z3641,(R Z7064 u46 46),(R u68 Z174 68)⟩,⟨(R u4 Z986 4),Z4654,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1738,Z5233,Z1738,Z1738⟩,⟨Z2703,Z5803,Z2703,Z2703⟩⟩,⟨⟨Z387,Z3875,Z7295,Z387⟩,⟨Z1137,(R Z4815 u78 78),Z1137,Z1137⟩,⟨(R u104 Z1952 104),(R Z5381 u106 106),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u53 Z2820 53),(R Z6153 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z602,Z4154,(R (R Z7642 u64 64) u128 128),Z602⟩,⟨Z1299,(R Z4927 u106 106),Z1299,Z1299⟩,⟨(R u47 Z2196 47),(R (R Z5594 u32 32) u96 96),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3011 57),Z6622,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3445,Z6901,(R u65 Z27 65)⟩,⟨(R u1 Z814 1),Z4470,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1509,Z5087,Z1509,Z1509⟩,⟨Z2576,(R Z5716 u106 106),Z2576,Z2576⟩⟩,⟨⟨Z237,Z3715,(R (R Z7106 u64 64) u128 128),Z237⟩,⟨(R u53 Z1032 53),Z4706,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1802,Z5255,Z1802,Z1802⟩,⟨(R u53 Z2725 53),Z5848,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z459,(R Z3935 u106 106),(R (R Z7391 u64 64) u128 128),Z459⟩,⟨Z1169,(R Z4840 u78 78),Z1169,Z1169⟩,⟨(R u104 Z2007 104),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2881 u64 64),Z6254,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z660,(R (R Z4261 u32 32) u96 96),(R (R (R Z7729 u46 46) u64 64) u128 128),Z660⟩,⟨Z1327,Z4978,Z1327,Z1327⟩,⟨Z2247,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2247,Z2247⟩,⟨(R Z3102 u123 123),(R (R Z6730 u64 64) u128 128),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3527,(R Z6942 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z897,Z4530,Z897,Z897⟩,⟨(R (R Z1552 u78 78) u96 96),Z5129,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2635,Z5748,Z2635,Z2635⟩⟩,⟨⟨Z291,Z3776,(R (R Z7151 u64 64) u128 128),Z291⟩,⟨Z1081,(R Z4742 u78 78),Z1081,Z1081⟩,⟨(R u68 Z1848 68),Z5296,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z5954,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z523,Z4056,Z7448,Z523⟩,⟨(R Z1208 u32 32),(R (R Z4863 u78 78) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u104 Z2071 104),Z5533,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2927 57),Z6354,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u47 Z712 47),(R (R Z4370 u32 32) u96 96),(R (R Z7796 u64 64) u128 128),(R u47 Z712 47)⟩,⟨(R u91 Z1373 91),Z4998,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2289 u106 106),(R (R Z5636 u32 32) u96 96),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3206 u125 125) u128 128),Z6764,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3582,(R (R Z7015 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z947,(R Z4588 u106 106),Z947,Z947⟩,⟨(R Z1603 u96 96),Z5186,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2675,(R Z5775 u106 106),Z2675,Z2675⟩⟩,⟨⟨(R u4 Z335 4),Z3829,(R Z7198 u46 46),(R u4 Z335 4)⟩,⟨Z1115,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1115,Z1115⟩,⟨(R u117 Z1900 117),(R (R Z5343 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2783 117),Z6030,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4094,Z7501,(R u4 Z561 4)⟩,⟨(R u57 Z1253 57),(R Z4891 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),Z5568,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2952 57),Z6486,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z734,(R (R Z4428 u32 32) u96 96),Z734,Z734⟩,⟨(R u91 Z1422 91),(R Z5020 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u109 Z2377 109),(R (R Z5652 u32 32) u96 96),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3327,Z6795,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3412,Z6856,(R u1 Z14 1)⟩,⟨Z780,(R (R Z4456 u32 32) u96 96),Z780,Z780⟩,⟨Z1481,Z5052,Z1481,Z1481⟩,⟨Z2493,Z5690,Z2493,Z2493⟩⟩,⟨⟨(R u1 Z186 1),Z3647,Z7071,(R u1 Z186 1)⟩,⟨(R u68 Z999 68),Z4668,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1762 u106 106),(R (R Z5238 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2707,Z5810,Z2707,Z2707⟩⟩,⟨⟨(R u1 Z398 1),Z3879,Z7300,(R u1 Z398 1)⟩,⟨Z1155,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1155,Z1155⟩,⟨(R u104 Z1963 104),Z5399,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2834 117),Z6170,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4202 u32 32) u96 96),(R Z7656 u46 46),(R u109 Z638 109)⟩,⟨Z1310,Z4932,Z1310,Z1310⟩,⟨Z2219,(R (R (R Z5598 u32 32) u96 96) u106 106),Z2219,Z2219⟩,⟨(R Z3073 u64 64),(R (R Z6650 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,Z6910,(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z4492,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1519,Z5114,Z1519,Z1519⟩,⟨Z2600,Z5723,Z2600,Z2600⟩⟩,⟨⟨Z249,Z3726,Z7123,Z249⟩,⟨(R u117 Z1053 117),Z4718,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1813,Z5262,Z1813,Z1813⟩,⟨(R u53 Z2732 53),Z5853,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z466,(R Z3974 u78 78),(R (R Z7410 u64 64) u128 128),Z466⟩,⟨Z1177,(R Z4846 u78 78),Z1177,Z1177⟩,⟨(R Z2029 u111 111),(R (R Z5516 u32 32) u96 96),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u104 Z2895 104),Z6294,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z669,Z4270,(R (R Z7747 u64 64) u128 128),Z669⟩,⟨Z1331,(R (R Z4982 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2256,(R (R (R Z5616 u32 32) u96 96) u106 106),Z2256,Z2256⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6736,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3540,Z6949,(R u4 (R u1 Z92 1) 4)⟩,⟨Z905,Z4542,Z905,Z905⟩,⟨Z1569,Z5144,Z1569,Z1569⟩,⟨Z2649,(R Z5754 u106 106),Z2649,Z2649⟩⟩,⟨⟨Z304,Z3783,(R (R Z7166 u64 64) u128 128),Z304⟩,⟨Z1090,(R Z4747 u78 78),Z1090,Z1090⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5307,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2755 53),Z5970,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4069 u32 32) u96 96),(R Z7457 u46 46),(R u91 Z531 91)⟩,⟨Z1215,(R Z4870 u78 78),Z1215,Z1215⟩,⟨(R u104 Z2077 104),Z5540,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u121 Z2933 121),Z6382,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z716,Z4380,(R (R Z7811 u64 64) u128 128),Z716⟩,⟨(R u91 Z1384 91),(R Z5002 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2293,(R (R Z5640 u32 32) u96 96),Z2293,Z2293⟩,⟨Z3211,Z6772,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3589,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u91 Z954 91),Z4600,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1692 65),Z5197,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2680,(R Z5780 u106 106),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z346 4),Z3840,Z7228,(R u4 Z346 4)⟩,⟨Z1119,(R Z4778 u78 78),Z1119,Z1119⟩,⟨(R u117 Z1909 117),(R (R Z5349 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2787 117),Z6054,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4107,(R (R Z7538 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u121 Z1268 121),(R Z4897 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2140,Z5572,Z2140,Z2140⟩,⟨(R u57 Z2956 57),Z6494,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z742,(R (R Z4433 u32 32) u96 96),Z742,Z742⟩,⟨(R u91 Z1430 91),Z5025,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u47 Z2406 47),Z5659,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3341,Z6819,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,(R Z6874 u46 46),(R u1 Z18 1)⟩,⟨Z791,(R (R Z4460 u32 32) u96 96),Z791,Z791⟩,⟨(R Z1496 u125 125),Z5056,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2507,Z5699,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z208 65),Z3675,Z7077,(R u65 Z208 65)⟩,⟨(R u68 Z1008 68),Z4676,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1782,(R (R Z5243 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2714,Z5815,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z422 65),Z3883,(R (R Z7319 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1160,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1160,Z1160⟩,⟨Z1968,Z5404,Z1968,Z1968⟩,⟨(R u117 Z2844 117),Z6214,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u109 Z644 109),Z4219,(R (R Z7666 u64 64) u128 128),(R u109 Z644 109)⟩,⟨Z1315,Z4943,Z1315,Z1315⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z5603 u32 32) u96 96),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R Z3078 u64 64),(R (R Z6686 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z6917,Z35⟩,⟨Z864,Z4510,Z864,Z864⟩,⟨Z1533,(R (R Z5118 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2607,Z5737,Z2607,Z2607⟩⟩,⟨⟨Z257,Z3750,Z7132,Z257⟩,⟨(R u117 Z1062 117),Z4730,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1817,(R Z5276 u106 106),Z1817,Z1817⟩,⟨(R u117 Z2738 117),Z5860,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7426,(R (R Z491 u78 78) u106 106)⟩,⟨Z1181,(R Z4853 u78 78),Z1181,Z1181⟩,⟨(R u104 Z2061 104),(R (R Z5520 u32 32) u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2907 u128 128),Z6310,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z678 u46 46),Z4286,(R (R Z7762 u64 64) u128 128),(R Z678 u46 46)⟩,⟨Z1336,(R (R Z4987 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2267,(R (R Z5621 u32 32) u96 96),Z2267,Z2267⟩,⟨(R (R Z3181 u46 46) u64 64),Z6740,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3550,Z6961,(R u68 (R u65 Z118 65) 68)⟩,⟨Z914,(R Z4554 u106 106),Z914,Z914⟩,⟨(R u91 Z1591 91),(R Z5154 u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2663 u123 123),(R Z5758 u106 106),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z323,Z3795,Z7173,Z323⟩,⟨Z1101,(R Z4752 u78 78),Z1101,Z1101⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5329,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2759 53),Z5986,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z541,Z4074,Z7466,Z541⟩,⟨(R Z1229 u96 96),(R Z4874 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u104 Z2081 104),(R Z5548 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z2944 121),Z6442,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u47 Z720 47),Z4388,(R (R Z7826 u64 64) u128 128),(R u47 Z720 47)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5007,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u109 Z2330 109),(R (R Z5644 u32 32) u96 96),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z6779,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3595,(R (R Z7052 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z966,Z4608,Z966,Z966⟩,⟨Z1706,Z5207,Z1706,Z1706⟩,⟨Z2692,(R Z5787 u106 106),Z2692,Z2692⟩⟩,⟨⟨(R u68 Z366 68),Z3859,(R (R Z7256 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1124,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1124,Z1124⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5362,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2806,Z6110,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z583 68),Z4116,Z7576,(R u68 Z583 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4901 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2159 u46 46),Z5583,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2977 121),(R Z6554 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z752,(R (R Z4442 u32 32) u96 96),Z752,Z752⟩,⟨Z1447,Z5038,Z1447,Z1447⟩,⟨(R u47 Z2410 47),(R Z5663 u106 106),(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3355,(R (R Z6828 u64 64) u128 128),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R (R Z6883 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R Z4465 u32 32) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1505,Z5067,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5704,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3708,Z7083,(R u65 Z218 65)⟩,⟨(R u68 Z1015 68),Z4697,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1790,Z5247,Z1790,Z1790⟩,⟨Z2718,Z5842,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z430 65),Z3899,(R Z7358 u46 46),(R u65 Z430 65)⟩,⟨Z1164,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1164,Z1164⟩,⟨(R u47 Z1988 47),Z5414,(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u117 Z2848 117),Z6234,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z654,Z4235,(R (R (R Z7684 u46 46) u64 64) u128 128),Z654⟩,⟨Z1320,Z4948,Z1320,Z1320⟩,⟨Z2242,(R (R Z5607 u32 32) u96 96),Z2242,Z2242⟩,⟨Z3098,Z6716,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3500,Z6932,(R u4 (R u1 Z39 1) 4)⟩,⟨Z887,Z4518,Z887,Z887⟩,⟨(R Z1548 u96 96),(R (R Z5123 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2611,Z5742,Z2611,Z2611⟩⟩,⟨⟨Z277,Z3761,(R Z7141 u46 46),Z277⟩,⟨(R u117 Z1069 117),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1828 4),Z5284,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),Z5866,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z515,(R Z4022 u78 78),Z7439,Z515⟩,⟨Z1192,(R Z4857 u78 78),Z1192,Z1192⟩,⟨(R u104 Z2066 104),Z5526,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u57 Z2920 57),Z6330,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z708,Z4303,(R (R Z7775 u64 64) u128 128),Z708⟩,⟨Z1340,Z4991,Z1340,Z1340⟩,⟨Z2276,(R (R Z5632 u32 32) u96 96),Z2276,Z2276⟩,⟨Z3202,(R (R Z6747 u64 64) u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3566,(R (R Z7000 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z924,(R Z4576 u106 106),Z924,Z924⟩,⟨Z1595,Z5162,Z1595,Z1595⟩,⟨Z2668,(R Z5770 u106 106),Z2668,Z2668⟩⟩,⟨⟨Z330,Z3823,(R (R Z7187 u64 64) u128 128),Z330⟩,⟨Z1107,(R Z4761 u78 78),Z1107,Z1107⟩,⟨(R u53 Z1877 53),Z5339,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2763 53),Z6002,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4082 u106 106),(R Z7479 u46 46),(R u4 Z554 4)⟩,⟨(R Z1233 u96 96),(R Z4885 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2091 57),Z5555,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2948 57),Z6462,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4421 u32 32) u96 96),(R Z7844 u46 46),(R u47 Z724 47)⟩,⟨Z1410,Z5011,Z1410,Z1410⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R Z5648 u32 32) u96 96),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3317,Z6784,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3613,Z7059,(R u68 Z170 68)⟩,⟨(R u4 Z978 4),Z4616,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1726,Z5226,Z1726,Z1726⟩,⟨Z2698,Z5799,Z2698,Z2698⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3866,(R (R Z7271 u64 64) u128 128),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1128,(R Z4793 u78 78),Z1128,Z1128⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5375 u106 106),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u53 Z2810 53),Z6130,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4138 u32 32) u96 96),(R (R Z7596 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1288,Z4921,Z1288,Z1288⟩,⟨Z2189,(R (R Z5589 u32 32) u96 96),Z2189,Z2189⟩,⟨(R u57 Z3000 57),Z6594,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4446 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1469,Z5043,Z1469,Z1469⟩,⟨(R u47 Z2420 47),Z5673,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3373,Z6840,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R Z6852 u46 46),(R u1 Z8 1)⟩,⟨Z771,(R (R Z4453 u32 32) u96 96),Z771,Z771⟩,⟨Z1475,Z5049,Z1475,Z1475⟩,⟨(R u47 Z2461 47),Z5679,(R u47 Z2461 47),(R u47 Z2461 47)⟩⟩,⟨⟨Z175,Z3642,Z7066,Z175⟩,⟨(R u4 Z987 4),Z4658,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1744,(R (R Z5235 u32 32) u96 96),Z1744,Z1744⟩,⟨Z2704,Z5804,Z2704,Z2704⟩⟩,⟨⟨(R u1 Z389 1),Z3876,Z7297,(R u1 Z389 1)⟩,⟨Z1143,(R Z4817 u78 78),Z1143,Z1143⟩,⟨(R u104 Z1954 104),Z5383,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2821 53),(R Z6154 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z621 u45 45),Z4162,Z7643,(R Z621 u45 45)⟩,⟨Z1300,Z4928,Z1300,Z1300⟩,⟨Z2198,(R (R Z5595 u32 32) u96 96),Z2198,Z2198⟩,⟨(R u57 Z3013 57),(R (R Z6626 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3446,Z6902,(R u65 Z28 65)⟩,⟨(R u1 Z819 1),Z4478,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1510,(R (R Z5102 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2581,Z5718,Z2581,Z2581⟩⟩,⟨⟨Z243,Z3716,Z7108,Z243⟩,⟨(R u53 Z1038 53),Z4711,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1803,Z5257,Z1803,Z1803⟩,⟨(R u53 Z2726 53),Z5849,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z461,Z3939,(R (R (R Z7394 u46 46) u64 64) u128 128),Z461⟩,⟨Z1172,(R Z4842 u78 78),Z1172,Z1172⟩,⟨(R u104 Z2009 104),(R (R Z5512 u32 32) u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z6278 u46 46),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4262 u32 32) u96 96),(R (R Z7732 u64 64) u128 128),Z663⟩,⟨Z1328,(R (R Z4979 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2248,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2248,Z2248⟩,⟨(R (R Z3103 u123 123) u128 128),Z6732,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3530,Z6944,(R u4 (R u1 Z89 1) 4)⟩,⟨Z899,Z4534,Z899,Z899⟩,⟨Z1553,Z5134,Z1553,Z1553⟩,⟨Z2639,Z5749,Z2639,Z2639⟩⟩,⟨⟨Z301,Z3778,(R Z7154 u46 46),Z301⟩,⟨Z1082,(R Z4744 u78 78),Z1082,Z1082⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5299,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R (R u117 Z2752 117) u125 125),Z5958,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u91 Z525 91),Z4058,(R Z7449 u46 46),(R u91 Z525 91)⟩,⟨Z1209,(R (R Z4865 u78 78) u106 106),Z1209,Z1209⟩,⟨(R u104 Z2072 104),Z5536,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2928 57),Z6358,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z713,(R (R Z4372 u32 32) u96 96),Z7801,Z713⟩,⟨(R u91 Z1375 91),Z4999,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2290 u106 106),(R (R Z5637 u32 32) u96 96),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3207 u125 125) u128 128),Z6767,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3583,(R (R Z7021 u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u91 Z948 91),Z4594,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1659,Z5189,Z1659,Z1659⟩,⟨Z2677,(R Z5776 u106 106),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z339 4),Z3830,Z7200,(R u4 Z339 4)⟩,⟨Z1116,(R Z4773 u78 78),Z1116,Z1116⟩,⟨(R u117 Z1903 117),(R (R Z5345 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),Z6034,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4098,(R (R Z7511 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u57 Z1254 57),(R Z4893 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5569,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2953 57),(R (R Z6489 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z736,(R (R (R Z4429 u32 32) u96 96) u106 106),Z736,Z736⟩,⟨(R u91 Z1423 91),Z5022,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u109 Z2382 109),(R Z5653 u106 106),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3331,Z6797,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3413,(R Z6859 u46 46),(R u1 Z15 1)⟩,⟨(R Z781 u32 32),(R (R Z4457 u32 32) u96 96),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1485,Z5053,Z1485,Z1485⟩,⟨(R u104 Z2495 104),Z5694,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u65 Z202 65),Z3649,Z7072,(R u65 Z202 65)⟩,⟨(R u68 Z1002 68),Z4670,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1763 u106 106),(R (R Z5240 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2709,Z5811,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z415 65),Z3880,Z7302,(R u65 Z415 65)⟩,⟨Z1156,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1156,Z1156⟩,⟨(R u104 Z1964 104),Z5401,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u117 Z2835 117),Z6174,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z639,(R (R Z4204 u32 32) u96 96),(R (R Z7659 u64 64) u128 128),Z639⟩,⟨Z1311,Z4934,Z1311,Z1311⟩,⟨Z2224,(R (R Z5599 u32 32) u96 96),Z2224,Z2224⟩,⟨(R Z3074 u64 64),(R Z6674 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3470,Z6912,(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z4494,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1520,(R (R Z5115 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2601,Z5724,Z2601,Z2601⟩⟩,⟨⟨Z250,Z3727,(R (R Z7127 u64 64) u128 128),Z250⟩,⟨(R u117 Z1056 117),Z4720,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1814,Z5265,Z1814,Z1814⟩,⟨(R u53 Z2735 53),Z5855,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3994 u78 78),Z7413,(R Z487 u78 78)⟩,⟨Z1178,(R Z4848 u78 78),Z1178,Z1178⟩,⟨(R u104 Z2058 104),(R (R Z5517 u32 32) u96 96),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u104 Z2897 104),Z6298,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4274 u106 106),Z7749,(R Z675 u46 46)⟩,⟨Z1332,(R (R Z4984 u32 32) u96 96),Z1332,Z1332⟩,⟨Z2258,(R (R Z5618 u32 32) u96 96),Z2258,Z2258⟩,⟨Z3158,Z6737,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3546,Z6952,(R u68 (R u65 Z115 65) 68)⟩,⟨Z908,Z4546,Z908,Z908⟩,⟨Z1573,Z5147,Z1573,Z1573⟩,⟨Z2658,(R Z5755 u106 106),Z2658,Z2658⟩⟩,⟨⟨Z315,Z3784,(R Z7168 u46 46),Z315⟩,⟨Z1093,(R Z4748 u78 78),Z1093,Z1093⟩,⟨(R u68 Z1859 68),Z5309,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),Z5974,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z532,(R (R Z4070 u32 32) u96 96),Z7459,Z532⟩,⟨Z1218,(R Z4871 u78 78),Z1218,Z1218⟩,⟨(R u104 Z2078 104),Z5541,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2934 121),(R Z6386 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z717,(R Z4382 u106 106),(R Z7813 u46 46),Z717⟩,⟨(R (R u91 Z1389 91) u123 123),Z5003,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R Z2294 u106 106),(R (R Z5641 u32 32) u96 96),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u47 Z3230 47),Z6774,(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3591,(R (R Z7036 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z956,Z4602,Z956,Z956⟩,⟨(R u65 Z1694 65),Z5201,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2681,(R Z5782 u106 106),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z351 4),Z3841,(R (R Z7237 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1120,(R Z4779 u78 78),Z1120,Z1120⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5350 u32 32) u96 96),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2788 117),Z6094,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4108,(R (R Z7545 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R u121 Z1270 121),(R Z4898 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,Z5573,Z2151,Z2151⟩,⟨(R u121 Z2973 121),(R Z6518 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z743,(R (R Z4434 u32 32) u96 96),Z743,Z743⟩,⟨Z1435,Z5026,Z1435,Z1435⟩,⟨(R u47 Z2407 47),Z5660,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3351,Z6821,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R (R Z6877 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z793,(R (R Z4461 u32 32) u96 96),Z793,Z793⟩,⟨(R Z1498 u125 125),(R (R Z5060 u32 32) u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5700,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3677,(R Z7078 u46 46),(R u65 Z212 65)⟩,⟨(R u68 Z1010 68),Z4683,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1787,(R (R Z5244 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2715,Z5816,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z424 65),Z3884,(R (R Z7331 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1161,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1161,Z1161⟩,⟨Z1970,Z5405,Z1970,Z1970⟩,⟨(R u117 Z2845 117),(R Z6218 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u109 Z645 109),Z4220,Z7671,(R u109 Z645 109)⟩,⟨Z1316,Z4945,Z1316,Z1316⟩,⟨(R Z2239 u123 123),(R (R Z5604 u32 32) u96 96),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3092,(R Z6694 u46 46),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3489,Z6923,(R u4 (R u1 Z36 1) 4)⟩,⟨Z873,Z4512,Z873,Z873⟩,⟨Z1535,(R (R Z5120 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2608,Z5738,Z2608,Z2608⟩⟩,⟨⟨Z264,Z3753,(R Z7133 u46 46),Z264⟩,⟨(R u117 Z1064 117),Z4732,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1818,Z5278,Z1818,Z1818⟩,⟨(R u117 Z2740 117),Z5861,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4006 u78 78),Z7427,(R (R Z492 u78 78) u106 106)⟩,⟨Z1182,(R Z4854 u78 78),Z1182,Z1182⟩,⟨(R u104 Z2062 104),Z5521,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 Z2914 57),Z6314,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z705,Z4290,(R (R (R Z7765 u46 46) u64 64) u128 128),Z705⟩,⟨Z1337,(R (R Z4988 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2273,(R (R Z5622 u32 32) u96 96),Z2273,Z2273⟩,⟨(R (R Z3182 u46 46) u64 64),Z6743,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3553,(R (R Z6970 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z915,(R Z4556 u106 106),Z915,Z915⟩,⟨(R u91 Z1592 91),(R Z5156 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2665 u123 123),(R Z5759 u106 106),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z327,Z3801,Z7179,Z327⟩,⟨Z1103,(R Z4754 u78 78),Z1103,Z1103⟩,⟨(R u68 Z1864 68),(R Z5330 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),Z5990,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z546,Z4078,(R (R Z7467 u64 64) u128 128),Z546⟩,⟨(R Z1230 u96 96),(R Z4875 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u104 Z2082 104),(R Z5550 u106 106),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R Z6446 u64 64) u128 128),(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩⟩,⟨⟨(R u47 Z721 47),Z4408,(R Z7828 u46 46),(R u47 Z721 47)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5008,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u109 Z2339 109),(R (R Z5645 u32 32) u96 96),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z6781,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3596,Z7053,(R u68 Z167 68)⟩,⟨Z970,Z4610,Z970,Z970⟩,⟨Z1712,(R (R Z5222 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2693,Z5796,Z2693,Z2693⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3860,(R Z7261 u46 46),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1125,(R (R Z4789 u78 78) u106 106),Z1125,Z1125⟩,⟨Z1924,Z5366,Z1924,Z1924⟩,⟨(R u53 Z2807 53),Z6114,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4118,(R (R Z7577 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4902 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2160,Z5585,Z2160,Z2160⟩,⟨(R u121 Z2979 121),Z6562,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4443 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1450,Z5039,Z1450,Z1450⟩,⟨(R u47 Z2411 47),(R Z5668 u106 106),(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3357,Z6829,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3428,Z6892,(R u65 Z24 65)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z4466 u32 32) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1506,Z5072,Z1506,Z1506⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5706,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3710,Z7086,(R u65 Z219 65)⟩,⟨(R u68 Z1016 68),Z4698,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1796,Z5249,Z1796,Z1796⟩,⟨(R u53 Z2721 53),Z5843,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3911,(R (R Z7361 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1165,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1165,Z1165⟩,⟨(R u47 Z1995 47),Z5416,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2857,Z6238,Z2857,Z2857⟩⟩,⟨⟨Z655,Z4240,(R (R Z7687 u64 64) u128 128),Z655⟩,⟨Z1322,Z4950,Z1322,Z1322⟩,⟨Z2243,(R (R (R Z5608 u32 32) u96 96) u106 106),Z2243,Z2243⟩,⟨(R (R Z3099 u123 123) u128 128),Z6717,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3501,Z6934,(R u68 (R u65 Z62 65) 68)⟩,⟨Z890,Z4520,Z890,Z890⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5124 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2613,Z5744,Z2613,Z2613⟩⟩,⟨⟨(R Z279 u78 78),Z3762,Z7143,(R Z279 u78 78)⟩,⟨Z1070,(R Z4739 u78 78),Z1070,Z1070⟩,⟨(R u4 Z1833 4),Z5293,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z5867,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4042 u78 78),(R (R Z7443 u64 64) u128 128),(R Z517 u27 27)⟩,⟨Z1195,(R Z4858 u78 78),Z1195,Z1195⟩,⟨(R u104 Z2067 104),Z5529,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z2921 57),(R Z6334 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u47 Z709 47),Z4306,(R (R Z7781 u64 64) u128 128),(R u47 Z709 47)⟩,⟨(R u91 Z1368 91),Z4993,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2278,(R (R Z5633 u32 32) u96 96),Z2278,Z2278⟩,⟨Z3203,Z6749,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3568,(R Z7005 u46 46),(R u4 Z153 4)⟩,⟨(R Z938 u27 27),(R Z4578 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u91 Z1596 91),Z5173,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2671,(R Z5772 u106 106),Z2671,Z2671⟩⟩,⟨⟨Z332,Z3826,Z7193,Z332⟩,⟨Z1110,(R Z4762 u78 78),Z1110,Z1110⟩,⟨(R u53 Z1881 53),(R (R Z5340 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2780 117),(R Z6014 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4086,(R (R Z7482 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R Z1234 u96 96),(R Z4886 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2093 57),Z5556,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2949 57),Z6466,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u47 Z725 47),(R (R Z4422 u32 32) u96 96),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u47 Z725 47)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5012 u106 106),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z5649 u32 32) u96 96),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3319,Z6788,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3620,Z7060,(R u68 Z171 68)⟩,⟨(R u4 Z980 4),Z4618,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1729,Z5229,Z1729,Z1729⟩,⟨Z2699,Z5800,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z377 68),Z3868,(R (R Z7277 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1129,(R Z4795 u78 78),Z1129,Z1129⟩,⟨(R Z1949 u46 46),(R Z5376 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2817 53),Z6134,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4140 u32 32) u96 96),(R (R Z7604 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1290,(R (R Z4924 u32 32) u96 96),Z1290,Z1290⟩,⟨(R u47 Z2190 47),(R (R Z5591 u32 32) u96 96),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u57 Z3001 57),(R (R Z6598 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4448 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1470,Z5044,Z1470,Z1470⟩,⟨(R u47 Z2421 47),Z5675,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3375,Z6843,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3386,Z6854,(R u1 Z12 1)⟩,⟨Z773,(R (R Z4454 u32 32) u96 96),Z773,Z773⟩,⟨Z1476,Z5050,Z1476,Z1476⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5688,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z3644,(R (R Z7067 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u4 Z989 4),Z4660,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1760 u106 106),(R (R Z5236 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2705,Z5805,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z392 1),Z3877,Z7298,(R u1 Z392 1)⟩,⟨Z1146,(R Z4819 u78 78),Z1146,Z1146⟩,⟨Z1957,Z5386,Z1957,Z1957⟩,⟨(R u53 Z2822 53),Z6162,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z624 u45 45),Z4166,Z7647,(R Z624 u45 45)⟩,⟨Z1302,Z4930,Z1302,Z1302⟩,⟨(R u47 Z2207 47),(R (R Z5596 u32 32) u96 96),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3052,Z6634,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,Z6907,(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4486,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1517,Z5104,Z1517,Z1517⟩,⟨Z2582,Z5721,Z2582,Z2582⟩⟩,⟨⟨Z244,Z3719,(R (R Z7117 u64 64) u128 128),Z244⟩,⟨(R u53 Z1041 53),Z4714,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1805,(R Z5258 u106 106),Z1805,Z1805⟩,⟨(R u53 Z2728 53),Z5851,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z462,Z3963,(R (R Z7397 u64 64) u128 128),Z462⟩,⟨Z1175,(R Z4843 u78 78),Z1175,Z1175⟩,⟨(R u104 Z2010 104),(R (R Z5514 u32 32) u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2891 104),Z6286,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z664,(R (R Z4264 u32 32) u96 96),(R (R Z7740 u64 64) u128 128),Z664⟩,⟨Z1329,(R (R Z4980 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2253,(R (R (R Z5614 u32 32) u96 96) u106 106),Z2253,Z2253⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6733,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3531,(R (R Z6945 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z901,Z4535,Z901,Z901⟩,⟨Z1567,Z5135,Z1567,Z1567⟩,⟨Z2645,Z5751,Z2645,Z2645⟩⟩,⟨⟨Z302,Z3780,(R (R Z7157 u64 64) u128 128),Z302⟩,⟨Z1087,(R Z4745 u78 78),Z1087,Z1087⟩,⟨(R u68 Z1853 68),Z5302,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z5962,Z2753,Z2753⟩⟩,⟨⟨Z526,Z4066,(R (R Z7452 u64 64) u128 128),Z526⟩,⟨Z1211,(R (R Z4866 u78 78) u106 106),Z1211,Z1211⟩,⟨(R u104 Z2073 104),Z5538,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z2929 57),Z6362,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u47 Z714 47),Z4374,(R (R Z7802 u64 64) u128 128),(R u47 Z714 47)⟩,⟨(R u91 Z1379 91),Z5000,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2291 u106 106),(R (R Z5638 u32 32) u96 96),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3208 u125 125) u128 128),Z6769,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3585,(R (R Z7030 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z950,Z4596,Z950,Z950⟩,⟨(R u1 Z1663 1),Z5191,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,(R Z5778 u106 106),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z340 4),Z3833,(R (R Z7201 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1117,(R Z4775 u78 78),Z1117,Z1117⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5346 u32 32) u96 96),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2785 117),Z6038,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4102,(R (R Z7521 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R Z1256 u27 27),(R Z4894 u78 78),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5570,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2954 57),(R (R Z6490 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z737,(R (R (R Z4430 u32 32) u96 96) u106 106),Z737,Z737⟩,⟨(R u91 Z1424 91),Z5023,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,Z5654,Z2388,Z2388⟩,⟨Z3333,(R (R Z6805 u64 64) u128 128),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R (R Z6862 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R Z783 u32 32),(R (R Z4458 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1487,Z5054,Z1487,Z1487⟩,⟨(R u104 Z2498 104),Z5697,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u65 Z206 65),Z3651,Z7073,(R u65 Z206 65)⟩,⟨(R u68 Z1004 68),Z4672,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1764 u106 106),(R (R Z5241 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2710,Z5812,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z418 65),Z3881,(R Z7303 u46 46),(R u65 Z418 65)⟩,⟨Z1157,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1157,Z1157⟩,⟨(R u104 Z1965 104),Z5402,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2836 117),Z6186,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u109 Z640 109),Z4211,Z7660,(R u109 Z640 109)⟩,⟨Z1313,(R (R Z4939 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2230,(R (R Z5601 u32 32) u96 96),Z2230,Z2230⟩,⟨(R Z3075 u64 64),Z6682,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3471,(R Z6913 u46 46),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z4502,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1521 u32 32),(R (R Z5116 u32 32) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2602,Z5734,Z2602,Z2602⟩⟩,⟨⟨Z251,Z3729,Z7128,Z251⟩,⟨(R u117 Z1058 117),Z4726,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1815,Z5267,Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z5856,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R Z7422 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1179,(R (R Z4849 u78 78) u106 106),Z1179,Z1179⟩,⟨(R u104 Z2059 104),(R (R Z5518 u32 32) u96 96),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u104 Z2901 104),Z6302,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4275 u106 106),(R (R Z7753 u64 64) u128 128),(R Z676 u46 46)⟩,⟨Z1334,(R (R Z4985 u32 32) u96 96),Z1334,Z1334⟩,⟨Z2264,(R (R Z5619 u32 32) u96 96),Z2264,Z2264⟩,⟨(R (R Z3179 u46 46) u64 64),Z6738,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3547,Z6957,(R u68 (R u65 Z116 65) 68)⟩,⟨Z911,Z4550,Z911,Z911⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5148 u106 106),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R Z2660 u123 123),(R Z5756 u106 106),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z316,Z3787,(R (R (R Z7169 u46 46) u64 64) u128 128),Z316⟩,⟨Z1098,(R Z4749 u78 78),Z1098,Z1098⟩,⟨(R u68 Z1860 68),Z5311,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),Z5978,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4071 u32 32) u96 96),(R (R Z7460 u64 64) u128 128),(R u91 Z535 91)⟩,⟨Z1221,(R Z4872 u78 78),Z1221,Z1221⟩,⟨(R u104 Z2079 104),(R Z5542 u106 106),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u121 Z2942 121),Z6394,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4384 u106 106),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u47 Z718 47)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5005,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u109 Z2326 109),(R (R Z5642 u32 32) u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u47 Z3231 47),(R Z6775 u46 46),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3593,Z7038,(R u68 Z164 68)⟩,⟨(R u91 Z958 91),Z4604,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1700 65),Z5203,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2683,(R Z5783 u106 106),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z361 68),Z3854,Z7250,(R u68 Z361 68)⟩,⟨Z1122,(R Z4782 u78 78),Z1122,Z1122⟩,⟨(R u117 Z1913 117),(R (R Z5351 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2789 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4110,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R u121 Z1271 121),(R Z4899 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2157 u46 46),Z5576,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2974 121),Z6526,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z745,(R (R Z4435 u32 32) u96 96),Z745,Z745⟩,⟨Z1436,Z5027,Z1436,Z1436⟩,⟨(R u47 Z2408 47),Z5661,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3352,Z6822,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R Z6879 u46 46),(R u65 Z21 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4462 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1499 u125 125),Z5062,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5701,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3684,Z7080,(R u65 Z213 65)⟩,⟨(R u68 Z1012 68),Z4690,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1788,(R (R Z5245 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2716,Z5838,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z427 65),Z3885,(R (R Z7342 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1162,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1162,Z1162⟩,⟨Z1975,Z5407,Z1975,Z1975⟩,⟨(R u117 Z2846 117),Z6226,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z646 u78 78),Z4226,(R (R Z7672 u64 64) u128 128),(R Z646 u78 78)⟩,⟨Z1317,Z4946,Z1317,Z1317⟩,⟨(R (R Z2240 u111 111) u123 123),(R (R Z5605 u32 32) u96 96),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3093,(R (R (R Z6698 u46 46) u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3495,(R Z6928 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z882,(R Z4514 u106 106),Z882,Z882⟩,⟨Z1544,(R (R Z5121 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2609,Z5739,Z2609,Z2609⟩⟩,⟨⟨(R Z275 u78 78),Z3756,(R (R Z7136 u64 64) u128 128),(R Z275 u78 78)⟩,⟨(R u117 Z1065 117),(R Z4735 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1822 4),Z5279,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),Z5864,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z493,(R (R Z4010 u78 78) u106 106),(R (R Z7433 u64 64) u128 128),Z493⟩,⟨Z1186,(R Z4855 u78 78),Z1186,Z1186⟩,⟨(R u104 Z2064 104),Z5523,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u57 Z2917 57),Z6318,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z706,Z4291,(R (R Z7768 u64 64) u128 128),Z706⟩,⟨Z1338,(R (R Z4989 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2274,(R (R Z5623 u32 32) u96 96),Z2274,Z2274⟩,⟨(R Z3183 u46 46),(R Z6744 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3555,(R (R Z6981 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z916,(R Z4562 u106 106),Z916,Z916⟩,⟨Z1593,Z5158,Z1593,Z1593⟩,⟨Z2666,(R Z5760 u106 106),Z2666,Z2666⟩⟩,⟨⟨Z328,Z3806,Z7181,Z328⟩,⟨Z1104,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1104,Z1104⟩,⟨Z1871,Z5331,Z1871,Z1871⟩,⟨(R u53 Z2761 53),Z5994,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4079,Z7472,(R u4 Z548 4)⟩,⟨Z1231,(R Z4883 u78 78),Z1231,Z1231⟩,⟨Z2083,Z5552,Z2083,Z2083⟩,⟨Z2946,Z6450,Z2946,Z2946⟩⟩,⟨⟨Z722,Z4418,(R (R (R Z7829 u46 46) u64 64) u128 128),Z722⟩,⟨Z1394,Z5009,Z1394,Z1394⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z5646 u32 32) u96 96),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z6782,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3599,Z7056,(R u68 Z168 68)⟩,⟨(R u4 Z973 4),Z4612,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1723,Z5224,Z1723,Z1723⟩,⟨Z2694,Z5797,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z371 68),Z3861,(R (R Z7264 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1126,(R Z4790 u78 78),Z1126,Z1126⟩,⟨(R (R Z1945 u40 40) u46 46),Z5369,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u53 Z2808 53),Z6122,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4120,Z7586,(R u68 Z587 68)⟩,⟨(R u121 Z1279 121),(R Z4903 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2161 u46 46),(R (R Z5587 u32 32) u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2981 121),(R (R Z6565 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4444 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1458,Z5041,Z1458,Z1458⟩,⟨(R u47 Z2418 47),(R Z5669 u106 106),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3359,(R (R Z6838 u64 64) u128 128),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3430,(R Z6897 u46 46),(R u65 Z25 65)⟩,⟨(R Z809 u96 96),(R (R Z4467 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1507,(R (R Z5075 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5708 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z225,Z3712,(R (R Z7094 u64 64) u128 128),Z225⟩,⟨Z1023,Z4699,Z1023,Z1023⟩,⟨Z1797,Z5252,Z1797,Z1797⟩,⟨(R u53 Z2722 53),Z5846,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z440,(R (R Z3922 u32 32) u96 96),(R (R Z7369 u64 64) u128 128),Z440⟩,⟨Z1166,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1166,Z1166⟩,⟨(R Z2000 u40 40),(R (R Z5509 u32 32) u96 96),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2859,Z6246,Z2859,Z2859⟩⟩,⟨⟨Z657,Z4243,(R (R Z7696 u64 64) u128 128),Z657⟩,⟨Z1325,(R (R Z4966 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2245,(R (R (R Z5610 u32 32) u96 96) u106 106),Z2245,Z2245⟩,⟨(R (R Z3100 u123 123) u128 128),Z6719,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3503,Z6937,(R u68 (R u65 Z63 65) 68)⟩,⟨Z891,Z4526,Z891,Z891⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5125 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2623,Z5746,Z2623,Z2623⟩⟩,⟨⟨(R Z280 u78 78),Z3763,(R (R Z7144 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1076,(R Z4740 u78 78),Z1076,Z1076⟩,⟨(R u4 Z1834 4),Z5294,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),Z5869,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4046 u78 78),Z7444,(R Z518 u27 27)⟩,⟨(R Z1203 u32 32),(R (R Z4859 u78 78) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u104 Z2068 104),Z5531,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z2922 57),Z6342,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z710,Z4310,(R (R Z7790 u64 64) u128 128),Z710⟩,⟨(R u91 Z1370 91),Z4996,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2285,(R (R Z5634 u32 32) u96 96),Z2285,Z2285⟩,⟨Z3204,Z6755,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3570,(R (R Z7008 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z940,(R Z4579 u106 106),Z940,Z940⟩,⟨(R u91 Z1597 91),Z5179,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2672,(R Z5773 u106 106),Z2672,Z2672⟩⟩,⟨⟨Z333,Z3827,Z7195,Z333⟩,⟨Z1113,(R Z4764 u78 78),Z1113,Z1113⟩,⟨(R u53 Z1883 53),(R (R Z5341 u32 32) u96 96),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2781 117),Z6022,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4087,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1235,(R Z4889 u78 78),Z1235,Z1235⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5558,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2950 57),Z6474,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z732,(R (R Z4425 u32 32) u96 96),(R (R Z7848 u64 64) u128 128),Z732⟩,⟨(R Z1418 u27 27),(R Z5017 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z5650 u32 32) u96 96),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3321,(R Z6789 u46 46),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3633,Z7061,(R u68 Z172 68)⟩,⟨(R u4 Z982 4),Z4650,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1734,Z5230,Z1734,Z1734⟩,⟨Z2700,Z5801,Z2700,Z2700⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3873,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1134,(R Z4798 u78 78),Z1134,Z1134⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5378 u106 106),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u53 Z2818 53),Z6138,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z595,Z4142,(R Z7628 u46 46),Z595⟩,⟨Z1291,Z4925,Z1291,Z1291⟩,⟨(R u47 Z2194 47),(R (R Z5592 u32 32) u96 96),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3002 57),Z6610,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z758,(R (R Z4449 u32 32) u96 96),Z758,Z758⟩,⟨Z1471,Z5045,Z1471,Z1471⟩,⟨(R u47 (R Z2422 u45 45) 47),Z5676,(R u47 (R Z2422 u45 45) 47),(R u47 (R Z2422 u45 45) 47)⟩,⟨Z3376,(R Z6844 u46 46),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3390,(R (R Z6855 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z779 u32 32),(R (R Z4455 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1479,Z5051,Z1479,Z1479⟩,⟨(R u104 Z2491 104),Z5689,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u1 Z180 1),Z3645,Z7070,(R u1 Z180 1)⟩,⟨(R u4 Z990 4),Z4666,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1761,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1761,Z1761⟩,⟨Z2706,Z5808,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z395 1),Z3878,Z7299,(R u1 Z395 1)⟩,⟨Z1151,(R Z4822 u78 78),Z1151,Z1151⟩,⟨(R u104 Z1961 104),Z5398,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2833 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z637,Z4186,(R (R Z7651 u64 64) u128 128),Z637⟩,⟨Z1305,Z4931,Z1305,Z1305⟩,⟨Z2213,(R (R Z5597 u32 32) u96 96),Z2213,Z2213⟩,⟨Z3072,(R Z6638 u46 46),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,Z6908,(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z4490,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1518,Z5109,Z1518,Z1518⟩,⟨Z2585,Z5722,Z2585,Z2585⟩⟩,⟨⟨Z248,Z3725,Z7118,Z248⟩,⟨(R u53 Z1043 53),Z4716,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1808,Z5261,Z1808,Z1808⟩,⟨(R u53 Z2729 53),Z5852,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z464,Z3971,Z7402,Z464⟩,⟨Z1176,(R Z4845 u78 78),Z1176,Z1176⟩,⟨(R u104 Z2013 104),(R (R Z5515 u32 32) u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2892,(R (R Z6290 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨Z666,Z4266,(R Z7744 u46 46),Z666⟩,⟨Z1330,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1330,Z1330⟩,⟨Z2254,(R (R (R Z5615 u32 32) u96 96) u106 106),Z2254,Z2254⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6734,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3534,Z6946,(R u4 (R u1 Z91 1) 4)⟩,⟨Z903,Z4538,Z903,Z903⟩,⟨Z1568,Z5136,Z1568,Z1568⟩,⟨Z2646,Z5752,Z2646,Z2646⟩⟩,⟨⟨Z303,Z3782,(R Z7163 u46 46),Z303⟩,⟨Z1088,(R Z4746 u78 78),Z1088,Z1088⟩,⟨(R u68 Z1854 68),Z5304,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),Z5966,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u91 Z529 91),Z4068,Z7453,(R u91 Z529 91)⟩,⟨Z1212,(R (R Z4867 u78 78) u106 106),Z1212,Z1212⟩,⟨(R u104 Z2076 104),Z5539,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2932 121),Z6370,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u47 Z715 47),Z4378,Z7810,(R u47 Z715 47)⟩,⟨(R u91 Z1381 91),Z5001,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2292 u106 106),(R (R Z5639 u32 32) u96 96),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3209 u125 125),Z6770,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3586,(R Z7032 u46 46),(R u68 Z161 68)⟩,⟨(R u91 Z952 91),Z4598,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u65 Z1689 65),(R (R Z5195 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2679,(R Z5779 u106 106),Z2679,Z2679⟩⟩,⟨⟨(R u4 Z345 4),Z3837,(R (R Z7226 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1118,(R Z4777 u78 78),Z1118,Z1118⟩,⟨(R u117 Z1907 117),(R (R Z5348 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2786 117),Z6042,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4106,(R (R Z7530 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4895 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2138,Z5571,Z2138,Z2138⟩,⟨(R u57 Z2955 57),(R (R Z6491 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z739,(R (R (R Z4432 u32 32) u96 96) u106 106),Z739,Z739⟩,⟨(R u91 Z1429 91),Z5024,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5658,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3337,Z6808,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3418,(R (R Z6868 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R Z784 u32 32),(R (R Z4459 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1495 u125 125),Z5055,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2503 u111 111) u128 128),Z5698,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3674,Z7074,(R u65 Z207 65)⟩,⟨(R u68 Z1006 68),Z4674,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1765,(R (R Z5242 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2713,Z5813,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z421 65),Z3882,(R (R Z7306 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1158,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1158,Z1158⟩,⟨(R u104 Z1966 104),Z5403,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2843 117),Z6206,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4214 u106 106),Z7665,(R u109 Z641 109)⟩,⟨Z1314,Z4941,Z1314,Z1314⟩,⟨(R (R Z2236 u111 111) u123 123),(R (R Z5602 u32 32) u96 96),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3076,(R (R Z6685 u64 64) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3472,(R (R Z6916 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z859,Z4504,Z859,Z859⟩,⟨Z1531,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1531,Z1531⟩,⟨Z2606,Z5735,Z2606,Z2606⟩⟩,⟨⟨Z254,Z3732,Z7129,Z254⟩,⟨(R u117 Z1059 117),Z4727,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1816,(R Z5272 u106 106),Z1816,Z1816⟩,⟨(R u117 Z2737 117),Z5859,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7424,(R Z490 u106 106)⟩,⟨Z1180,(R Z4852 u78 78),Z1180,Z1180⟩,⟨(R u104 Z2060 104),(R (R Z5519 u32 32) u96 96),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u104 Z2904 104),Z6306,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R Z677 u46 46),Z4278,(R Z7759 u46 46),(R Z677 u46 46)⟩,⟨Z1335,(R (R Z4986 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2266,(R (R Z5620 u32 32) u96 96),Z2266,Z2266⟩,⟨(R Z3180 u64 64),Z6739,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3548,(R (R Z6958 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z913,Z4552,Z913,Z913⟩,⟨(R u91 Z1590 91),(R Z5153 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2661 u123 123),(R Z5757 u106 106),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z322,Z3789,(R (R Z7172 u64 64) u128 128),Z322⟩,⟨Z1100,(R Z4750 u78 78),Z1100,Z1100⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z5327 u32 32) u96 96),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2758 53),Z5982,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4072 u32 32) u96 96),Z7461,(R u91 Z538 91)⟩,⟨Z1224,(R Z4873 u78 78),Z1224,Z1224⟩,⟨(R u104 Z2080 104),(R Z5544 u106 106),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u121 Z2943 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z719,Z4386,(R (R Z7817 u64 64) u128 128),Z719⟩,⟨(R (R u91 Z1391 91) u123 123),Z5006,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u109 Z2328 109),(R (R Z5643 u32 32) u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3233 u64 64),(R (R Z6778 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3594,Z7046,(R u68 Z165 68)⟩,⟨(R u91 Z961 91),Z4606,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1703 65),Z5206,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2684,(R Z5785 u106 106),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z365 68),Z3858,Z7252,(R u68 Z365 68)⟩,⟨Z1123,(R Z4785 u78 78),Z1123,Z1123⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5359,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2805,Z6106,Z2805,Z2805⟩⟩,⟨⟨(R u68 Z581 68),Z4114,Z7567,(R u68 Z581 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4900 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2158 u46 46),Z5581,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2976 121),(R (R Z6530 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z748,(R (R Z4436 u32 32) u96 96),Z748,Z748⟩,⟨(R Z1446 u96 96),Z5028,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u47 Z2409 47),Z5662,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3353,(R Z6825 u46 46),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,(R (R (R Z6880 u46 46) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z806 u78 78),(R (R Z4463 u32 32) u96 96),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1500,Z5064,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5702,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3707,(R (R Z7081 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u68 Z1013 68),Z4692,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1789,(R (R Z5246 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2717,Z5839,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z428 65),Z3886,(R (R Z7352 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1163,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1163,Z1163⟩,⟨Z1977,Z5411,Z1977,Z1977⟩,⟨(R u117 Z2847 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z653,Z4228,(R (R Z7681 u64 64) u128 128),Z653⟩,⟨Z1319,Z4947,Z1319,Z1319⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z5606 u32 32) u96 96),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3094,(R (R Z6710 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3498,(R (R Z6931 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z885,(R Z4516 u106 106),Z885,Z885⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5122 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2610,Z5740,Z2610,Z2610⟩⟩,⟨⟨(R Z276 u78 78),Z3757,Z7137,(R Z276 u78 78)⟩,⟨(R u117 Z1067 117),(R Z4737 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1827 4),Z5282,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),Z5865,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4016 u78 78),Z7434,(R Z514 u27 27)⟩,⟨Z1189,(R Z4856 u78 78),Z1189,Z1189⟩,⟨(R u104 Z2065 104),Z5525,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u57 Z2918 57),Z6322,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z707,Z4294,(R Z7772 u46 46),Z707⟩,⟨Z1339,(R (R Z4990 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2275,(R (R Z5624 u32 32) u96 96),Z2275,Z2275⟩,⟨(R (R Z3184 u46 46) u64 64),Z6746,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3563,(R (R Z6991 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z917,(R Z4570 u106 106),Z917,Z917⟩,⟨Z1594,Z5161,Z1594,Z1594⟩,⟨Z2667,(R Z5769 u106 106),Z2667,Z2667⟩⟩,⟨⟨Z329,Z3808,(R Z7184 u46 46),Z329⟩,⟨Z1105,(R Z4757 u78 78),Z1105,Z1105⟩,⟨(R u53 Z1874 53),Z5333,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),Z5998,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4080,(R (R Z7473 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R Z1232 u96 96),(R Z4884 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2086 57),Z5553,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),Z6454,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u47 Z723 47),Z4420,(R (R Z7832 u64 64) u128 128),(R u47 Z723 47)⟩,⟨Z1409,Z5010,Z1409,Z1409⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R Z5647 u32 32) u96 96),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R (R (R Z3263 u111 111) u123 123) u125 125),Z6783,(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3610,Z7058,(R u68 Z169 68)⟩,⟨(R u4 Z976 4),Z4614,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1724,(R Z5225 u106 106),Z1724,Z1724⟩,⟨Z2697,Z5798,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z372 68),Z3862,Z7270,(R u68 Z372 68)⟩,⟨Z1127,(R Z4792 u78 78),Z1127,Z1127⟩,⟨(R (R Z1946 u40 40) u46 46),Z5372,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u53 Z2809 53),Z6126,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4137 u32 32) u96 96),(R (R Z7587 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R u121 Z1280 121),(R (R Z4908 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2162 u46 46),(R (R (R Z5588 u32 32) u96 96) u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z2998 u106 106),(R (R Z6566 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4445 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1459,Z5042,Z1459,Z1459⟩,⟨(R u47 Z2419 47),(R Z5671 u106 106),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3372,Z6839,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3441,(R (R Z6900 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z4468 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1508,Z5081,Z1508,Z1508⟩,⟨Z2560,(R Z5713 u106 106),Z2560,Z2560⟩⟩,⟨⟨Z228,Z3713,Z7097,Z228⟩,⟨(R u53 Z1027 53),Z4700,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1799,Z5253,Z1799,Z1799⟩,⟨(R u53 Z2724 53),Z5847,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z453,(R (R Z3923 u32 32) u96 96),(R Z7388 u46 46),Z453⟩,⟨Z1167,(R Z4838 u78 78),Z1167,Z1167⟩,⟨(R u104 Z2004 104),(R (R Z5510 u32 32) u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2880 u40 40) u64 64),Z6250,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z658,Z4252,(R (R Z7717 u64 64) u128 128),Z658⟩,⟨Z1326,Z4973,Z1326,Z1326⟩,⟨Z2246,(R (R (R Z5611 u32 32) u96 96) u106 106),Z2246,Z2246⟩,⟨(R (R Z3101 u123 123) u128 128),(R Z6727 u46 46),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3505,Z6941,(R u68 (R u65 Z64 65) 68)⟩,⟨Z895,Z4528,Z895,Z895⟩,⟨(R Z1551 u78 78),(R (R Z5126 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2634,Z5747,Z2634,Z2634⟩⟩,⟨⟨Z281,Z3775,(R Z7148 u46 46),Z281⟩,⟨Z1079,(R (R Z4741 u78 78) u106 106),Z1079,Z1079⟩,⟨(R u4 Z1838 4),Z5295,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),Z5871,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u91 Z522 91),Z4050,Z7445,(R u91 Z522 91)⟩,⟨(R Z1207 u32 32),(R (R Z4861 u78 78) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u104 Z2070 104),(R Z5532 u106 106),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z2925 57),(R (R Z6346 u64 64) u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z711,(R (R Z4369 u32 32) u96 96),(R (R (R Z7793 u46 46) u64 64) u128 128),Z711⟩,⟨(R u91 Z1372 91),Z4997,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2287,(R (R Z5635 u32 32) u96 96),Z2287,Z2287⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z6763 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3581,(R Z7012 u46 46),(R u4 Z157 4)⟩,⟨(R Z941 u27 27),(R Z4586 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u91 Z1598 91),Z5184,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2673,(R Z5774 u106 106),Z2673,Z2673⟩⟩,⟨⟨Z334,Z3828,Z7197,Z334⟩,⟨Z1114,(R Z4766 u78 78),Z1114,Z1114⟩,⟨(R u53 Z1887 53),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2782 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4088,(R (R Z7488 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u57 Z1242 57),(R Z4890 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z5566,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),(R Z6478 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z733,(R (R Z4426 u32 32) u96 96),(R (R (R Z7851 u46 46) u64 64) u128 128),Z733⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5019 u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u109 Z2376 109),(R (R Z5651 u32 32) u96 96),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3323,(R (R Z6792 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3635,Z7063,(R u68 Z173 68)⟩,⟨(R u4 Z984 4),Z4652,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1735,Z5232,Z1735,Z1735⟩,⟨Z2701,Z5802,Z2701,Z2701⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3874,(R (R Z7292 u64 64) u128 128),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1135,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1135,Z1135⟩,⟨(R u104 Z1951 104),(R Z5379 u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u53 Z2819 53),Z6149,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z599,Z4146,Z7641,Z599⟩,⟨Z1296,Z4926,Z1296,Z1296⟩,⟨(R u47 Z2195 47),(R (R Z5593 u32 32) u96 96),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u57 Z3010 57),(R Z6614 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z762,(R (R Z4450 u32 32) u96 96),Z762,Z762⟩,⟨Z1472,Z5046,Z1472,Z1472⟩,⟨(R u47 (R Z2423 u45 45) 47),Z5677,(R u47 (R Z2423 u45 45) 47),(R u47 (R Z2423 u45 45) 47)⟩,⟨Z3382,(R (R Z6847 u64 64) u128 128),Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38745 ok38745)
