import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32612 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 10773096719422698307588) (lf 131951999451188) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 98531217821735768226848774) (lf 6493920523659648335884) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892971) (lf 1153049058022850582) (lf 892971) (lf 892971))) (node (node (lf 1253509) (lf 3506547) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 131948912361516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 1153049057351761932) (lf 130306155323533) (lf 130306155323533)) (node (lf 974965) (lf 882808885621522464) (lf 974965) (lf 974965))) (node (node (lf 14026940557) (lf 138547391594540) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 119858981978166) (lf 101717107957927) (lf 101717107957927)) (node (lf 120960776175764) (lf 5682272796012252938260) (lf 120960776175764) (lf 120960776175764)) (node (lf 14020088513050138345532) (lf 8191201136722760400934) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1270064574753816586) (lf 14362386518) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 69823216672815) (lf 139652607492186) (lf 69823216672815) (lf 69823216672815)) (node (lf 191321265094732) (lf 1153035863748902932) (lf 191321265094732) (lf 191321265094732)) (node (lf 3293461) (lf 8191246184813662093372) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 819750800968704134) (lf 138549069316174) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7047094345) (lf 792710503452639244) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 7010609509406131847194) (lf 1941613) (lf 1941613))) (node (node (lf 2885902347) (lf 3539325) (lf 2885902347) (lf 2885902347)) (node (lf 8781505959783715618958) (lf 95664357359662) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232104501263) (lf 1153003977508569102) (lf 52232104501263) (lf 52232104501263)) (node (lf 137455463973042) (lf 140750642249760) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 14161207443) (lf 117656670355508) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 117660227125306) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 792714901499150356) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304358887647) (lf 8191201142220318539824) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10403094669) (lf 16643981317) (lf 10403094669) (lf 10403094669)) (node (lf 140200551866551) (lf 138001326563388) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364418639) (lf 855766396733489174) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326241) (lf 1153042463637340222) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1155205) (lf 3277149) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 11677319212) (lf 15637749927) (lf 15637749927)) (node (lf 6107537483) (lf 8117360102938608271372) (lf 6107537483) (lf 6107537483)) (node (lf 7584211023) (lf 855774093314916384) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940491) (lf 95668115922990) (lf 9731940491) (lf 9731940491)) (node (lf 1466419) (lf 1135002771931316270) (lf 1466419) (lf 1466419)) (node (lf 131955422757064) (lf 6789149494732342476814) (lf 131955422757064) (lf 131955422757064)) (node (lf 16712130775) (lf 6789194542823244169252) (lf 16712130775) (lf 16712130775))) (node (node (lf 100615985504407) (lf 1080963975187660854) (lf 100615985504407) (lf 100615985504407)) (node (lf 1116994424628641944) (lf 13691043916) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1777753) (lf 6789149498030877360148) (lf 1777753) (lf 1777753)) (node (lf 17249018097) (lf 1153043562209460272) (lf 17249018097) (lf 17249018097))) (node (node (lf 105014032031895) (lf 1135039056553410672) (lf 105014032031895) (lf 105014032031895)) (node (lf 17248526513) (lf 846767996055027750) (lf 17248526513) (lf 17248526513)) (node (lf 15637979301) (lf 6789194535126662774806) (lf 15637979301) (lf 15637979301)) (node (lf 3440943) (lf 1153042464174211142) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598023) (lf 3359083) (lf 598023) (lf 598023)) (node (lf 12550758539) (lf 112157031759916) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140421) (lf 1153024868095590412) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312605488510992432) (lf 882802288551657504) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 783713206178758790) (lf 138549069389948) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 33538661720085) (lf 16107044916) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569923) (lf 8191201123528620867598) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315186360) (lf 1153040262869221412) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3825410069) (lf 13691314252) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150619963546) (lf 131948912361550) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909840411) (lf 8560117993903508357140) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 8191345261806441168952) (lf 3178765) (lf 3178765))) (node (node (lf 19327623192) (lf 138549069316140) (lf 19327623192) (lf 19327623192)) (node (lf 1459205866317692932) (lf 140754334220348) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 66527500754985) (lf 7674692293861860409366) (lf 66527500754985) (lf 66527500754985)) (lf 3391803)))) (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 12215107638) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 8559955859918876213260) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 811051) (lf 846761396367786010) (lf 811051) (lf 811051))) (node (node (lf 1384593) (lf 3408249) (lf 1384593) (lf 1384593)) (node (lf 97318524477583) (lf 963865983540690990) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 7674512145478718750734) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 999902477677985824) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 95666571952174) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 136351656640566) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 6789077440436839301140) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153060609606779068) (lf 1153025969352065062) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10671579275) (lf 1080981567373705302) (lf 10671579275) (lf 10671579275)) (node (lf 12819325111) (lf 16643981414) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 1153043560330412052) (lf 16980353243) (lf 16980353243)) (node (lf 3227927) (lf 8117540273311982485564) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3178841) (lf 1597575) (lf 1597575)) (node (lf 3288670247) (lf 1080983767940464730) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 936825693675978764) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 1153024869035114522) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688745) (lf 8043744282121173909550) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535523156041) (lf 738668406630514702) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023543) (lf 140750776483872) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 8926314548) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 8855419042361449857082) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804250415255) (lf 891794094777696276) (lf 135804250415255) (lf 135804250415255)) (node (lf 140203773386943) (lf 7674728336952530599984) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14832328845) (lf 16912449541) (lf 14832328845) (lf 14832328845)) (node (lf 140200551833775) (lf 140747018625038) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610245099679) (lf 1044917583901622294) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260709) (lf 1153030369411907652) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 12416589993) (lf 131948911951916) (lf 12416589993) (lf 12416589993)) (node (lf 5302214667) (lf 7305739392490930634764) (lf 5302214667) (lf 5302214667)) (node (lf 7449927727) (lf 1044925280483049504) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 102265185673274) (lf 1171471) (lf 1171471)) (node (lf 3959840803) (lf 12482723892) (lf 3959840803) (lf 3959840803)) (node (lf 131955422724240) (lf 6936768483318561112078) (lf 131955422724240) (lf 131955422724240)) (node (lf 16577650871) (lf 7674674287159932289060) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782210711) (lf 102263641718842) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576115739) (lf 139651667968076) (lf 34638576115739) (lf 34638576115739)) (node (lf 12691900403601495359512) (lf 7010555462912068419604) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3227907) (lf 7674692312553558081592) (lf 3227907) (lf 3227907))) (node (node (lf 122608365592731) (lf 1144052852877934716) (lf 122608365592731) (lf 122608365592731)) (node (lf 140750240579760) (lf 140754334122032) (lf 140750240579760) (lf 140750240579760)) (node (lf 15570862244) (lf 7305703369191469744150) (lf 15570862244) (lf 15570862244)) (node (lf 3424565) (lf 8191345275000580702288) (lf 3424565) (lf 3424565)))) (node (node (node (lf 204817) (lf 3506539) (lf 204817) (lf 204817)) (node (lf 33538393350157) (lf 131948912164908) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458639373) (lf 1153029266142167052) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057856689) (lf 1044931877552914464) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288473615) (lf 95666571690028) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593222676) (lf 131948912361524) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564352149) (lf 1153025967741452302) (lf 14564352149) (lf 14564352149)) (node (lf 1024123) (lf 6936768496512700645414) (lf 1024123) (lf 1024123))) (node (node (lf 5973155865) (lf 1089614) (lf 5973155865) (lf 5973155865)) (node (lf 33539064504365) (lf 9298140915524447191126) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584816600607743361050) (lf 8191210134026410508308) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293453) (lf 7305766440476973973564) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 963865988372807726) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 140754334384208) (lf 13758931139) (lf 13758931139)) (node (lf 13282196222757367775272) (lf 1153024868766679062) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3522875)))) (node (node (node (node (lf 548875) (lf 3408207) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 1080966175754420282) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 6493929530858903093260) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 140747823382554) (lf 1941707) (lf 1941707))) (node (node (lf 1646761) (lf 3187075) (lf 1646761) (lf 1646761)) (node (lf 105015105904783) (lf 100067235512366) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898083468) (lf 6051207674188580175886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 936853181466918944) (lf 811059) (lf 811059))) (node (node (lf 3422740499) (lf 1080959577141149742) (lf 3422740499) (lf 3422740499)) (node (lf 100617327796375) (lf 1144014369366786102) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 8559964871516177481748) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093884496544902529118) (lf 1153042462026727462) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14698111123) (lf 14630838362) (lf 14698111123) (lf 14698111123)) (node (lf 12819292335) (lf 138554572243056) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 6493947550754970746902) (lf 16980353243) (lf 16980353243)) (node (lf 3162395) (lf 8560280145480326545468) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3293529) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 16912728188) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 7305649320498383061004) (lf 15638012101) (lf 15638012101)) (node (lf 16980517101) (lf 1153030366593335322) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476885643) (lf 10604306437) (lf 11476885643) (lf 11476885643)) (node (lf 11215841098488869093392) (lf 119858445107246) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843418185) (lf 855761998686978062) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147447) (lf 1044949469739221024) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220755) (lf 138547525812276) (lf 1220755) (lf 1220755)) (node (lf 94300641405253634983526424) (lf 136351925076026) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804653068439) (lf 1044916484389994516) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445881521099197104318) (lf 7674737344151785357360) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14832607381) (lf 17046741118) (lf 14832607381) (lf 14832607381)) (node (lf 12819341497) (lf 846759199962005526) (lf 12819341497) (lf 12819341497)) (node (lf 122610177982622) (lf 7674584207470803320854) (lf 122610177982622) (lf 122610177982622)) (node (lf 3227943) (lf 8191345268403510935620) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 963870381587218476) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1153022669072302092) (lf 13758980235) (lf 13758980235)) (node (lf 17114734831) (lf 846767993437601824) (lf 17114734831) (lf 17114734831))) (node (node (lf 81605370723237347941498886) (lf 119857371734106) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12282388627) (lf 639028) (lf 12282388627) (lf 12282388627)) (node (lf 5839151171) (lf 7674674275065304383502) (lf 5839151171) (lf 5839151171)) (node (lf 13872496543863466164280) (lf 8191201135623248773156) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7896026205551489900678) (lf 12483354682) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 94905178124558541550600218) (lf 14630469710) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384921) (lf 8117360107336654782484) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 7969849224932702535736) (lf 3514795) (lf 3514795))) (node (node (lf 122608365592719) (lf 102265185058860) (lf 122608365592719) (lf 122608365592719)) (node (lf 4765294659) (lf 891816086956720188) (lf 4765294659) (lf 4765294659)) (node (lf 65427854647335) (lf 7674674279463350894614) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424567) (lf 1153043564893814872) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598041) (lf 3408241) (lf 598041) (lf 598041)) (node (lf 90673421238057828838834188) (lf 1080981565829988396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947084) (lf 7969930265536739541004) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789224625) (lf 882806686598234144) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435957261) (lf 102263507337260) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930775) (lf 9297996782744185028662) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832836805) (lf 8117504219226196017166) (lf 14832836805) (lf 14832836805)) (node (lf 2072827) (lf 7305739406784581795878) (lf 2072827) (lf 2072827))) (node (node (lf 12416393365) (lf 131950321729614) (lf 12416393365) (lf 12416393365)) (node (lf 1548475) (lf 138552827412566) (lf 1548475) (lf 1548475)) (node (lf 122610245001371) (lf 7674728321559367811092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 8191210156016643063868) (lf 3244303) (lf 3244303))) (node (node (lf 12013838499) (lf 1080959578684653614) (lf 12013838499) (lf 12013838499)) (node (lf 1679557) (lf 639588115048153100) (lf 1679557) (lf 1679557)) (node (lf 16712016073) (lf 7674737329858134196246) (lf 16712016073) (lf 16712016073)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 1080976071359070284) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436416069) (lf 8559964867118130970636) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 7674638252865355120666) (lf 1958059) (lf 1958059))) (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 112161863598126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523106831) (lf 6936651389728249266190) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023635) (lf 891820483057057824) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 100064618266676) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 8855355991966666555450) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 7305604288900155785236) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 115457101795695841518534718) (lf 8560118009296671146032) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 102815008776339) (lf 1106022) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325167) (lf 139654889193596) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 747680004065984534) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 1153029269497610302) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106501) (lf 3440987) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 138549069316198) (lf 7046897705) (lf 7046897705)) (node (lf 8560262142083443769540) (lf 7674593209172499939340) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980484301) (lf 1153049058291286042) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887652990688889487364) (lf 136348502523909) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686383) (lf 136351119769646) (lf 16174686383) (lf 16174686383)) (node (lf 12396716465226540187664) (lf 7674584203072756809742) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7986798679) (lf 140752387293216) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256632912558071889926) (lf 12214902838) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416639129) (lf 9298276008120105762874) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 7231862348601457147924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249067257) (lf 8560226095687728234544) (lf 17249067257) (lf 17249067257))) (node (node (lf 120958896783508) (lf 136348502524006) (lf 120958896783508) (lf 120958896783508)) (node (lf 17248542905) (lf 103360737280032) (lf 17248542905) (lf 17248542905)) (node (lf 843875) (lf 6936723451720333836310) (lf 843875) (lf 843875)) (node (lf 3457325) (lf 8560226107782356140102) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1630343) (lf 3228009) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 1080966172666970156) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 7674692288364302270476) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 140748628738080) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6420178585566483398790) (lf 1294471) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538930286629) (lf 1080981565829988404) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728707) (lf 7010609502809062080526) (lf 1728707) (lf 1728707)) (node (lf 141303956185305) (lf 1153030367264423972) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214797335) (lf 1135009369739460666) (lf 2214797335) (lf 2214797335)) (node (lf 103916399648923) (lf 16107044942) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 7010591491709087449108) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 8117504242315940200504) (lf 3227913) (lf 3227913))) (node (node (lf 999903581552459918) (lf 119857371365420) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14161600707) (lf 999902478013808700) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 1153022669743390742) (lf 1908841) (lf 1908841)) (lf 3227961))) (node (node (node (lf 1253511) (lf 3359091) (lf 1253511) (lf 1253511)) (node (lf 34637904994319) (lf 16107044908) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301381) (lf 1153040261258608652) (lf 121510062301381) (lf 121510062301381)) (node (lf 8892402629997261095088) (lf 999900278654697504) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9731956877) (lf 8926314540) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 100062403870774) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120960776290500) (lf 1153040261392826382) (lf 120960776290500) (lf 120960776290500)) (node (lf 2072701) (lf 7010609516003201613862) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 139646903238734) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 14630568026) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 1153030366190682132) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178773) (lf 1153029269363392572) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 112160789856308) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 1152999579327774732) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664621220008) (lf 1153035863883120662) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 10773132748219717271556) (lf 138549069316148) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 98531217821735768159698950) (lf 7231790286609372577804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909411) (lf 747682203089240090) (lf 909411) (lf 909411))) (node (node (lf 1384581) (lf 3539315) (lf 1384581) (lf 1384581)) (node (lf 91277957943849737030778894) (lf 138546787434540) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121509793800333) (lf 666610812324053006) (lf 121509793800333) (lf 121509793800333)) (node (lf 958563) (lf 891816085010481184) (lf 958563) (lf 958563))) (node (node (lf 14027202705) (lf 139647037456428) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957911) (lf 8855419040162426601526) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 675621310113693716) (lf 1761367) (lf 1761367)) (node (lf 114852565098911132447113276) (lf 8560136018197622521894) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1270064576834265106) (lf 14362001415) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1432213954964701238) (lf 9372026973210245202010) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 191323345494106) (lf 8191345242015231868948) (lf 191323345494106) (lf 191323345494106)) (node (lf 3326229) (lf 1153030368875036732) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 819750800901554310) (lf 14362591318) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7047159881) (lf 846753699786391564) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 7231970438291049119770) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 1080959575597367342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 693632410088325134) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389599349) (lf 936857579513495584) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013756563) (lf 425989) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 8855401027962940342330) (lf 1515577) (lf 1515577)) (node (lf 135804653084887) (lf 828743699054985236) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304358887615) (lf 1153024870511509552) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12684845205) (lf 16644087928) (lf 12684845205) (lf 12684845205)) (node (lf 105015911243935) (lf 846753702403866636) (lf 105015911243935) (lf 105015911243935)) (node (lf 1576312102422495310) (lf 882787994900365334) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3178789) (lf 1153043563148984382) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1220741) (lf 3342685) (lf 1220741) (lf 1220741)) (node (lf 11879653541) (lf 1080959575597105196) (lf 11879653541) (lf 11879653541)) (node (lf 5167996939) (lf 8191147079233580695564) (lf 5167996939) (lf 5167996939)) (node (lf 7584210991) (lf 882795691481792544) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758472331) (lf 10604306484) (lf 13758472331) (lf 13758472331)) (node (lf 3691421747) (lf 9298239972726016966702) (lf 3691421747) (lf 3691421747)) (node (lf 114912656949392) (lf 6936723447322287325198) (lf 114912656949392) (lf 114912656949392)) (node (lf 16712130743) (lf 7674638258362913259556) (lf 16712130743) (lf 16712130743))) (node (node (lf 118208171548823) (lf 1116992772206690358) (lf 118208171548823) (lf 118208171548823)) (node (lf 1531963) (lf 131955086458956) (lf 1531963) (lf 1531963)) (node (lf 66526426882121) (lf 7010510426915794632724) (lf 66526426882121) (lf 66526426882121)) (node (lf 1157564759124410608) (lf 1153049059767681072) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 122606218076311) (lf 1144046255808168048) (lf 122606218076311) (lf 122606218076311)) (node (lf 17248493745) (lf 846773493613166640) (lf 17248493745) (lf 17248493745)) (node (lf 15906414757) (lf 6936768487716607623190) (lf 15906414757) (lf 15906414757)) (node (lf 3457327) (lf 1153043563685855302) (lf 3457327) (lf 3457327)))) (node (node (node (lf 139269) (lf 3391851) (lf 139269) (lf 139269)) (node (lf 837765199679471754) (lf 1117004865827602476) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388872717) (lf 8191210129628363997196) (lf 44535388872717) (lf 44535388872717)) (node (lf 111225344864161882050265136) (lf 936845484885409824) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1187857) (lf 138549069406332) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 16643981364) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569875) (lf 8560136005003482988558) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315055288) (lf 8191345250811324891172) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5972893717) (lf 117656670355534) (lf 5972893717) (lf 5972893717)) (node (lf 9224218816401005428890) (lf 1144046255204073550) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 50033349713947) (lf 1153022669609173012) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 1153043562746331192) (lf 3195149) (lf 3195149))) (node (node (lf 19327623184) (lf 95668115243054) (lf 19327623184) (lf 19327623184)) (node (lf 1459208065542299652) (lf 936853182742134846) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 66528037642313) (lf 7969840199041750106134) (lf 66528037642313) (lf 66528037642313)) (lf 3440955)))) (node (node (node (node (lf 548871) (lf 3391821) (lf 548871) (lf 548871)) (node (lf 30239724216359) (lf 918836589168787514) (lf 30239724216359) (lf 30239724216359)) (node (lf 117661167575174) (lf 1153002877862707212) (lf 117661167575174) (lf 117661167575174)) (node (lf 109412288176133264657432618) (lf 882790193923620890) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646737) (lf 3424633) (lf 1646737) (lf 1646737)) (node (lf 105015240155279) (lf 11677368366) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707800064226900869260) (lf 8191020979543525720078) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 1044938474622779424) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 11678031918) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669463) (lf 138550679928886) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775720983) (lf 7010438369321756573716) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445872513899808129212) (lf 1153030367398641702) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12550660251) (lf 1135024762902249558) (lf 12550660251) (lf 12550660251)) (node (lf 12819325103) (lf 16912449638) (lf 12819325103) (lf 12819325103)) (node (lf 1810651) (lf 1153049057888632852) (lf 1810651) (lf 1810651)) (node (lf 3277079) (lf 8191327249606954909756) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3211609) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 1294438) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 1044912086343483404) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 7305766421785276301338) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403045515) (lf 3473791) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688721) (lf 117659421818926) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843434573) (lf 792711602964267022) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523817079) (lf 972891874627551264) (lf 8523817079) (lf 8523817079))) (node (node (lf 1243006692703223812) (lf 131950321729588) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524279119913) (lf 9298140900131284402234) (lf 66524279119913) (lf 66524279119913)) (node (lf 122609976631447) (lf 936830091722489876) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445881521099734106334) (lf 8117450194722365145136) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14832607387) (lf 16912523388) (lf 14832607387) (lf 14832607387)) (node (lf 140200551833759) (lf 140754333843470) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699612319) (lf 140747554947094) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309861) (lf 8191291225207982391364) (lf 3309861) (lf 3309861)))) (node (node (node (lf 122887) (lf 3514795) (lf 122887) (lf 122887)) (node (lf 15637815465) (lf 136347495333932) (lf 15637815465) (lf 15637815465)) (node (lf 6107521091) (lf 7674674273965792755724) (lf 6107521091) (lf 6107521091)) (node (lf 8523735119) (lf 140748494503968) (lf 8523735119) (lf 8523735119))) (node (node (lf 43433863553039) (lf 102265185689658) (lf 43433863553039) (lf 43433863553039)) (node (lf 3959840787) (lf 1080966172666970164) (lf 3959840787) (lf 3959840787)) (node (lf 1080978823225868432) (lf 7674638246268285353998) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2039929) (lf 8560118002699601379364) (lf 2039929) (lf 2039929))) (node (node (lf 6715326495144419672198) (lf 963872583899070522) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576050203) (lf 9372026965513663807564) (lf 34638576050203) (lf 34638576050203)) (node (lf 1549304248486395928) (lf 7231916391796985692180) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3260675) (lf 7969840217733447778360) (lf 3260675) (lf 3260675))) (node (node (lf 105014031999119) (lf 95668115193900) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750240546992) (lf 846777891659677752) (lf 140750240546992) (lf 140750240546992)) (node (lf 15839297700) (lf 7674638250666331865110) (lf 15839297700) (lf 15839297700)) (node (lf 3473717) (lf 1153042464845299792) (lf 3473717) (lf 3473717)))) (node (node (node (lf 335889) (lf 3539307) (lf 335889) (lf 335889)) (node (lf 33538124849165) (lf 136347495546924) (lf 33538124849165) (lf 33538124849165)) (node (lf 59929625468941) (lf 7674737324360576057356) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507057660081) (lf 140749299908640) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957263) (lf 8925904940) (lf 5435957263) (lf 5435957263)) (node (lf 1499191) (lf 138546787434548) (lf 1499191) (lf 1499191)) (node (lf 14832787653) (lf 1153029266276384782) (lf 14832787653) (lf 14832787653)) (node (lf 1040507) (lf 8560081975002093977638) (lf 1040507) (lf 1040507))) (node (node (lf 10268893333) (lf 1105998) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860085) (lf 14362132566) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825607806998102042) (lf 8560145015501272629268) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326221) (lf 7674701321951836094524) (lf 3326221) (lf 3326221))) (node (node (lf 2617548835) (lf 981880386882322478) (lf 2617548835) (lf 2617548835)) (node (lf 1614019) (lf 140751984681048) (lf 1614019) (lf 1614019)) (node (lf 16712081641) (lf 7674701301061115166742) (lf 16712081641) (lf 16712081641)) (lf 3162431)))) (node (node (node (node (lf 286739) (lf 3440975) (lf 286739) (lf 286739)) (node (lf 88859811120682653817520134) (lf 1116994972773449786) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 6789077436038792790028) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 1153011674895384602) (lf 1941675) (lf 1941675))) (node (node (lf 7379454317793767374980) (lf 3219847) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105872015) (lf 8855256906177794457646) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523139655) (lf 6124994650483552600078) (lf 44535523139655) (lf 44535523139655)) (node (lf 679987) (lf 999903577189629984) (lf 679987) (lf 679987))) (node (node (lf 3422773267) (lf 1116988374160179246) (lf 3422773267) (lf 3422773267)) (node (lf 135802505322647) (lf 9298239977124063477814) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641372183) (lf 1153003977911222292) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529086) (lf 1153043561538371622) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12550627467) (lf 1080983766396960858) (lf 12550627467) (lf 12550627467)) (node (lf 12819292319) (lf 139654083887216) (lf 12819292319) (lf 12819292319)) (node (lf 1810637) (lf 6789095455934860443670) (lf 1810637) (lf 1810637)) (node (lf 3244315) (lf 1153042463503122492) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3342681) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 17046945918) (lf 7046766629) (lf 7046766629)) (node (lf 14564335817) (lf 8191093036038052151308) (lf 14564335817) (lf 14564335817)) (node (lf 16175177933) (lf 8560226083593100328986) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624369291) (lf 9060057093) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914795094032) (lf 8855419035764380090414) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843418129) (lf 936826793187606542) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523800679) (lf 140751447654432) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253525) (lf 837769595309211702) (lf 1253525) (lf 1253525)) (node (lf 11511308765289750265880) (lf 138550948364346) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804116066455) (lf 140747420729364) (lf 135804116066455) (lf 135804116066455)) (node (lf 9408965512754617893054) (lf 1153030368069730352) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14832607373) (lf 17046683655) (lf 14832607373) (lf 14832607373)) (node (lf 12819341489) (lf 846761398985261082) (lf 12819341489) (lf 12819341489)) (node (lf 1144036915530088606) (lf 8117306065240637866006) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3260711) (lf 1153042464039993412) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1171591) (lf 3457383) (lf 1171591) (lf 1171591)) (node (lf 3959791659) (lf 12214255660) (lf 3959791659) (lf 3959791659)) (node (lf 14698504387) (lf 7010609501709550452748) (lf 14698504387) (lf 14698504387)) (node (lf 16175194287) (lf 855775192826560544) (lf 16175194287) (lf 16175194287))) (node (node (lf 9961593105863934074886) (lf 1294341) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12550824099) (lf 131948912164916) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 8191183109130111352846) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466033208) (lf 1153024869706203172) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7896026205551422750854) (lf 1080966174210916410) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178115550791936065562) (lf 1080983764853276750) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885001) (lf 8191147083631627206676) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 8191210153817619808312) (lf 3383707) (lf 3383707))) (node (node (lf 855771350710796430) (lf 112160789856300) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13356277955) (lf 936852083230507068) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 7969822184643240591382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473719) (lf 1153049062720471132) (lf 3473719) (lf 3473719)))) (node (node (node (lf 598057) (lf 3441009) (lf 598057) (lf 598057)) (node (lf 1433647) (lf 14630469676) (lf 1433647) (lf 1433647)) (node (lf 121510062301387) (lf 8191291194421656813580) (lf 121510062301387) (lf 121510062301387)) (node (lf 141303419117745) (lf 891813885987192864) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3288604689) (lf 9060335660) (lf 3288604689) (lf 3288604689)) (node (lf 31339772698647) (lf 112162400469046) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832836757) (lf 8191291195521168441358) (lf 14832836757) (lf 14832836757)) (node (lf 2089211) (lf 7674674288259443916838) (lf 2089211) (lf 2089211))) (node (node (lf 14563877013) (lf 131950455947342) (lf 14563877013) (lf 14563877013)) (node (lf 16980091067) (lf 139652339056726) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 1153029266679037972) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260687) (lf 1153025970828460092) (lf 3260687) (lf 3260687))) (node (node (lf 12013854883) (lf 1116988375703683118) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 6493893502061884063756) (lf 1630279) (lf 1630279)) (node (lf 16712016041) (lf 1153030366324899862) (lf 16712016041) (lf 16712016041)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 1135019266887614540) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973286981) (lf 1153003977374351372) (lf 5973286981) (lf 5973286981)) (node (lf 2056395) (lf 1153018271965249562) (lf 2056395) (lf 2056395))) (node (node (lf 5033271307) (lf 3441021) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959783715651750) (lf 9298077843139431333934) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232238784527) (lf 7305586271203111387150) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023603) (lf 936856480001851424) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 102263507337268) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 12482887738) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 7674539170375017906196) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304358953199) (lf 1153022671488221232) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 102815008776331) (lf 16107044869) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325151) (lf 1117024657037197414) (lf 17114325151) (lf 17114325151)) (node (lf 52232909938767) (lf 792716001010778134) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244321) (lf 1153030369009254462) (lf 3244321) (lf 3244321)))) (node (node (node (lf 172037) (lf 3473755) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 1135043456143425656) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 7010555458514021908492) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 747687700647411744) (lf 1957999) (lf 1957999))) (node (node (lf 9887797105876965343236) (lf 138547525812229) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686377) (lf 138550143057966) (lf 16174686377) (lf 16174686377)) (node (lf 12396716465226405969936) (lf 8191093037137563779086) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7986798647) (lf 140753058463776) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777027746147745798) (lf 12214255623) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16711622839) (lf 13690847308) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 7674584206371291693076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249067249) (lf 1153035865627951152) (lf 17249067249) (lf 17249067249))) (node (node (lf 120958896783500) (lf 138547525812326) (lf 120958896783500) (lf 120958896783500)) (node (lf 17248542897) (lf 17180680224) (lf 17248542897) (lf 17248542897)) (node (lf 811075) (lf 7305658333195195957270) (lf 811075) (lf 811075)) (node (lf 3522861) (lf 1153035867104346182) (lf 3522861) (lf 3522861)))) (node (node (node (lf 139271) (lf 3260777) (lf 139271) (lf 139271)) (node (lf 12550791339) (lf 112155421147180) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921869) (lf 7969840193544191967244) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722499121) (lf 828759092217905184) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 711647915559436422) (lf 10604306534) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 33538930286613) (lf 14630469684) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728659) (lf 7674692289463813898254) (lf 1728659) (lf 1728659)) (node (lf 141303956054201) (lf 8191291207615796346916) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3825410071) (lf 1144016568994218042) (lf 3825410071) (lf 3825410071)) (node (lf 105015911276699) (lf 16643981390) (lf 105015911276699) (lf 105015911276699)) (node (lf 52233044189211) (lf 7305739396888977145876) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260681) (lf 8191291218610912624696) (lf 3260681) (lf 3260681))) (node (node (lf 999903581552427150) (lf 1294380) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 945866985711370435) (lf 1044938474623098940) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 66528037642343) (lf 7010609507207108591638) (lf 66528037642343) (lf 66528037642343)) (lf 3277113))) (node (node (node (lf 1384583) (lf 3391859) (lf 1384583) (lf 1384583)) (node (lf 34637770743823) (lf 16643981356) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912724033677) (lf 8191345237617185357836) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445818464107209818288) (lf 1044936275599491104) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11879456911) (lf 9060532268) (lf 11879456911) (lf 11879456911)) (node (lf 93696104703966975552176150) (lf 1080963973643878454) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 120960776290452) (lf 1153042460416114702) (lf 120960776290452) (lf 120960776290452)) (node (lf 14020088513050675347548) (lf 7305757421183091310630) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 50031738707987) (lf 139647037456462) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576148527) (lf 131956025983066) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956382669815962) (lf 8117504222524730900500) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195157) (lf 7674737350748855124028) (lf 3195157) (lf 3195157))) (node (node (lf 29140078338083) (lf 10603839540) (lf 29140078338083) (lf 29140078338083)) (node (lf 98530627489893313900199942) (lf 5682263784414951669772) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 1153042460952985622) (lf 909421) (lf 909421)) (lf 3260741))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 548869) (lf 548869)) (node (lf 11342749859) (lf 139648580960308) (lf 11342749859) (lf 11342749859)) (node (lf 963880284776317062) (lf 7674512144379207122956) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909387) (lf 792718200034033690) (lf 909387) (lf 909387))) (node (node (lf 1646725) (lf 3252619) (lf 1646725) (lf 1646725)) (node (lf 97318524510351) (lf 1135039055815114796) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 6493920524759159963662) (lf 130305886822541) (lf 130305886822541)) (node (lf 958547) (lf 936852081955274784) (lf 958547) (lf 958547))) (node (node (lf 936845489248256140) (lf 819750798753185838) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015777091735) (lf 12214648886) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106587207) (lf 6124994653782087483412) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153060609606910172) (lf 1153024869840420902) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1270064576834265098) (lf 14362402902) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1432213954964701230) (lf 9372081016405773746266) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 191323345494092) (lf 8560280123490093989908) (lf 191323345494092) (lf 191323345494092)) (node (lf 3162391) (lf 8191291220809935880252) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3473751) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 1117010365936238678) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 882782497342226444) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 8117414153830718210074) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 1135002771931119662) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 6789095451536813932558) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121131061) (lf 972886377069330464) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161240211) (lf 1089588) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813353) (lf 9150548933142830039098) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110881943) (lf 855765297221861396) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304358756543) (lf 7674701315354766327856) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14832328853) (lf 16643981319) (lf 14832328853) (lf 14832328853)) (node (lf 140200551866527) (lf 140754333827084) (lf 140200551866527) (lf 140200551866527)) (node (lf 1576329145188302926) (lf 936831191234117654) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3195173) (lf 1153049060707205182) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1351813) (lf 3162463) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 112155286732844) (lf 12416524453) (lf 12416524453)) (node (lf 5302214723) (lf 8560081960708442816524) (lf 5302214723) (lf 5302214723)) (node (lf 8523735143) (lf 936838887815544864) (lf 8523735143) (lf 8523735143))) (node (node (lf 13758505101) (lf 100066162417718) (lf 13758505101) (lf 13758505101)) (node (lf 3959857203) (lf 12214255668) (lf 3959857203) (lf 3959857203)) (node (lf 1080978823225868432) (lf 7305658328797149446158) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114783959) (lf 8560081973902582349860) (lf 17114783959) (lf 17114783959))) (node (node (lf 100615985488019) (lf 1135007170716205110) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638710399003) (lf 136353133035596) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426882073) (lf 8560036929110215540756) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162371) (lf 7010609525898806263864) (lf 3162371) (lf 3162371))) (node (node (lf 105014032031887) (lf 1135043454599921784) (lf 105014032031887) (lf 105014032031887)) (node (lf 104466222612656) (lf 140749300326448) (lf 104466222612656) (lf 104466222612656)) (node (lf 15839592644) (lf 7010555464011580047382) (lf 15839592644) (lf 15839592644)) (node (lf 3260721) (lf 1153049061244076102) (lf 3260721) (lf 3260721)))) (node (node (node (lf 335877) (lf 3441003) (lf 335877) (lf 335877)) (node (lf 33538393350181) (lf 1135019264605519916) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132727140365) (lf 1153025967607234572) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577312605488510795824) (lf 990888681219162144) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1140973581) (lf 139648581017726) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 16912449588) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832836819) (lf 1153024868229808142) (lf 14832836819) (lf 14832836819)) (node (lf 1121531562716496056) (lf 1153043561404153892) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3825475609) (lf 119855693643854) (lf 3825475609) (lf 3825475609)) (node (lf 9224227823600260169882) (lf 119861129461846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961290) (lf 1153024868632461332) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 1153049060304551992) (lf 3244301) (lf 3244301))) (node (node (lf 158331889188880) (lf 918829992099020846) (lf 158331889188880) (lf 158331889188880)) (node (lf 13490495683) (lf 140751447810128) (lf 13490495683) (lf 13490495683)) (node (lf 66528037642281) (lf 8117414151631694954518) (lf 66528037642281) (lf 66528037642281)) (lf 3473723)))) (node (node (node (node (lf 155659) (lf 3457357) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 102265185222714) (lf 56628540203047) (lf 56628540203047)) (node (lf 117661100425350) (lf 675616912067182604) (lf 117661100425350) (lf 117661100425350)) (node (lf 1958125) (lf 936833390257373210) (lf 1958125) (lf 1958125))) (node (node (lf 1384601) (lf 3449251) (lf 1384601) (lf 1384601)) (node (lf 131403519221903) (lf 1080959575597154350) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 8559955861018387841038) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 140750105313312) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 11678048302) (lf 5570207763) (lf 5570207763)) (node (lf 105015642841255) (lf 139650191573046) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106488855) (lf 7305586274501646270484) (lf 48934106488855) (lf 48934106488855)) (node (lf 1139548160517701820) (lf 8117504232420335550502) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14698143899) (lf 1144031962022789206) (lf 14698143899) (lf 14698143899)) (node (lf 12819325087) (lf 17046683750) (lf 12819325087) (lf 12819325087)) (node (lf 139103053766861) (lf 693636808134836246) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293463) (lf 1153040264479834172) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3227993) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 16107421808) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 140746883858444) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 8560145018799807512602) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672361) (lf 963865984614711342) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434569) (lf 828740400520101902) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147495) (lf 990906273405468704) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836929063844724740) (lf 131950455947316) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279119897) (lf 12483084346) (lf 66524279119897) (lf 66524279119897)) (node (lf 118211661586583) (lf 972858889278324756) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099734106302) (lf 8560172052492199690288) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12684796045) (lf 16912539772) (lf 12684796045) (lf 12684796045)) (node (lf 140200551768223) (lf 846758100450377748) (lf 140200551768223) (lf 140200551768223)) (node (lf 140202699579551) (lf 6493992586751244533782) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162407) (lf 1153035866970128452) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (node (lf 15637881001) (lf 138546787024940) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 8191183108030599725068) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 792724797103849504) (lf 8523735087) (lf 8523735087))) (node (node (lf 9961448974183116652550) (lf 10604306510) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550856883) (lf 1135009369000722484) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 1153018271159943182) (lf 1728595) (lf 1728595)) (node (lf 66527500640313) (lf 1153022670682914852) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7895918115861830975622) (lf 12482723845) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558541550665770) (lf 14362001486) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384969) (lf 7305703368091958116372) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 1153024871048380472) (lf 3416479) (lf 3416479))) (node (node (lf 122606218043535) (lf 10603626540) (lf 122606218043535) (lf 122606218043535)) (node (lf 140750106329264) (lf 855787289937690684) (lf 140750106329264) (lf 140750106329264)) (node (lf 57731273252903) (lf 1153018271696814102) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522869) (lf 1153043564356943952) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598033) (lf 3285391) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651620) (lf 14362001452) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947140) (lf 7969885229540465754124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 141303419314385) (lf 846777889042399264) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2214731789) (lf 9060122668) (lf 2214731789) (lf 2214731789)) (node (lf 31339772796967) (lf 1135039055815114804) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832787605) (lf 7674737325460087685134) (lf 14832787605) (lf 14832787605)) (node (lf 1007707) (lf 1153018272770555942) (lf 1007707) (lf 1007707))) (node (node (lf 12416393367) (lf 8926314574) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860077) (lf 131955757547606) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610379350171) (lf 1153025968144105492) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162383) (lf 7969849227131725791292) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 11678236718) (lf 11208532131) (lf 11208532131)) (node (lf 13758963909) (lf 140754334498910) (lf 13758963909) (lf 13758963909)) (node (lf 16175145161) (lf 1153025968278323222) (lf 16175145161) (lf 16175145161)) (lf 3244351)))) (node (node (node (node (lf 548883) (lf 3457359) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 1135009371282964538) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973286983) (lf 6936651388628737638412) (lf 5973286983) (lf 5973286983)) (node (lf 2056431) (lf 7674593216869081333786) (lf 2056431) (lf 2056431))) (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 837765193437495342) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139599) (lf 6493929531958414721038) (lf 44535523139599) (lf 44535523139599)) (node (lf 111830139851395718072385586) (lf 1044939574134423584) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 1135002772669693998) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 9372026953419035902006) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907479) (lf 6493947549655459119124) (lf 65427317907479) (lf 65427317907479)) (node (lf 14093884496544902398014) (lf 1153049059096592422) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14698111115) (lf 835589) (lf 14698111115) (lf 14698111115)) (node (lf 17114325175) (lf 138555109113976) (lf 17114325175) (lf 17114325175)) (node (lf 2072797) (lf 7674539171474529533974) (lf 2072797) (lf 2072797)) (node (lf 3277083) (lf 1153043563014766652) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3359067) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 131951999451238) (lf 3825606697) (lf 3825606697)) (node (lf 15638077641) (lf 8560027917512914272268) (lf 15638077641) (lf 15638077641)) (node (lf 2072813) (lf 1153035864151556122) (lf 2072813) (lf 2072813))) (node (node (lf 7453250302387237781643) (lf 9060122629) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702697) (lf 11677777966) (lf 11879702697) (lf 11879702697)) (node (lf 12396576851988690042896) (lf 140747018076174) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800663) (lf 140751984590880) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 100064618463286) (lf 1237015) (lf 1237015)) (node (lf 11511308765289616048152) (lf 139650460008506) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571270) (lf 6493992585651732906004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249067261) (lf 8117504237917893689392) (lf 17249067261) (lf 17249067261))) (node (node (lf 103364428988556) (lf 17046757502) (lf 103364428988556) (lf 103364428988556)) (node (lf 17248542909) (lf 140747823931418) (lf 17248542909) (lf 17248542909)) (node (lf 139652943790238) (lf 8560027923010472411158) (lf 139652943790238) (lf 139652943790238)) (node (lf 3309863) (lf 7969930297422576746566) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3506535) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 963872580610506796) (lf 3959808043) (lf 3959808043)) (node (lf 14698504331) (lf 7231970430594467725324) (lf 14698504331) (lf 14698504331)) (node (lf 17114718383) (lf 936839987327189024) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938927759) (lf 1294469) (lf 96217938927759) (lf 96217938927759)) (node (lf 12550824083) (lf 138546787237940) (lf 12550824083) (lf 12550824083)) (node (lf 1761491) (lf 8560117990604973473806) (lf 1761491) (lf 1761491)) (node (lf 136905775456473) (lf 8191210142822503530532) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1253401) (lf 1116994971229945914) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 1135026961187029070) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711884953) (lf 8560081965106489327636) (lf 16711884953) (lf 16711884953)) (node (lf 3178761) (lf 1153025970560024632) (lf 3178761) (lf 3178761))) (node (node (lf 999886538786652302) (lf 10603839532) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13624713411) (lf 972880880249536572) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 8117396137233185439766) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178809) (lf 1153049062854688862) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79791760605869320014184452) (lf 3457393) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 1080983764853276716) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724082829) (lf 8560226075896518934540) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445818464107210014928) (lf 936849882931986464) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5436088337) (lf 360453) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 8855355989767643299894) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564237461) (lf 8560226076996030562318) (lf 14564237461) (lf 14564237461)) (node (lf 2056411) (lf 8560118003799113007142) (lf 2056411) (lf 2056411))) (node (node (lf 14564139161) (lf 136348502523982) (lf 14564139161) (lf 14564139161)) (node (lf 16980091067) (lf 1135024762163871830) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675162) (lf 7674737328758622568468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293455) (lf 7969876248729490063420) (lf 3293455) (lf 3293455))) (node (node (lf 12013887651) (lf 1135002774213197870) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 6936615359831718608908) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803273) (lf 8117504223624242528278) (lf 136905372803273) (lf 136905372803273)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 783718705347707014) (lf 1294414) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028805) (lf 693631310576697356) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 7010591495007622332442) (lf 1663147) (lf 1663147))) (node (node (lf 1812062219) (lf 3473789) (lf 1812062219) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 963865983540903982) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232104534087) (lf 7674521152677973508110) (lf 52232104534087) (lf 52232104534087)) (node (lf 2056371) (lf 972885277557686304) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 102263641554996) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 1080966172667134010) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110882003) (lf 8559982885914686996500) (lf 122610110882003) (lf 122610110882003)) (node (lf 141304358953183) (lf 7010609521500759752752) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 120409073901723) (lf 16107217008) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309487) (lf 1144046255204073574) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364451415) (lf 828744798566613014) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277089) (lf 1153035866567475262) (lf 3277089) (lf 3277089)))) (node (node (node (lf 303109) (lf 3490139) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 95661001654316) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 7231916387398939181068) (lf 5302231115) (lf 5302231115)) (node (lf 7584211047) (lf 792723697592205344) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000834017446539126980612) (lf 10603560965) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686353) (lf 139649654702126) (lf 16174686353) (lf 16174686353)) (node (lf 132505178579145) (lf 8560027918612425900046) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986667575) (lf 7010510435711887654948) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 12214919222) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16711622825) (lf 117661435084876) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061472918) (lf 8560027921910960783380) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249050873) (lf 1153040263674527792) (lf 17249050873) (lf 17249050873))) (node (node (lf 120958896734348) (lf 139647037456486) (lf 120958896734348) (lf 120958896734348)) (node (lf 12685090993) (lf 17181925408) (lf 12685090993) (lf 12685090993)) (node (lf 811043) (lf 7674593214670058078230) (lf 811043) (lf 811043)) (node (lf 3359023) (lf 8560262136579375169606) (lf 3359023) (lf 3359023)))) (node (node (node (lf 204807) (lf 3309929) (lf 204807) (lf 204807)) (node (lf 11745452171) (lf 963882476215304236) (lf 11745452171) (lf 11745452171)) (node (lf 51132458688581) (lf 8117414146134136815628) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129454063665) (lf 846773490995822624) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 783705509597364358) (lf 131951999639664) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638464533) (lf 1080983764853276724) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698602707) (lf 7969840194643703595022) (lf 14698602707) (lf 14698602707)) (node (lf 136904835801273) (lf 8560226089090658467876) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5972893719) (lf 13690830853) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150620029098) (lf 16912449614) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398278171) (lf 7674674278363839266836) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293449) (lf 8560226100085774745656) (lf 3293449) (lf 3293449))) (node (node (lf 158331889188880) (lf 10604036140) (lf 158331889188880) (lf 158331889188880)) (node (lf 1613893) (lf 140750105632828) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 7231970436092025864214) (lf 62129454243881) (lf 62129454243881)) (lf 3309881))) (node (node (node (lf 1646727) (lf 3424627) (lf 1646727) (lf 1646727)) (node (lf 34637770711055) (lf 16912449580) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960662733) (lf 1153042460281896972) (lf 130306960662733) (lf 130306960662733)) (node (lf 9445818464106941382832) (lf 140749836845088) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14026940559) (lf 131950321729580) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730988573316399126) (lf 117659958689846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118761350267028) (lf 1153043559927758862) (lf 118761350267028) (lf 118761350267028)) (node (lf 14020088513050675347516) (lf 7674692302657953431590) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 50031738707979) (lf 981902375437156438) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216705591) (lf 136354072559706) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810525) (lf 8191291198819703324692) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 7969885255928744820796) (lf 3227925) (lf 3227925))) (node (node (lf 29140078370853) (lf 119857371365428) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 666609712812425228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893027) (lf 8560289131788860375062) (lf 893027) (lf 893027)) (lf 3293509))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 90119) (lf 90119)) (node (lf 92370051022980) (lf 837769596852715574) (lf 92370051022980) (lf 92370051022980)) (node (lf 109964519030918) (lf 8191020978444014092300) (lf 109964519030918) (lf 109964519030918)) (node (lf 909355) (lf 828746997589868570) (lf 909355) (lf 909355))) (node (node (lf 1253521) (lf 3375481) (lf 1253521) (lf 1253521)) (node (lf 105015240155303) (lf 837765192095268910) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 6789068429939049660430) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958515) (lf 972880879511109664) (lf 958515) (lf 958515))) (node (node (lf 1204243) (lf 837765197262700590) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 131953610063926) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106587159) (lf 6493929535256949604372) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060609606910140) (lf 7674701309857208188966) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10671579283) (lf 117656670486614) (lf 10671579283) (lf 10671579283)) (node (lf 1432213954964668462) (lf 16107044966) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 14832853197) (lf 1153042460818767892) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 1153035866433257532) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 14631026778) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 891789696731185164) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 8191201130125690634266) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688749) (lf 1144009971320078382) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 1153006176531857422) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 1044943972181000224) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 1105972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 119859250413626) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441649815) (lf 882786895388737556) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310257855) (lf 1153025970023153712) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12684845197) (lf 16644104312) (lf 12684845197) (lf 12684845197)) (node (lf 105015642808479) (lf 846754801915494414) (lf 105015642808479) (lf 105015642808479)) (node (lf 140202699612375) (lf 972859988789952534) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227941) (lf 8560181070686570725444) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1613957) (lf 3277151) (lf 1613957) (lf 1613957)) (node (lf 15637749925) (lf 426028) (lf 15637749925) (lf 15637749925)) (node (lf 6107553867) (lf 1153018271025725452) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 999889283538255904) (lf 7449927759) (lf 7449927759))) (node (node (lf 918813498284261508) (lf 100066162434102) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 1135007169977434164) (lf 3959873587) (lf 3959873587)) (node (lf 131955422757008) (lf 1153012773601722382) (lf 131955422757008) (lf 131955422757008)) (node (lf 17114783927) (lf 1153018272636338212) (lf 17114783927) (lf 17114783927))) (node (node (lf 118208171532435) (lf 1144014369970962486) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638576115755) (lf 138552156323916) (lf 34638576115755) (lf 34638576115755)) (node (lf 1549287205854838808) (lf 6789194534027151147028) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3195139) (lf 7305757431078695960632) (lf 3195139) (lf 3195139))) (node (node (lf 122606218076303) (lf 1144050653854679160) (lf 122606218076303) (lf 122606218076303)) (node (lf 140750240579768) (lf 140749300523056) (lf 140750240579768) (lf 140750240579768)) (node (lf 15839592612) (lf 7231916392896497319958) (lf 15839592612) (lf 15839592612)) (node (lf 3309873) (lf 8560262142076933308496) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598021) (lf 3457387) (lf 598021) (lf 598021)) (node (lf 26941055082509) (lf 639020) (lf 26941055082509) (lf 26941055082509)) (node (lf 59929625468997) (lf 8191237151226128269324) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507191877809) (lf 999895880608120864) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731791) (lf 139648581034110) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 17046683700) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564352197) (lf 7674701296663068655630) (lf 14564352197) (lf 14564352197)) (node (lf 1153058409375531192) (lf 6789194543922755797030) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 5972959257) (lf 638981) (lf 5972959257) (lf 5972959257)) (node (lf 1548349) (lf 8855419057754612645974) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357895706) (lf 7674701299961603538964) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260685) (lf 7231979464182001549372) (lf 3260685) (lf 3260685))) (node (node (lf 158331889188880) (lf 95668115456046) (lf 158331889188880) (lf 158331889188880)) (node (lf 13758931139) (lf 140751448006736) (lf 13758931139) (lf 13758931139)) (node (lf 13282160193960348811304) (lf 8191201127926667378710) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3506491)))) (node (node (node (node (lf 286731) (lf 3490125) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 12483543098) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 6051207673089068548108) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 1044919782924877850) (lf 2056429) (lf 2056429))) (node (node (lf 1646745) (lf 3473785) (lf 1646745) (lf 1646745)) (node (lf 96218744414351) (lf 7896026214343152943150) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 1153002877996924942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 891817184522125344) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 95666572148782) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 1135007169977827382) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641470487) (lf 7674521155976508391444) (lf 52232641470487) (lf 52232641470487)) (node (lf 2089087) (lf 1153035864956862502) (lf 2089087) (lf 2089087))) (node (node (lf 12550627475) (lf 14630821978) (lf 12550627475) (lf 12550627475)) (node (lf 17114325179) (lf 136355548954736) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 6051225692985136201750) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 8191345264005464424508) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 16644292728) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 7231862344203410636812) (lf 14564270277) (lf 14564270277)) (node (lf 1974509) (lf 1153025968546758682) (lf 1974509) (lf 1974509))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672337) (lf 9298122879135705120814) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434513) (lf 846754799298019342) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147479) (lf 999913472794427424) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243022086067363844) (lf 136347495333895) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 11511025036863824265240) (lf 131953878499386) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122609976533143) (lf 999880487445200916) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099733975230) (lf 1153029268558086192) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14832279693) (lf 17046683653) (lf 14832279693) (lf 14832279693)) (node (lf 9371806279240076607646) (lf 140754333892628) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 139652943790294) (lf 6789140491931134230550) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211559) (lf 1153040265016705092) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 918834384642424876) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 8560117989505461846028) (lf 14698520779) (lf 14698520779)) (node (lf 7449731119) (lf 828753594659684384) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961593089371192508422) (lf 117658348478550) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12282388643) (lf 13690830900) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 6936804512115580141582) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466164312) (lf 8117414159328276348964) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7896026202252887867526) (lf 12483338298) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550665754) (lf 1135024762163740750) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 7674638249566820237332) (lf 16711885015) (lf 16711885015)) (node (lf 3482023) (lf 7674701319752812838968) (lf 3482023) (lf 3482023))) (node (node (lf 122608365592727) (lf 100066161770540) (lf 122608365592727) (lf 122608365592727)) (node (lf 1597507) (lf 882808887701962812) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 6936804516513626652694) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408183) (lf 1153049061915164752) (lf 3408183) (lf 3408183)))) (node (node (node (lf 335897) (lf 3375473) (lf 335897) (lf 335897)) (node (lf 90673421238059478307651596) (lf 117654589980716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827885064449117683724) (lf 1153030365653811212) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 141303419314353) (lf 855785088431357984) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3288473613) (lf 100064618266668) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930791) (lf 102266795671606) (lf 34638441930791) (lf 34638441930791)) (node (lf 14161584277) (lf 1153030365788028942) (lf 14161584277) (lf 14161584277)) (node (lf 1007675) (lf 6936804525309719674918) (lf 1007675) (lf 1007675))) (node (node (lf 14563877015) (lf 9060532302) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810925) (lf 136353804124246) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610245066907) (lf 7305793440084505690132) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 8117423179721670639676) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 95668115652654) (lf 11476967587) (lf 11476967587)) (node (lf 1646789) (lf 140754334580840) (lf 1646789) (lf 1646789)) (node (lf 16175145129) (lf 1153029266813255702) (lf 16175145129) (lf 16175145129)) (lf 3277119)))) (node (node (node (node (lf 548899) (lf 3490127) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 13691502668) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047028807) (lf 7674521151578461880332) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 1153012774407028762) (lf 1958091) (lf 1958091))) (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 131404458745999) (lf 102266258800686) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232238784583) (lf 6789077437138304417806) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056439) (lf 140750239547424) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 1144009971924451374) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 112162668904506) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 6789095454835348815892) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544365527102) (lf 7674674293757002055728) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14698373275) (lf 835591) (lf 14698373275) (lf 14698373275)) (node (lf 12819226783) (lf 139654620758136) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 1153006177068728342) (lf 16980353229) (lf 16980353229)) (node (lf 3178785) (lf 1153049060572987452) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 136350046027878) (lf 7046832169) (lf 7046832169)) (node (lf 15638143177) (lf 1153011673955860492) (lf 15638143177) (lf 15638143177)) (node (lf 1941709) (lf 1153042461221421082) (lf 1941709) (lf 1941709))) (node (node (lf 1155085) (lf 102263641554949) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 131953073193006) (lf 11879702673) (lf 11879702673)) (node (lf 101553901283135817486237712) (lf 6789140487533087719438) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800631) (lf 140752253059104) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832446984211) (lf 12214255621) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416639145) (lf 9298239979323086733370) (lf 12416639145) (lf 12416639145)) (node (lf 8191327264458147414166) (lf 6789140490831622602772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304358969585) (lf 8191291214212866113584) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 120956615032972) (lf 131950455947366) (lf 120956615032972) (lf 120956615032972)) (node (lf 12819308721) (lf 140754333941786) (lf 12819308721) (lf 12819308721)) (node (lf 139652943757470) (lf 1153011674626949142) (lf 139652943757470) (lf 139652943757470)) (node (lf 3326247) (lf 8191291226307494019142) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1368199) (lf 3211625) (lf 1368199) (lf 1368199)) (node (lf 3959775243) (lf 12482723884) (lf 3959775243) (lf 3959775243)) (node (lf 981896882577490058) (lf 7305757406889440149516) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1974385) (lf 1044926379994693664) (lf 1974385) (lf 1974385))) (node (node (lf 96217938911371) (lf 1294343) (lf 96217938911371) (lf 96217938911371)) (node (lf 837769598262853778) (lf 14362001460) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794259) (lf 1153022669206519822) (lf 1794259) (lf 1794259)) (node (lf 136905775456441) (lf 8560181053094384680996) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1677910037) (lf 1135009369605242938) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559987) (lf 835662) (lf 105016045559987) (lf 105016045559987)) (node (lf 1117012018962432152) (lf 1153018271562596372) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3211529) (lf 1153030368606601272) (lf 3211529) (lf 3211529))) (node (node (lf 999903581552459926) (lf 117658348077100) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13624729795) (lf 990895278759051324) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 8560117995003019984918) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211577))) (node (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 835628) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 1153035863212032012) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445818464107210014896) (lf 972878680487821344) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5436219409) (lf 1089580) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855654) (lf 12214452278) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832672917) (lf 1153035863346249742) (lf 14832672917) (lf 14832672917)) (node (lf 2056379) (lf 1153022670817132582) (lf 2056379) (lf 2056379))) (node (node (lf 972878684850667668) (lf 138547525812302) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2072765) (lf 9372026971011221946454) (lf 2072765) (lf 2072765)) (node (lf 9224371956933029609626) (lf 8560181044298291658772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326223) (lf 8191237177614407335996) (lf 3326223) (lf 3326223))) (node (node (lf 801734203301724323) (lf 102265185058868) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 56630151028807) (lf 7674485122781442850828) (lf 56630151028807) (lf 56630151028807)) (node (lf 136905372803241) (lf 8560226081394077073430) (lf 136905372803241) (lf 136905372803241)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 1335429) (lf 1335429)) (node (lf 819747502366670982) (lf 136350046027854) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5973352521) (lf 1153006176397639692) (lf 5973352521) (lf 5973352521)) (node (lf 1126030764565676202) (lf 1153022670011826202) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 2885804043) (lf 3506557) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959783715651726) (lf 11677581358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 43435743043599) (lf 8559964868217642598414) (lf 43435743043599) (lf 43435743043599)) (node (lf 1728691) (lf 1044942872669356064) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 9060335668) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1135009369000886330) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 1153006176934510612) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304358953151) (lf 7674692308155511570480) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8043618172539877081226) (lf 16107233392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309471) (lf 9372063014101892137072) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364451407) (lf 846759197344530454) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293473) (lf 1153040264614051902) (lf 3293473) (lf 3293473)))) (node (node (node (lf 565253) (lf 3195229) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 963865983540641836) (lf 12416524455) (lf 12416524455)) (node (lf 5167996995) (lf 7674638245168773726220) (lf 5167996995) (lf 5167996995)) (node (lf 8523751535) (lf 828752495148040224) (lf 8523751535) (lf 8523751535))) (node (node (lf 9887797121270329483268) (lf 95668115906606) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1080961229026295952) (lf 1080959575597563950) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178579089) (lf 1153011674090078222) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114800375) (lf 1153012775078117412) (lf 17114800375) (lf 17114800375))) (node (node (lf 10256777044238889312262) (lf 100064618659894) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16711622809) (lf 119860458373196) (lf 16711622809) (lf 16711622809)) (node (lf 9076798001593970114710) (lf 1153011674492731412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050865) (lf 1153042462697816112) (lf 17249050865) (lf 17249050865))) (node (node (lf 87421577519247) (lf 1135039056419192944) (lf 87421577519247) (lf 87421577519247)) (node (lf 17248526521) (lf 846766896543399972) (lf 17248526521) (lf 17248526521)) (node (lf 15906709701) (lf 1153012774138593302) (lf 15906709701) (lf 15906709701)) (node (lf 3408175) (lf 1153040265150922822) (lf 3408175) (lf 3408175)))) (node (node (node (lf 335879) (lf 3342697) (lf 335879) (lf 335879)) (node (lf 12550758563) (lf 13690830892) (lf 12550758563) (lf 12550758563)) (node (lf 51132458688525) (lf 8191201122429109239820) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577312605488510992464) (lf 855780690384781344) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 783713206245908614) (lf 136350046150776) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64325255864357) (lf 835636) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134467) (lf 8117414147233648443406) (lf 14430134467) (lf 14430134467)) (node (lf 1153058410315186392) (lf 1153035864822644772) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2214797333) (lf 13691297868) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029082) (lf 17046683726) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398212635) (lf 7969822183543728963604) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326217) (lf 1153035866164822072) (lf 3326217) (lf 3326217))) (node (node (lf 158331889188880) (lf 131951999451180) (lf 158331889188880) (lf 158331889188880)) (node (lf 11953832472922519257092) (lf 140750105829436) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755017) (lf 7305757412386998288406) (lf 66527500755017) (lf 66527500755017)) (lf 3359035))) (node (node (node (lf 1187973) (lf 3473779) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 17046683692) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510062301325) (lf 1153043559793541132) (lf 121510062301325) (lf 121510062301325)) (node (lf 9445818463007429755056) (lf 855787287454646304) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11879456909) (lf 131950455947308) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091763) (lf 963870382661222454) (lf 105015777091763) (lf 105015777091763)) (node (lf 120960373522580) (lf 1153049057485979662) (lf 120960373522580) (lf 120960373522580)) (node (lf 14020088513050675216444) (lf 7969840207837843128358) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1270046982567772170) (lf 14362001413) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 69823216705583) (lf 138553095848026) (lf 69823216705583) (lf 69823216705583)) (node (lf 68725718605901) (lf 8560226080294565445652) (lf 68725718605901) (lf 68725718605901)) (node (lf 3277077) (lf 8117459208518689669180) (lf 3277077) (lf 3277077))) (node (node (lf 88253503491431971867082756) (lf 1294388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 6051198665889813790732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1007725) (lf 1153043560464629782) (lf 1007725) (lf 1007725)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p32612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22443b680cea1ff1e740f250fd8c8a174a3acc8850eb201d23d0c82103be1fc43d050fb82da024a87cc5210a4e076a87bc8290f0b22443c2487b913221ec34a48ed86d60db4476475b8eb601d287ac1df21ab43543c450f390561dee449877aa1e315fc5a450ef86d6295a876c41b0a9543ae5b48756a1d31e6c0f350e7821204ea871cbed0de6438c872d0e516be166c5b950e58b3a167c5a650e38dea1bcc870cb8121bf2d442d08b64a1bb05bc0a5504383ba1d8e8218762958f0b141638ac68fa322343e8487d911a21f434a482d910a20b286dc79721b322443b650d783be20b486ac8850f35209635c8519104a174a5b4c8930ec52d3e5b4859d169d2da65b485a116a923ae1b6836b11d5185686b86970c2a43542f586770cea171437085c70492040c0238093004e092410350d78d2e18542fa867508661b7a86ac5eb0d2e1b7c0ba86e0a1a71d8c44987868f8f01343c3813a8f3f1f1c0f388490f3d1f2e42987ca8eb71d6c095886d0efd413603a904d105d4346416888510391e9e44287a6a19f03f404950cd82ea024a865c2b907952d3e2cf8b4ea1930af415d8092a18f194c14f50c58de2165438650c387b20f4c27c4fef8de23fba850d0a10e59208e446882290c71904255860b10c6128a860c84b102d42fe0ba824920b3040c04947e98fe61fa2429c87710a5415630590590fc9228e377837d20a91c4e45187df0dd61c4c346834ca17b402c44a50bb8c1e18341d58fd6a02f1cd480b505b8b72416a85cc371212942de35986450e2142d61fc85d2a1670b4c27c83e7006d42c607d80daa15f18c439f8706a0fb10c40494fdf889e135c2c385789fbb1bdc7ee83631fbe0b4c16a907ca15b1e5c3c8c8910f2142ae0ef841521531e74853d04d00e93f7637b861d04be09847ee50a58f361f6644287d8873f0dc41cf50a3848e17e282bc2cd20ad218e431889910211f7642487dca1431a6c1ae509f8c7e1c4284ec6530cf5219e433860aa137194439550998ca60a6a83dc6c50e55225e37b869f05a60b5483d857a8e9b1d3444b509789561992834c6ed088218a483447538ea6225437e50958dee096c1c58360a127096c30f509187e2121a1cfc18b073d423e34f84fa906b229441a47178dd61c5a80bc3750dee405a846c64b0e2d422e3288730a1131adc38a508786460a941e2439f8dee0b341cf835ea10b136426d8036a1071bdc1d287328a7b1b240a483208a6f14f434c8536a103193437586b707021c4a83fc6eb0d66191438945d78b72175a800c3a90e592186120823b0b8d20f63a988610c151d463058895114a2182342c7511079131e2cf86eb098e1bec44a8753106a228c80044c78b3e111c32586eb0d021a1438884c70ac920de44c8836a0fb115483dc453006d41e6228844d006d131e2638836a0ef417c454507589ba16a42bd50738d6a16843885071913a203643b880ca0df1984836c897113221c2835cfe310dd1ef6313905d0cc21ef4452886ea0d3229c3a6883711461d4c44a857f0df61a142b250678c7e419637587128fc318d42e347bf8d92052418d474fa09e228a141c5b90c16218c3a687bf109e229c14185d709421c6224fc5b90fc21f943a6874f0f7e213c43382830bae127c3055063859a0dc482b50618f82417e4468850a0bb0944153827e9fd33fa4305505b87f2175a412c85310ee209282cc87710cd415e30c861507120d7282ac2c70699414e26e86c90b52052429f47118dd61c42828c835209f229444a47c390ee1f0a372c6c306761b92826c86d0eb5412e16886a102420c6a824c3d3080d411e02380a908ee031a822c77b2087224c3cc418589ba15d20c1c185001a060a820c0ed03b9046e08d81190d4140fe34d869f0a6940ee28e85230d413a9681d8ea508263aaa81ed03d1cb608e4734503d846a08dc73d503b882a107c7515039808605c40495037885640aa1ebc05907ad40d61b68feca06740cc74f84191d613a6674c841308223a6a74ccea308323a621ebc3d7080940ce210841d1d353f667ec840b084a109c2435031845208dc72b502b80ae40aa817c237046638f2816c057047e024a815c21f006a1022814c4270991409e02c842b0125409675d865d1d651e9644987a4a043015c81050238476015c0f6821e850f0a1c80f5021843e007c049501f80ae08f411048019122200280ec6f30d7e406e32a83990e59406637890178c6a1c1a80ac33d067e024a809c435012540462fe86010d2a0d34807c87d111a1f8a407c80f0c161d44434500d89ba1bd42bd8453080d402e45287de9fb71bac16386b706aa3fdc38944c78e9a229a260c4c10116131a7b3cfdb0af5314e7b38c5308c63daa1a8c6eb06fe193412a87171fee0d42804c789110a1dc2803c6c90d41401637a844f0af1400e0a481d6a0031bac32584470e221a2c2b24fff8de218e43864ffd885e1b7a7fdc3f10b953fe6353862b06de1bf27f9c6eb1ff13fb63758ff30ea622547f687e10e9a229c7fcc7150e2e1a042fd86fc9fdb0d3c3438fec9fef229c7fac8990fc13fce37587df11460d3c34687149fe30b141a64fef8b2a1c127f6c3510c021bf27f5c4310bf13fa644c88629fcf1a8c31486fc9fcb0b1c1a94fe3914a228a7f0c75111593f7e2bc869f06c53f762bc8fdb89c2138c01b4fd987ae10327ebc6c70e65) (ReplayFast.packedGroup 6 0x46160f88206a307065c1b88fdca303161c26b915522820fc421b855702e613fa1a7c6fd217a0d3a8bfc4d509f145f6759917b9d52126465a5179906e15928bbc3df0ffe01d28bac6350e0945ce42688869ffb17c47fe43ed8c6e0fb42e2517190f6229a8b7c68510d545b631a85c4a2d702ac06c51698aa61b8a8b3c74d1111459612685f8a2c718641b05161853e0a8412c821e8a3314644118838a2bf096c1ae515da2ae159a8adc0ab01c1456630685c49d6b3aec75a86cd1cf93f967f28fd4a2af4144381488b847208ac445515589ae161c1f884f8a2a71d1c3b750918c6e42428a8c0ab01b5453e32a872b8d7e1caa15bc2b7056a024a8a6c6351fdd452e2c3914989ae15ca8a3c399228b195439851438c521bea8a0c63707e2171288ac6c51ffd444e351910d8c5215fc85990510df543f62cb86390e15439e2908556a16b18e42cb8704a167133c2bf90a188821592844c4470ac9417608e814a86ab09541aa50118486081a806c24b0bf1204e40988230a31400607d80de9fe309444334fe59ec61b347e84fe187a610127edcfe9109d0a0e32782829fb30b54859449f8c9e127a7b3c0392229218e21e88629c8f0b4472348258b7220923dec2a70f7939e637a8f668bff17fc80848a58d7242d244cc6f32141224e02c8fd891230164806488d86fa3f6a445c5b91fc1221637a8e7891071bcc80048818dde3fc243fc04d21cd21e62dc90fc90ef1bcc88648758c864172436c6eb2111219621984c28ba716e42e94201807a0802101c03d040507fe01e81fe87bf00fc1ef43e1807e0f8205ec039017902e601c80b8817700e405d40bf807202fa09ec04d027904ee026813a827f013409f4139809a04e2096c03b0259033602580cc81a3012c06840cf8096033a069c04b01a5084602782108427013c109420f809e083a10ac04f042904be01d812e87c700fc1f1412b807604aa42dc6ef1fc90ff602883fc87ff01441ff43fb80a20fea201c0510805100602884008e2b1bac38a45d58b721752405c899101521664528864909b2294426401990da00623fdc86d0ff51ece43687b28f5321b43d4476790da1d9a425c86d10b51f1643687c48ee721b43b9481f90da207a402c86d10091d2644287488ff3221442c47f3910a1fe23d8c8850f611e2644287888efb22143be47cd8fe61f323ddc7f30f75209e425882690cf21dc433485f90ee21d2421c88d11151f2644687c88fe31fc442147ff8fe21ffa42ec7f110bd20ce3f8883290431fc441048098fe22022424c84910b91ed642487b48f5721243d5474791261d1a41fc893107d1fde44987f68e8b22443a24845912221123f5c8910fd51eb644887ac8d2b220c34a486b91021a52434c87f0d29219643c86948c1721ac305475f90d2182a3aec8650c1501d63af80748eaf1d7403a47558eae01d23a5c75500e900663a580188e931d2400c47478e8e0062846c6eb21190d36377834c86ab1bbc1aa434f8dde0d3a1a9c6ef06a51bee37486fa8e071ba438147018dd21c027f3c6e91fcd1c6637587188acf1bb42b3456b8dda15aa2b2c6ed0ac915a63768568a1bb015486e504f8de6413a858c6f3222542be02990b0a1171bcc845509b8de242ba83dc6f3213541d6379907aa093016482450738c9641ca81bc6f520e9061637a8184a037090481b4fff8de6406a10dc0570435087602b821c843f015c10f422380ae088a206c0590819101e02c8406880b0164202440b80b2102a397c6f30e5d1cb6379872c8e631bcc398472b8de61caa399c6f30e653f5e3798fd68443015c11045778dea15da2bac6f50ae90d9637b83648af71bd42bd45738dea15ca2bcc6f50af116362c68ffe8e131bc438440dd80a60372070c05301c1053602a814c829f01540a7415380aa054a0a8c05502a1037e02980de81b3014c06c40db80a6036a063c041018d052e02a814a840f0114103435d8dee0d721afc6f706bd0d8637b836086c71bdc1b14ff98dd23fe2386c6f10e191c2e378870a8e0f1bc438347058de21c12899c05322652cae3748b2a970b1ba45c24fdf8dea3f7a881c62f2205407639c901ca27f1f74199513d84d2099461b513b87f23f123a2c745003102be057861ea2733c5432e8f0ea26f3d0c79e86cd1e35102620483d90d4144d60de81b9014a031a7f0c6450ba9205e7f08816a26703f405780da96571bb43778b2aa26317ac36f4b858dda1bac5c2512f80b214da896c5550dc52dd635986b516e944ae5ae85a116e13ff67fe85c4a2531b042a786e2a24f2d742cf8b7ea24b10a421783da9d1f05bc0b686e29cf3135c3504e47a24600c408e821d064134be7238d2f05ba39e2694cd2b190612646944cb19d1e32c424c8e90a247015402b8320a243154c36f47538dd21d4a88fc391079544762dc86490d764472888c6c32221447610685d48e271ba438946fd8dd21bf2827c6bf22251ee643b87b88dff1ba437f4ff184aa3fc2389c6fd209e1c4a40ac87710291f7e2ce87108ea71d4c3ef511b85ae1a8288cc6ef04aa0dec1a651178f861f92807d00f0d2943ae8758074a22b01d487580bea2271944396511186760e4c18c510f86760e4c1e5510d8b5a426a885c4d70b1613fa884c653057219da883c33b0d861b82428c851111a204a882c2cd0631440e2f585c4a203153c29a476d8096)) (q (ReplayFast.packedGroup 6 0x43c87a8138a1e7058c09590f30a8d14ae295812102994bee08e90dca5f3102c206808b005e037297bc22703d6080a97ac24d048a171a979c4d50a9e13f2978c1572419001640290a7000a0fea977c0ad050a0372976c1df208a04aa809c10320254bae144821d005a0372974c03f0836429a973c09d01994b9616d816102594b8e0ab92e1821204e28f3c2e123cd4b7e3bf812aa5bb03b404c80b8a5b7028c06e52d98f1604ea96bc8670fca0d4a87bc13b21ee151a96ac0ed0132410c05c52d382b204ea968cb6901714b3e2d68433248a1322966c42d020211ec26552cb8202130a964c5a11439437e38790e521bd4b1e21a8671258b040c26452c3832a064401b52c18c7e1aac83252bf8b3a2c8202dc04d00b63282826d04d0a8d2eae3068613053d14ce402882e80c307cc16b405b809e331c0288cef00aa2eac02d8315062214cc0288cef23d2013c6638bab0812024421592bb0b91016e0278cc700a233bc5d5805b043e00c40f9853300c2053a95ec2dd191d24be0b78527029d016e0278cc7204632fc0288cef0122023402d8cf90a4e1014019814e80b7013c663823f19ae090467f808d0a821b34373892f05ba323c08a805b19691fee3fd882e8a6714b429986a0a4330e5c1e5502b83ca1e643bd812c80c3023c046840520560f6402ec3152431016e0288cef00b60174030814f0a06149c0ee8cf90f3620b42a352bb83da081a95cc2d304be0d7295bc5cb048e171273cc19d112e067473c8364912f1a7c44b4e798c3a097c1308e78a56b133c2b552b3a02a024c2fb86e6a5631adc8325281a502221a957c44f0ae5455e0e485b4a16742cc2bf9156a55b18ac955d1870e2119fe1b9909a8cfb19fc306867c914b16e445250518df6414484452a98e721cb2953c6c7239d4a962e986cf07e6150429a52a38062086a950c5a70e654a7e0b68150a53b213444a529b913a217c32f48978af6115444b47df8d6a1f7a94cc74d0df94a5e36191cf8dee473a94ac7e9115e4192949d0650c0e0d32948c65120e921a64338868902b0fe483985a111562054251482587f22092947c25306994a361f89102a51707b410d51f9a3f222a2944c59307e2450428084ff086e4a1e26a8556a50b3f8c83252838c6e121c24785c5020217cc2f88092a5033f8c388527f8d4e0dac37e506ba0d61c4293ec3f109fd49ee26e9196a4f305341d5814e8dab1b54350527784fa083a93ac0e703b949ce0a792718242047c350526f802a003424c80cf07f649b64048776a4d705bc293814ca4d3042409644918c1a185c24544898922184424447a181ea1e8425a436385a6097c1b15267825a499619787dd0f01498e20883d1025648d41ef5261805a031a92fc0f521d149760b6823f06120d0292dc7850271496601c80f10e95495e12681750dba489292ac07300de01ac929d0d70a8d488e404878e8f47488c3d1525187be1ffc3b5524f8bf249360468556a497139435052499e66128466652478206132a922c0870aad490e08084c8a48304e4009820ea47f1afc370523d89ae162c0c68574a47710ac205514b889e452a91cc69909f51cc632a83ad0e6148de3068617091948d63ff87829fab19747ea52338122022426452318dba17e2837c62320dd48be20b8758a45b11d4240861e863f08c401e804d02b6429a18bc31f0d360c5a915c4e70d4148a615389daa44f214c4345225859e0d02911c7ad042147ee07c91faa443048c350521f806610123b4c109025507fe038806d00e607fc3d587810ed204b400680b8a42f01c4036800f0026485a90ec5271fc1486e18583030d41486618886a0a42f02e43b3812aa42b042c09548478ee6211a909c52f0809482e16e920aa4231e1c3bd812aa41f003405d520d821204ac3bc878510fd482e0388073040604bc904c7ab0f01481604b9204a40f2da43b75205819e48143b74793821e060409d87890f2548165b480baa407028c07c80daa4031a2434891ffa0ca47f67fb834ca0df41bc37d507d808e41f28fdc0a3018d47e642186d0a3ef17ec832468d8d1a0d328fac10f027147ce07480e71cc547c604e80cea3df03d40758caa9a7300ec01f803d1a7147b61828150a0ff1acc83f907710f147ae34f8538a3d310947f051e783d607fa8f2c59309f5478e37b82cd200d4786096877b0f0d477e3268718a3bb1f2417251db8466429a8ecc6a30dfd0e26166838906bd475e1c7837106be0d8434d86190e59475616683a106bd1d9e3b3877ea3a704740a651d185860be28e7c2cd0d414736166838906b9472e161887ca3930e2419d8371078d471e1b5888091071b1c32a8882a38b1ab443e51c3859e08728e0c33b0dc546fe223864f094946c6353862b236146f62ec911ca37718a45a151b98e7246de35f872ea33719548cd4b9b8d761ac45cd4b9f8d6e1ac45cf51a7858e469a8abc62922ad46d60b5814aa36741dc88e51b186de1c0a8d7c5b90d7621f27f8c64f1fe146b61308360a357216444a51a981ea42a685481dca34f0b0c56551a582de05428d1c23f044146861068ef8a33f135427d519d8d8a1cca8b1d1630e65466e1cc8732a333094c1628352a32f113c2c78578a32b094c1a95193914e1d3437d45978b2e1c328c8c25f04c242128c7c38b22bd46362ec86dea3171504367518989ae13e28c3c74f0df9) (ReplayFast.packedGroup 6 0x19541d48fd688b7116c33254338066067aa18c125033d50be0628488a3971ac48e5542d81fe031aa15c62d10cd115e08e938887ab0f5422b50978c82425aa14c5db0cc1509e23b84850c3d50963068617090d508e3218660a2bf06f407f9134873b0e748af542180ea208425a541f8bb250760fc85c6a83708fc10e484d909a21baa0cc16f0299505e02a805303b5505614d90af0545504e81f90dd0a7d50462fc85c6a81f4adc2fc85c4a81b0e8c048843128192186430821ca81b081c2e3540b83160d82a04c18b06bd501e43085c71fd6172a435c6bd0b720fe4993886b05ea5016413851a8747172c95b820686cb096c1d18364a2f31f7c267859d22f2229a3e9c255058e083417b827f0f861f4aa01c16d0299500608a814ca7ff096410c81f689c7138496185750aee138c9fec455006d138627084530ae54b5e37792d6a7bf225430393dea2bb11042bf915ca7f706342bd53f98f7622828c3d18720c94fde93f90bd238d4fd61cb83c8a51f0b141b4928e8f2b00643ca8180a7e70c9c35886d085071bac14153d184964f42993c5b9264d4c760af931ca5671d049594fd98d3e3f628c9c62323254f8631193e08ff7106c3fd53f182ce494a992c411264900160288004a7df057c976526782c2499a204c0590811218e3128862a52b1adc94a53cb82d24f2a9ddc42327754ede07293b6a69f03b49a75357821e4d5a2d2c09d0b494e563559394a66b03b499a53ed82b2077a95fd2bf164d49be075926ea7d7059493a48158c962052927c437249d4fa621684c2a403180c90047bd8c861ef29f1c2c727c54ac631f92b0a7b305bc9ec53b982c24ee2983c161260d4de60759378a62f03ac98b531b81d64c6a985c15d2615479e11391e6a5d703ec97553e782be04aa902c0e5240948c61269230a3831b0c8e053db82de4f6a9b4c24d26d14b6e120821e914b191c4525213884e484a8f9c0eb23e547be07b91eea3db05b48f6488b8d66222a8ddc623237521fe0ab887e90f31acc43c48778d8a21da945c23b2515016e025805a8c7303e496d45978c72165a30ac60f0c294f962129048a52b0df494a88a2a7c7094c1be834ca327464c95853e1a30e4ac283dc6bf20f54f7e805834c8bf717ec30091fea7bb062c84a50cd849243329edc529029d4f66184851f029d4f5e20f80f70e954f563fb8856a7a7109c20553d1a19217e2277c4ef0d414f3e0df9150a79b14249e685338a66151a9e6c509092e0fea9e5c6cd06654f26026815d0eb14f1e11693c583d60802977c0fb01ba4bbc05740d1802203429e1c25d052a02ba9e0c0fd277f071c8a853bd8216058c09553bb847205a43ac400b807e1fcc3ac800b07bd485e07d916a83ff485c0ff53b985ba04ba3b6c797001a1db29dbc46924094ed613b92e6a7671164261532380e201b4991522181fa0372809c101244102ce1259012816302cc058861ea76311e40de53af81fa130a9d6c6330c3d11b631484410afe11b29d5c41908c21fee3fd83dea7531b14858507b8e6e41ea9d3c655075a1cb29d2c43d08d94e8e34c86e2a743109c2035245801a04e2150c08b24890a66150861905314e7e2dc863d10794e7650e85ad16991c3631a870c915f22bc38b515f859a457a9cdc52b261a15e29ccc4dd0b4e15ca9cbc62324fd4e5635192aaa727095444653918b561cba908c10924214e3e20c83d1092e0c1a9c6c1570ed14e2e39d90b0a71305b4182814a8a9320bc2a4538796d24d7a9c2c62f0b8d488623d80c6824b0494910538388ca4e0604b93809ff718dc7fd538181ca02ea9adc3d126b54dfe24b935aa6fb00fc20c90a6a087410c05d537b8852024a9bcc09d262d4dde01c80f5265305649945375839a480a9b9c80900e94dc620e90a8a6df195c260536b80664daa9b6c0fd01b51f763ee8334a6d7149c20247fb8ff6151a9b4c1750dba0d02987c3ff261e0f829b3c42b080d4d962138404a6c710ac202484788f6130a2d2c0eb0936156c06788470b494d86078846301754d7e04c80baa6bb057c99e531188c24c429adc41307f54d662ad8a26a6af05649aad0f502754d4e1268092a6a3162c970c4d70af148460ab921125c14d3e24d9204a69b025c07280cea69717ac3178676a693162c2d85347a4e20532852c1dd214a0cca9a2c77b267d4d0e18783130d41413e39b904ea68310a4202533f8f32079a99ec10925d94cee23083dea3a706fc8e943078a260fea17fc30705fe1a8299acb690fee4cd299cc6c70e5d239e26b857491cb239c4728092a66f486c0a7533588d20f7c00880baa45f01449175333803a0094049533183e20b5a00dc01b0046024a997c413092e12d298fc1c3263d4cb600a800d08d2494405d532b88d202ea994c04d21514c9e43d884f0bad4c9602883d122ed4c8e0398267242e08043d387a90eca1dfc05c800d02554c860af92148153029c054861ea63f14948e9531d8076079c3cc879b0ef61d64004812aa637126c067531984fa033295dc23b25754c5e24c80ce8eb700ec3ad51d382de474a98ac4d50a7d4c4e21984caa62310441e883fb07be4c3e3fb8802851b1a8c37e4285850a0a3430f530d8386474a985c50d02754c2608084750152031a983c10b05ba04b2982c08d011e17e2981c16f0a4a0532980c7dd065d4bfe01e815d009a108c8ed52fd82b2))) (q (q (ReplayFast.packedGroup 6 0x4462aaec16d2ab7053c01580dca9f719441cc82b922124274a7d8435275d55661cd85ab2115520639d908aa8bb03cca2e46358c6a5202407c43d101d555e85e9118aaab1bcc36286a10a7e40fcaa9c16f24e2052aaa8c6c50736524288cc2c72231425e12a834c8a6f189484b44df8a6e109c26f554f8b2252eaaa6c63f0cbd552e07690a8aa93189453255478c9650aa5aac43d16a9462e8a083f10bb2462c27c55418b16239a87bc39707891e8e0ae90f685f30be43d1836b2a82291aaa2c18d037154d697a834085f30be4a9a8a7caa871a8409282d6aa6b0be41be86b116ba192c83288a71fea54d2aa0c36d0f450be617c953caa7f185c247553d8c6a43129f9c6a527e5158e34785632a771bbc129862710cd0b2e26682ca8b1316243845539aa6a29f2a9bc42f09fd54d69478ae4aa6705e40ea55318b1652ea56ac4230eb10be61b387a305f20ddc1b38a4d04a62b5494a46058c0a15aa3d1c6b10d46546a17cc6a505f11a562ed88a48c1307ac3d1820285f30d9c358837d058e182434a88430fa21f2419393f305ca1b4c17c81090846141c8794ad58c962b52a95c2532a5554be32585a10e312a963268aa4aa5b0e5c0eb551b858e0df42fd86fd2a365472a95c63f252954a6044808706812a963258aa4a44f16e4913911caa4f0c8c1e653f585724fd2a92c1d503ae0e5c31c53938c9a4e4aa91c18901ae07620a3c187028e075aa90c0c308a21232843c63d210d54060439500aa3f05ac0a751d1864e4742a8ec5fb230d546e44a86072016228a3dec5db041a1ef2a7cc5db145548063cb806897772eec1a651f7a9f222aa5ddd0bd0e0507860f08bba8bfb47dc2fe860324021bea9f0c63f27c1546652b8ff91591420e1b086192105545e31186faaa2b0dbc4ff548f832e523aa89c2492071544604382beaa1f18fca86c64b16b1542e02a805303a547768ee889aaa131cd438441e182f605f40f0470b8b221c2aa83c2532529541610687e30fa20bdaa81c8a90e3154060a194a48e170ddc38554ff89562c6a0f1c5a11635078600c879d00d3078403481e290d7191c43554fd912a3f8c8398af6a9f70a641209160a81705b40a751938c7e464a1bac375281553e63778253285710f4a1554f784820882a7ac20d28bd0d3e0bc834ea3ef1ba443d887d114e226c8fb4e798b5639e2a79c5db0ba553c6355909ea9df18fc3ef54ed86460f2a84ec2b9213953ae16286ab23ff0dfc326825523fd53a62cf8b3aa9cf189c3128a5ea9cb1bac2dc864510d11c2e318873f0e154a8695086172731538e3cb81e4a9c3193c21e883ca8d7111ca3552af8d8e43562d8872e90f30ae414c449d859a0dc48c74449a1aa04fa222c58f255d0d1e31785c4859716642bd42c98c8a16e41bf8853068e0b2c16488670892111424e87470bae21e43d7822d041d537e10c8318a9bb192ca6dc62b272947de8fb86faa9b304d40e954d78c7207621f4c3e907b54ff627093fd0ae553563a68ff8a9a7065422a857aa9a316649ca54438b72510aa04c3712811175e32285d6a99f167451154cd832e0dc41c454cb84aa0d4a843c5db28aa421c33051ab858a46ac93f54c9837206f4052819ea823081ca069410a5d708f497554c7a81a520404954c5847a0afaa61c6c7072a4e2aa60cb4716ba12ac5c854b9a9722b3aa5fc6c909ba05242d48538a97b07c4350543f859e50faa5dc18d296952369cc8617291952e657084ab15a152de36286a0a96b16a40c254b38b72191c3a854b18ae606ac2bd54af89562d32a56c65525431b14950540182d65002a55c64d230d52a644f9142a94f18a49fb54a1841a175a304c6eb0c114b269648a22a5271934a5052858c7e188c8c35201a50a225234ac7e324011826304869510fa1fa4900c8a9252518263049200a94b076c0eb94a381560372a50c64b153d527e0d581a7091952762238ff0a93728cc513859f1439424e3299092817b025c07280bca933061c09344df8a7214dc26f8406a92f1bcc32a9092a92b15cc34c8732a9271b1c1d59390a92316b4397548f831616c2a46c5a720e9522e1d586c70e59420e36285ad210552261d58fd6a00716b4801548783a61c940ea54578212055ca2b53a5840e0b3c190480f901e4e923e3c74702ae1f1a1d6c6c50caa0eb2a42c6350b95520e2d68732875b16b41d65481808e01142e5547f8d8a14d2a3ec655075b0eb4399547b875605242d681daa88f10f4a23547998463a142318e809d171b3474554778b72191c2238866a8eb47ec0da51c58b7247123e6c7cd114151ce3048691069951c621090a8a8df108425a546d82ca42a2a35c64f10cd1ece3d9879c95f3190457c5469841e1ecc3c554298c7a50a2a33c49510cd5196048821c88e311042385463841a21d2a30c1ed0439517e31e85db0d5a1752a2ec4b301da19943028470a8b7033ca2cd0db03bd410e04c80ed2085515e8f08138a057057c81554558bb61ab436854538c821982a02c6b90b72111c2cd83f9280a1d7aa1cc5b9287151462dc86b910d14ffe16793fea89f00cc01a911aa89b12ac9d24cc989363322a25c14102ed512606a8104a88f16e43238866a88b137435054438c8e20f2a20c03507d20e8aa1fc2d1006d50ee320943aa87b03d497e543b8956197aa1cc6b910f950de13f90610ba950d63ac925e8753) (ReplayFast.packedGroup 6 0x22b60c68a2e8e17096c5be88ad0e6a1c2c5cb8b8f145e553c5b78b5b087a12ac40a8b88915b22b451749a58dea15d42bc845308aa16dca1f86c70d41268635d9504915b096c5be818d0f822e542c5885991ce16ac16447e7a51e3fdca9747c18b2245d212dc25b172a0ddc12d953d17291a4e15385368abf1cd47f7425b8abe096c5988a7b10b22e3c315836d04a62e24ade825b16621bbc9cf88950e01157e53d8859171e18ac12d8b3104a61a4c2af8b8904b62cc4377939f112a2692349c25b16621a4c58482c714f618ac1b6825306a61fa445089a48d2729ec315825b16620db41298ae3058a1a9c34987538ea60d4a349ca7b0d262b8c353825b16620b141648859171e18ac12986ef0abe15745178b5b0c821f042d68b6f28a22e223e0c39504b62cc437793390f8252cc5c4469385920e54315825b16620db412987e70d0a1a4c0bc8a2f16b655ac8018b6e8d271f9c342825b166222b41a986932b7d2166164825b1662530c58482c710b2096c598825306da0d343f488a10c56268242cc2c929862c2439d86510c56096c598836d06f21cb49d486a917122dbcadc85b9099e2162456c7e911421c02238c6290afe11c2164c2c90c5629ea164c25b166256ec4568b8f172e096c598906517122684359825b16620dfc55c8653057228bc1be8b0906f2227444a88531fc6402c164824f053608245ad85d72b3641cc1f9905a8593096c598837d059141965cb9117172e096c598951d0e25269612d8b31134349fc57148ad972e22b453d47138e26268434391fc915b096c59893df04b62cc41b682530c7e188c45689a1a0ca1a0438948ada97e096c598836d0c46527444e889520162e2412d8b3104a60b265ad90b70d66096c5988a2f16121bbc4d289a12b360b245be835302f222b2a5fc63f04b62cc41be86b720ca4f7e453874d27bd3af61be92b08fcf1f9c5ca8ebd171e227ca4ec25b16624f7e9cb8ae2915b22b45b78891a97e414c2d48890915b41cc5ad47e795c6571475e914d171e2e5c31f949d115a1f9c12d8b3114f64a3c1b493e306f20d4c5848a2f02f24f7c388859903ae05245ad907316dd571612d8b312a3b094c53d514d8e6a453280bc6230df93af653d9017229a3af2a4ec25b16620b1457151178c962d6a80bd01714f5416e5be905316dd405e39f8ebd972a227c7fc8ae2934f0fac10383a30b92184431785f908560f6a13fc37b2232083488b827e90eb188c9fb47c184b62cc439a93971729096e53d825b2a3a0dc484a836307122ae458487c1172e0e3c80b8b9515c60dbc4d347c1aa3a0dc41c48b0915c60b0c84a8ab91712083435b825b0f821f4417b905b06462b8ca8e8371212a2ae41c48b09171208341b1822304b63be416c8ebd20220f123e0d51d06e2425455c838916122e2410683630446096c53d87c110ea416c5c78ef921360dbc5ca51a1849a0d0282dc38d145d269e5c4822323411f7e1f584fe8c0b3f8c41a84cf0b3a18143ef48978c8e416a12dcae3145e096c5ca86a728120b041668b09112e2e5c4d38ff914f539e60c591d6934f269c4d18e7916fa29ec5ca862b0dd2227444d949d235e2e2244bd40904b62d6c1668b090d6e2e543538a7b06de18ac4d389a30c96225c32582cd16121adc5ca86a714f60dbc3158b7d0b3e4aaa44bc19d112e1664955549d899e2dbc34783ad157252745ad55c384820c5a12dd017172e096c55c838116120e7c517425b86f2096c1ba8a2eab830fac1d148998ca20e3c39d8898ab7f15a4adec44716b554760c58a2ea88b1bd4a2253df8d662e222fdc5fb2a3a4f7c37e55bb86d62b8a42cc2c70dd2216444a86fcab731a9c57155b7a17a425aadac1012051122e2458486a54b1ab4952448b8366122a33bc6750cee040c26155b38c3a121aad8c4991d0556be0c685b6912310a4448530184e203bc136478da6021e32ad6c3b70cf92a56325864d15291c5e3a787168d1b09447f446078e2e1c54303868ca8d70954a3555ab871e4e2aad4c6b70e3147860c69196a01f04240ab91e091471bac163900f1145569e31f8716aa371adca8d55a587324e2aad1c39b2715568632982b90cf1567e311945f253a1beaacec4332589566e325859f0e2147e635591f929e12a9e3208643154d56667f1952e9ffb194435f8ffcab2f0e64a5652af8c22431239ec73d229942fe1ca92ae9ffb18bc2f5934b22623ff433a90bf0dc156562a785b0a86302c4a1855938ece4e32ac8c11d2b1f02ac0cf558d893237e2ac5c39526714d4e21a9352ab131ad484f5587831a3f7aac2c39b209d560e1cd91b6ab030eac99c510d8b364432abfc6ab0e21165e1bb8596888b13742d48444aafb164c8c5557b8d82153c3a09130aaf318c47f7557783ea0b5aabac4f1092155ce26a854f0a7149063c487b1248155c604b80ccaadf452c8c0903b22a955b644e9142a9531a14a54556b899e166c844556990be1f92ab3c7a300064132859c59b216521ae2cc886aaacb4114097555786da555c37e556382121d6aab0c44110cd18261138608a1271bdc8494e79874a39e2a20c63728814f2e11c93caa76b03a49da526f882649baaacc73b2ab154be35a952e8baf1acc2eb54918d8a5242a04c38d28114f6609093d8a46310dc91846338c6619daaafd4a501f6076aa82c2c72a0a446282ac25520aa)) (q (ReplayFast.packedGroup 6 0x11c30592f309fe135c4b1807f2b12260203fd069131d01064af860b0cae01fc0208047010a25e2389c1692099182e8ae899c88bb117423487bb0c150e9e12a8b08873b0db4389438b86e24732040c5d92a9901160a48316804318fc330401d803a584c4d5802111fa188c010804501021bf4353892481030d9c1ce88eb11e10116041808100fe02141d389a3112a3f8c85b88f8804325a4023804325e6020c040807f010a0e9c4d18021216e261c839896c8043011c4b4804325e618ac4d180451156229c429885f0e9a3fe449089290d6a19142e491030b961764495860d0c2617543308209054a0e4414d401d927218d4040801d008e25a402192f3029e268c03f8021008a020c04288f70b92440c2e585d9137e183430986212042101431f89011236255c1c5829b054a52ca48dc63f1d7a541c455885f1862198247bc91b11ed23f64b48047220623f248dc91b2c2a229c023896900864bcc4c6561592d2011c3a691032c29246e3158081003a011c4b4804325e6053c4d18021008a021431f9617123617242ec8405186252cea5986609863010c0208045008e0ab4157826504d230bc6078bff18621044ab1c04d2ac5246e4d1863f0c56020403f8045008e020c04295070b92172c2ec90210c1a184cb0d8661054a0a6c1c5891aac37011c4b4804325e652cea59886eac2f268c3158047008a3fe41b786a7113a4f8442f83792c3617244d1863f0bb219841529616ac37007c02396198c260e8ab0bc01f008e0e8c00f80830c1a087c14d5615937e3fe449556138e7a25a2a59cfe3131b268c4c689a30d6e1c4485b864b12d945e631f86232555228e35b88a292cb11042bf917892c71c3c4b18964a8fb0c9c16182e292d3096cb09947d13461c3c03f8041008a02144af863522ba1d0c4d59287133a132c351857d11ee18fc83782a5296612ac4b456138bb2565e02380450b9151f60228ffaa50f02040218047010a140494384fea2bb0114023862f0b95268e4d8901d1346584c34c915d0b3251f446a515da2ba26acb0984d52b2e01144c0898f22263fec4af5613a03a02040218047010a13f42ab83ad11a9565e80e8043008e565c2c58500ab2f020404295970aad442e021804722151c063118700a2bb40740408043008e021439a8fff0d321b142ab84fca0a718a48ae4d5f8d3e13fa5ddc69909fd25f60b28d5e92f3132424448cf8c562eea1d3c3a7012625f44bc83a7012600844679613080e414ab09c97d074e024c4c6c9690b4226024bec3a7012616641d489b092f3263c2cf896892cb25f42d0896492c7258c2ce897892c726342cf896292f3166c4bc48cf874e235404943a78b320ea4467805300aa0e9c47248d180ae014c30e86170545233e02980550b32234446783a7874e076a467c8cf0b422332468c05900ae01542cc86c90a7e1a7c26e8321074e23342cf88d0a98b03eca62546581ba00bc0169465080d48269049306ac2313a4350560f85a2049a913c6bb244d58360f5806d00d61ed43d5884904264bdc19385e8ac170f441fd5469a8d204e2affd5ff2641582699f957f96d21decabf80baac0f03b43b3d3210ece4d7aa1ac4132869581608593eeac07104c8535601882e429aaffc77b2bfb1e6403455fba68a04baafcd00925c54e1e9c38754abef03ec9df55f582161d6aaf9c24d20f957c62868546abdf107c25a90d10a8d57b6286904cabd70bc490847a3821e1e8a336c66d099157a61269038aac7055cab147758f6a1dd2af3c55b0a261e4aaf2c36d0e05578e86c9378abc3191495555dfa40e02e2aeec7852401576e0769356abb32de45a0857f1715575e0b98a258866155a50fca37144a0fe450f55bb822a56eaaeac7990ef64ee2ab8c0e52ae145ae0df916a8f3f03d40ef42b181e61e7c15855d381e60772ae8c05300ae0a8a836c66120da405a5ddc2531775573e07395cda8b20332ae5c0e728b24b9a3e9c6bb0c920dec3e949bd928e26f410689168f771eec13855c9a1e22e62ae3c2410439571644d8ff8ab7f06c427c55bd8a8213f2933c2dd24cd43c68788b80ab77073498155b9858a0dac1715405899e5012abfc00d27cd553e21984c8aa3b03b4a82c15f03b9175e29c853b0b320fcc2eb50cf8866433a2ebd0b720ee175aa5fc62b051952ce79d8edf04ce31daa4ec4d523c551462a786dea00f50fc80345f78bea17dc049541399ee12847dd53df9f9a3f0c24c8cfca7bb01e403e907b0aae4e7e36284d5273d4dae325957e8d1b18ac346433588524dac497412d82c20cd43eb877b0f4a004e096801304054e7e02a80590a7d25c64b98971006d4dee34d9412a2a7454c06753378d920b3c35051fd831a40da225c44b0ad546d63618884a22f025ca2d50cb82e6045429284e9266d4226232849b240941961798212a0b704548da500380b24dea5cbc3db2052121a5cad52907892e3e0e092fa971305b49864b7d899e50e25b7c59303792d6e416854a81a301d43ac88090ee203441fe427f8c9209fa5a2c68910cd2cc61b6825306fe2c26326871295c720d4347908895730dc49ee4a7b84920afa517c31903820c72456c20d04aa127a44bc53d282921661cc90ca8e171a1c37e458d8d72225a252c0c90949096e12d8b7d115a28bc12d8b7d0b16096c5be858d10b22e522c6c25b16fa1c2c5a283770b19) (q (ReplayFast.packedGroup 6 0x592e55b84ab153d59262558a668117022c04882beaae71b04ab95647965e53fea7f8b169c73386c71a865d1c71591657b837d16bd590e582837d1719574667b957118ed30be309860d2ba1298601f803d007230ba52eca5d166a2c341bd8abc94bb297454b838115dd29761bf837d15210bde35b82f694b7296c53088a514b959069648a32a1c343948704e419cde390416e8d24aa5b0754a9680dcaa371a9c1b5951aac7f114c22a8036a57b4af465f563d846a42a2b1dc5ab247954f60bc92e08a0b1abc82f8843238a174c28286ce83330b540cc835ea9431924a50437386e654f27a4cf491ed60bbc77e46d3864e1ac436956398c8620f21bac38d06e958de6fc8463183558d620d83e0aa6f54dc27d56338a9e096ab18c26725b958be07692fcabe3042c9334c7198e243a2433c15d082a57c23fdc1670ff5116e312885f08b6219a9b0c0f126bd18061b58600a4a34d842319250ac5b043c0c054698076057c079874a801f08a49208771019a00340079468ac570bc409f5629821e142c09d56278936034ab12c0e52c475164ab851df86fe477ab10c427275d12961f984a4ac3f0cecb0ec393078d585eb0b859f1719585e51585992c2e2d5c2cd86cb2912194485d86c716d6052426a85390a7e1534b0dd3e5281d585e2cc95812c2b1ce412d486190c20c5aa30c23b28c1584e05480c6ac1710d4265560389a61dd41075423854e508aab0c6ed2ac1579617992fcabab0e3c82755b98bd619d2acfc6bf0dc5565e08084c4a0e310b42624703a0e21c0aaa6c039007e10f431284ab08dd41de452907720e550fe07f82bea7fb0e04aa653d18dba0f328f3c27909a5433e8f382e10f521dfc93448138d720fe4323859b088e133c40984a2803b007486745f7803a17da801c01d2005401e00e9006934b00744d24ffd803a3ff2961c01d287d4ace00e93fca2bf00748af44e3803a138a866c01d21994a0e00e93d0a30700748c15191803a4b0a059c01d016544d600e92b2a19300748c85085803a4a0a15bc01d056d41e600e9134a05b00748644fd9803a3f627eec01d1fb9409e00e90789e5700748424c41803a40b261ec01d204d00de00e80368127007404943a7987a0e9c79a84631e550e9e23483a6987b310461f846118795536106954caaff056c95454b798c2099c76950838de652da1d2c18b074a420aaa6c58d20ee54ba8d1c22123460904373554785424c4a38bc717202d53ee32a821ca9cb220c10e5059803a10cc82c54e182b604e25cac0fb172950163239404a8bb1894a2e521d80a24872638c2f518e15316076957ea96703b49f6468d8dd21a329bdc69f26f551ae376946aa64b1cec9924ebd80a23af24b1c4ab12c5514635395b8a89b18acaf253ad8d46567a4d0c37b134149a60ab9268a043195481053878822582a9a9c2892989134e07392e68897134c2254aa78c7e2a9a882c4d522094cee1c882b5042e0a62141c6b305054c9644194faa5b31acca7252c18dd6551a8e5c6a523954aa601f9324a50f0f4c9b252638c4a5132042d4592635002e231800b0eca02ec00380110109487607a9602a3ff118c4b451db82ae042428989b125b118063a68ff5058a49fc300834ca0430b3c1d582590432408415151cd89aa153c27d51c38b6e452a8aec10902ae498a885c93527262422882c05900aa153c880c6c10a7543ee4ee89d507f2275a85cc30f0d4141360e7814c98e309d4114924098db14948d2453182ce079a295c16d0a56486c0a581510a6249c2635cc6d18e210546354c6d8826107c636502187521b1c0e68320a02b007480a40ada266037c06d84c9098602b432993ac9f4f00749a94f158a264d5a75ec417125539ce217921c98f300e49c34c3181ce5812584c1612baa41024dfcc5119021b3463c49b18ee62014067801107f50cbe0b082dd065d26ae1e8841107c1268e11f81f305ae42e410d499d87a24cea4c7c03901ca1d2a4c6c6c90d3247a4205842909f1261e26a86c1220114d636485350a7605242da4981811602242fc49798d5e19041fc85db10a3174c42884a292db0c5c8e1831a92d303b49af4965883210847d34963887a1904251495f8d8251424abc23502c257d24a7c41b07bd24e65198a0906fa283a22bc1c108ad24ae01e91da9253057409d492583423822490c01d0126433412586e09237068c0e948e19cea32b424c8e72919318bc2f585c6918b007402a90fa917f03ac24c80d28c6b0bc4971460b803a457c1e44085807e118c20c91768107446485e8fe6808f397c655827d1c99010624c8fc4803f182c67f401dab2e010400e915d003e011c04180850bf223e430683a28c173e9413e8f14803b010431a839b11c201041c7839b1192182c311801d118a23f4492401d80820e6c00e88be918b01041ca839b1189242e312827904f614dca70886e92031a9ca8b48fd86f64fda47cc6bf255115a6267856891ef1b1c1d09104808301044d848f1864e3d32475c6c7072a1cb246acf23188e09ac763427f84aa09fa3ddc20d0b19010631a8040874f11947944041808226aa164c2c523fd01fe1b5804386fe0e9a020c04312be164c02040438c1618fc3878043008e01fc16492f313022594885898e80ff007448580410afa182c3519517112a3f8c960908106fe24e446a839f129d010694380410086) (ReplayFast.packedGroup 6 0x3096027804b19252ff625390332d3a2ff4b488c252ac6325a606cc0d192f002c6d14c91848652f41034c4f80ae08f40494c3585ba4d746eb4c1388ca5312607c04b21510c961928421095a303c16e8c4f222e3352607cc35222e32f2192cc0f064a4cf46eb82331b5d0c961188239064a48446da4c0f8076558c60782dd1baa325c6099383009643aa607d5630076303c6488db308ca012ca628754ad83140c8f4497d82c625f2726cd211c9a39a41168d52ad7710dc36c85f8ad2703c407a8c2ca637025c98d51ef81ea47ba928c41924a15a460b0815f02ae367279cd6932d2138b65e486a09b97353c79c8f291e2e38b46e556a582b6002a8ffc3451e4d3b8e0298ee29a97386c62391ff1e5d349e00d80c69803353c6aa8c011a8e349c6a556019e7210747944e2d84725a92693c165047210740054bfd9a5640cc6918d0317fa34c4693815b2d7538ae71696011c55346668d921d1a315afe7a0850b1b990cc61798330ad7b5af47e784171f755af621084131f895aee11c800aad7333349028c46896712cc2578b3aaccf599c07680f5187d599e61080f11cc52fce5f98cab01ca3082b11d6232cce03c40758bf0accf30a40728cb2ac4703b407a80e717ed579e2ad85809afb365c6fc8ca126f237ca6bacd751a3635ecaf38d7ca69f3ce4b008f309aa7398c7348d9b0842558a673ccd1193a18d46734d51ac4630126a6cd511a9e30046908d531a0e599c28996ab1a9932166a88d4f180234846428d5308ca4d3ab5bc1592c49592e0b281591a11564e02980f901254dc668a8d511a9e32142d28d52a0971bcc0a8814d1a1e1b1c82551f3a33618e28f7c0e719ed404e8f991ef19953af621690129937324464f8ebd19353c960978ebd0efd2fce07680e717e531167348d552aca311270cce051a2a38646c891ef26b9371621b8556987730ec6a48e5f1b8a3c94078935ca0db188c351906ca09333347358d571862386a809c10120253b262189048891b183c30d848c94d73b24625826726e1298e53184ab14d54dc66ae8c4b19a2564c6e84fbdac922992057c25d015e0a726c2c6572c962a626b8c0e9196534f62098fbc884b016421280929a231484b554d0f8de649e438f927098eb30146878d71007201340ac9370981331d46bf40bf81e636146888c091a7a119405f876329655ad66bf935d1bed5ace75e8d74982f305c6d896311b2931d6ab28c74a68b057c9a24d4582da3512b58c1c72b1d35ae07980f71d613516184814e98e335fc6988d111a8a35ac07b8c70817f099c05f56af82b231c20ffcc2b01de07fab54c0e901de2fc2aefc0f3181234f464696a904ce577c9a6413d821204f20ffce491b5230ac117826703fe558ab56c4172ac55aae8f4840507b30f6427f5593812e564ab54cc8d012e3022809c01b202555960af95652a3958060289600ad4f142c9784c25981a3094b52c41d2ac51f7608e814e8f0304bcab187810bc61f72b51c59309815a8613c95ccabf7057cafd4dfdaaaa054c2608dfd193e4c6c6fb569f878a0f341cc8742a4cb0584932812ead3b34c4ab18da8ac9b5934573569b8aae140c97856998852149cb4bc16f0aad3ece63e8fb31c6e02641e89250ad2b0454189969520b50c4e18993daad2b0c3cb084eeb89324de493693869dcf3bac773823704523bd2773ceeb1dce08b478c4eeb845608e411a8eeaad2708b411c8e4ead23395c1158e7aa8170c14a0554318c3e15c4a18568fa46a26aa10dc289047a086ab46c15705e21e3431a51ada35a00dab45c2d526f54bd697a83c52022092c2e342f7864e083417b400f84ee003a85cc51f2171476e25091da9947026404b8ca2ad132d5c58d8a9f13422bdaacad2e12b29564eac980b8ad0f05843ad5673894259ca7d6cfad2d0e31f42308c68ad0f118c2328fb29f5b3eb463b84691f955a1666684991e655a0e9ef849b092e33baa5bcc8f093235e289ec4190015235646a913d296d5a062d69580ac730954b1c567f87ce00dab3ec14302ed586e215961a904b191c412567b81ce336a28cc4cf0a3255aa53dc0ff14f51c2e1b682530c561c2c1a656798c7a176c9524ffd8e6e3ff2b3bc63d0bb614121cec253073959d639e825aa52b18fc8d94b318c562cc28d9c25306da4a52840d1b321010076029801cace703948ed430788260c1ab38c1ef040d59be20f87a2acdb08e401d8161245d058e0b1816702d2348ab35cc2504ce390a009c16105ba004a423c101085a211a336c4350cd959a607e805302ea3e9a404c8090ed5500e08e9402accf03d423294b30f2e1e643c28b69241e4b4ab32c10925a546ae37491aaaa230234a88565b805a596ab31c1f3043d59866598e5504ee398ab2ccdff05e23d8a7b0cf6114ad5946b288a72a99f2aac2ce8ab0a32b4e8c27e4a87858a596251eca87232a28f27b0ca5306f629027adc41f0a953b8e07d80929db7533c5194d839b06301407a8bfc9b0703c40768d2a989b08c4096c2dd025930ce6038c33189a0b746be84651b0531367b084651eb530ce76d84651dc5301e6038c4d05ba30cab2fc0fb0795597602a8057062d098e0fa82632cb700ac16b565985862bbab2bc0570482024ab2ac14912d9489e1619226aca70e6c47c4aa18c86190431e8aa0aca31674536564f838a0f22b26cadb0b3a2b5aa67d4cf144d))))) (q (q (q (ReplayFast.packedGroup 6 0x54a405380c69aeb195c91890311ae9346e68d92111b2943ae6b392111bd535d62728d74a02706e48758f2506c2404ca128fd6a1d706e437990eb23aa0d84a9486130c32584a875c6572462404c818d1591fad404e2748d7582ea1bcc1a080910aae1b1480948bda29a1ce432b88bd1aea0f14b4f8379071e0e6c4ff8a0f13da21d45184e71942e27fc50789ed146218949fb4d7581521ce41dd8d750186075c32b8e711ff5404e98a944f080d3c9630995b29ce303fc12192bb2ce20afc32a94149aeb195c6ba4e6582b205946e84e438d8e25b2715c09d28b538669148d849aeb50b4017802d202235d42a686c5080e4c526bad24f0b91343604595110aad22f605487390e1e195c0d681b3076a2eec399860d0c2e22f4655c433248522f61da81d7240606cc0d683c1091632ac45e84d509fd22f60d983c1076a075c90181ad1b1e386464f86570542493c063802f012a103445e80c1142e28742558d749957195c6738d0d19564adc2fc4d6f8d8e47ca69cd321271a3652686c4370866339c6554c9b9a72327c0ef87990f3a1dec90e8c9b009a4e349be8d6e9937327c0ef87990ef6326c6864e059ce2348c20c9562863f056c9be831f1c8532ae7158d1c984b013461245a59c0a32ac73285a51ccd36363ad956302163632715d033207a325e7928c969bfb17e412394849b5b03d4a384d9981ea077c3cd879d0eb248744b24c93809a324a6c8d6b31a75363e07990129ae303d4b3d40a987e202a26a9c285057d352632a83a922c1098e13194269a3b43ac6954d0780f64b0a680c2ef1b31339e6b8901299374c84afd8d9305ba363a618d38d02121de49f7878501ea21fc79885131e6d03069c687790ef61e143cc81dd01ea039c67340a989ce13c439c86f318620a9464d80c105421b1405481a7024a340495083c51a8e54a42d691cf033d34068a684e70e720a84841835b07320e6c1ca8d148153139c39c8c9b0542140c0548c3123f6195c96684f109ea06e4a4383bf076a351c2908981193b327c68388bd993a03cc0ee87990ef6340445e82a92b993406006809d02563402683cd070212043c68e865d1a35341e64f80f326a9326e0548c3101e647ec32b92cd085e139c27884f50e721bcc0639079208e341c016802b012a02949709487077e0ed41b88c9b0e3a1a84b2d82eb0b62140c2a885211a4e08942248c9d117a327e0af964a917b03cc0ee95cd0f321e7415382790ef622f471593211a1511260ac844903b9327664e865d193d326e64d8d478d8a4f9429f4c9b854a10bc32b855723d202340aa9411040e18345d58fd70442351c7eb80f30cae07743cb879d21b2326c6fe95cd0cba09e46f54d4781e607743cc877b271a31c432e8d749863195c2738739186226046834d1584b6020e51889ed13b6285c4ff8a0f14120dbc0414d078de616fc6a99612986347ec32b80a909ce13c427a87390de636b403b80ff01820a843628c310372049468392a1078a54a48e7947b033d341e36286f303720494841872506b614fc1e992c3266232566d985c698631ce432b80a91b5a03fc071808723f64b3421784f109ea1c3c0d38e190e4a0efc68a8d07192a30c46c84d15ad3634546a482f11a8d38669b896051c3136b68fd92cd085e139c27884f5018e41e482392610056029497083bf076a0f041b89013206215448418d2705ae08941758317047634546e08d071b5a57c46c84d15ad364bf468a5031a026521c387855702aa07743cc877b0b624dc49908e189c9b36949088d2a81531bcc32b80a90b7e1ce42738d531302584a6a9c71b0e42493cb0d853e8153354c0548237045e40c495d8e489b7736ec7518da51a565ab47584e0f8de60e3c38f83952a8502a632b92cd1aa613c427a91fb1c1e41e41df80a89c1f10bc27384f109ea1ce404482a11c9a1b1484185211b6646142e34db38de6183430887330ae60e3c1cd83b50f0306e409294c88153354c32b92cd23f635c427884f50de6031c83c80a5076a0dc43c092bb0b860c5c054965b0e3648aa3c0cdb31b4a34ac7588e751c8a056c16e87809b670a9432e90eb1b6636a47248e0f1d2a40be17895f09c9b021c6b88dbb1b4a5a6c6954dbb8cba36ea71ed3310d4135c607b8d709aa71ce432b8d53044a13d49668e4d1fd638f2726c4f109ea0f048af4e3d80d639a472692bb205d354eb6284f50cae4b34b528d211b36398c6a995630b8212c471e8acf05ba0b8472d83bf1cb95a9627884f501fe5a92b62c65701c64c4cb6284b31cc55b1607184f109ea5a961e09078ac0302ac9b652d1812e4104ae68799054e4b42796d03d0cae3cb40ad8db3098239d2796d563009a195c0058f2d098234ac2798eac9e5b00fc3ac876508d24cac00891769cc3038c07980f701de13246144dc79e5a5802608cc211cc2366c81996a51cc530062538f2d1802558c6e38c10ad3b038c26596669b8f558c0058dc69d4f038c0779071185136eeb4e84131d4d35866dd8d60ad87129c0788d529e5b10642108f2ca97b00fc8544ecb845e3b2a875cd210cba34c2792c4a72d3a19746a94dbb81ea4d746e04d619a8e19746b04db39cb6197473d412da07a34ac0968e449a6b197421082391a6a558c6d64da382ca0c7c87f4d51acb6067a66ad6231aa2322265ec2dd1e49325e81995631b49324e028804f1b75) (ReplayFast.packedGroup 6 0x1c9405486f3149e13a427a81730262068c3508a611b2a371428185ad074e398453585a71cca01840ee84490f322da460b406185d601846f545a78b4e3a647518e9b1d5a30a473a8da507a211a411a815b22ed29ae2d68503142e12ac9ce400b983a381c705823500150e9e1d38a16949f195c39c8083025a3fec2ec8371078245341b387210e3a1c9405486f3036e05e40928a6b0b96357c27f8621172e0c6c26b81552d622eacb118bf7149e298c53280c12bf6374416e8db094cb322466a82791acd298e19294ff1b0a0b1415382552c92298c53286a50ea5293eb118a4f185239d47228da51a564c8c11a9562949f0c94a7f8d851c820a9c1bd9649149d2fdeb11872517ee07743cc877b17fe353c6108f1697ff0c94a7f8d85058a190c12a86612ad20d4a5fbce5b1cbe366caf58d2094d71bcc0db81250b7e02c4646924e825b04b42e445a780a201346f843258cae52e2096c3710782020c390871d0e4a02a439c86f309ea13c4273842f036e04b435081250bc630ac19280b1161232342ab808d00f2169c5358c3508b20f9c961966303ba31c460c879894d7020c05484f516120f0465e45a7810602a427a8b0907822fda192c6f3085e020c1e080a909ea04b461585e309e206dc38e812509ce1a843f083710e4a1ce45848bf7197a302419285510b4e3234b588023012a04140498a6b044a12b498e8c0e864b0a842ab808d277e04b46048c2b0bc62eac7219663064a31c25fbccbd17fd2c2621784f109ea3442535ca6b1812577c192c3252bf529ae32e8a6b28b62fdc65c8b09191130d60968c2b0bc61f845ff8c09186a08d47654c099afe30247ae82dd1db930d687f8657243a52e46bb8c351dad32f665e8239046e08cc7604cbd825a30ac2f187e11a6235346a78f311d8632f478b4d31985619742108d611a6a42a46d180511b9132362d685a7033d020e0548657010632341f64c9783fe40cc64b8d1c85ff13a417f4c8d89ea13c4622c3bf037930c611282211dcd30ae732815902ca370432e8dd698434e349dc8db08bc703ccb3341ffacce03dc0778c28825b308481e8d1d03fe19746148e751b4a03bc09685e32ac5303e6078c8c98331deca62938d18312ffe6228f191d8a0b746aa47e1807600f401c8bfe83ff392473d8e691a620b740ff41f7a06607dc3f0865d1d3630a46d280ef1e5930460179432911f195ca7f94b90d4a1b3c447888910be1d34a14939717151f8681e96671822396a186c1f3061a0b5a0fbd0331cd23a7c6158da91ad63cb2041c1f70e72195c05f84e71a8e020c92787e0810702a432b873903ee02fc27a84f1037a0dc404140bf8b92172c927860d2339020e32b873903ee02a40de83c120f2020c2e484ff09aa493a041c6571ff61bcc273842f2456351c2ab86c72a8e47a49278155010602fc6184d4d9a9a077205fc0f303ba1e643bd8d4d2d6a02fcafd938d186a36d26a6c79d046e19746c88c3b8f321dec3cd803b271a48bc6f84c318cae40f46dd84b31d4d020e2ab81550cae493caa382a10e1e5a7461d8c2104b6353461894a5010530c613981dd0f2e1facafd8c31070e0c9c6e04c21a07a347473196c3184141e634d869f1abe351c6d9924f0b8d07de05481f70e3e1bcc1ca83b5071e0e6c70784e9026201843504e0f837a41e492541f78e3e02a439c86f3024e17242e584370c22184c1ca83b5071e0e6c873855702e606f40da907909ca07dc70750e78de61354841965b20f213cc09881bb2732067a83cc1bd036a162c45ec1251aa1049e05484f509e20ed40de40a98e7222f4392871d024e02a4723c175048a0d0495d93a49b2b10a48734b978b9240ec6e240a9824e02a432b83eda4621722093c8bd024e2e5c1f64965882625921f6c3ed011a023c45e87250152049c39081a7078a03fc32b84c9034e06840d48657078a03fc15f915f1e4a36541514b97838e480a1f6c739117a1c9409381a7078a06840d4928922bd049e09386390de602a445e872507da0f140d681b3290e357c27f903b09ae16c2093c8bd0e4a0fb41e281b3035a1c8405487390de6195c09380f9172e023c2648725078a47ec0d987211e4a0a6c8fd8d95a5763fea5cbc8bd0e4a0fb41e286570de61ce40548721035a06cc093928923f5049e6af829917560a7c02b861d014e09647958127006e0f6c29082a1172e584a1f6c65701fe553c72381731b2a18e40298657056a0adc8fd96bb07d937ae83c8f4f1bd60bcc7835079a0f237441778dbca0f30bc417a8ef29c9f0bc417a8e4e9b2b391c0b981af01fe22f4390872501521ce432b94871b2a3f7c7929079011640348a050798546313c2a685b09b2b02a439c86571b2935d650b8d75144d391e1e081b90b2647ec39c80a9117a0f0438e9487037213942c58e46a06350b40169011011640342e44e478de6195c2d8854d201a32442e44d95a85a00b48088cab8b9210dc80648bd81521ce432b88bd034206a40d380a51776466c6af8d95077232ac399860d0c32185c31c835d090e076c26d8573033e40c419b8e46a06354a483c4d95815222f40d081a91776069c32b8d95078a1ccc07f860d0c2e553c243915ea02700c40cf4d95917a068405481a9034e0e3c1cd84db09fd35d62bf8a3089b7136c26b94c8917b02a439c8657117a0efc1dc8cab2026164c6ba91d506c2)) (q (ReplayFast.packedGroup 6 0x3cac1ed40478016011c29280d10e7227f2068c00b02de011c29280d10e361722068c6d91b89011e005865706b21ce44fe8529008e13d444780d0808f002c1ac873913fa14a4379880b008e002c1ac873913fa14a432b80d18e6625948ac404780160d6439c89fd0a52466c26a9699229a0154379870f0cae13c42e081ef254248ac9388db325760b040f8918507e20fac80892f501120894919803706ce0dc4b2d814901be011c0688d8f09660c7a068c04702f20294b1180d1063f21846ba8d7a81a3588c18f8e1908424c74642404781a2361470c804693fb05bc2ab80912576081c0189279006207c40a786c70631259636c83a690c3057c01d93ef03be00343cb879b0f3a43649a7886119ea3344b368cec90c3033413b82791e0d03460418d1d1d62598473a8ea3196621846738e550076058420b85cd01a1202e1ca839b2aa50d661ac800b1016223e1ca839b20b5202e00587392d320d6440584e5072a0e6caaa91a490170e541da839b25f606e21acc3590e7202fe32b80be8e3f4114990446fac92297a1acd14d0cae002c39c81ef085e13c427a846f101640347fd83c506b2062c0db91fb03b10d6632b800b0e7207bc40589811ff64c4c217900d0bb211bc27384f506ce223c294814921060eb4b2d8aa10582037406385a503b2588c0bc831f0cbe21cc438905f10863fd43a683590162096c38f8b8a863f1694531831e911f195c39c924f1017002c27384f109ea202c2948c9490c33abc65984a11d45202e005871b8e7210bcb4b446f8cae002c39c81ef07ba139c27884f502de1bcc387904b0a4e14a484192a12aaa49c439982c1233636cc8f1863b29920d9c1e085c70bb226043368ffb01be169438d865f10e621c482f88431fea1d342378179034e01841ac85e3147628e438fc6a52cf10d661ac8a3d054e292c5268fe7148911be32f8871101606dc05b871f0bc6286c237844116a91c7e4fc8a0308e227f238dc5a51c3212cc0bc8bfe8b4b188c313954889673864259871b0b4a58149b8471b9b0a53fc12a832506a61fa445080b11461178e311929b01610d666a795fb1cc507be0b786f30e3e343c93890b9073643720f4c593091e121c06284c881631a9c80b40a982ca4292041c051009e012c662400b8e72002c0418175048a0d0436383951c8d020e00586f301061c9438e80a909d204c4058837125760c5c71e40a98de6002c04187250e3a07a427280a9016332441e240a98106195c39c81e90b26130427286f30152002c392871d01621c840d5837107824aec03083170d4207c48c2965b07460244044808d044a091c3098d950aae325c14d85030b5a327c06c8c9d03dd07a632b86f30e7202a400580830e4a1c7405881bd036e0f041b892bb074e07a20fbc02d202507a67738d5f0e3a1c943798657228213fc092903b0982136426b81f72d6230949a08c9f00c2049c85481dd1b8e259453280c1187637da058c4f509e2139c0de81b70d4204941ac933125760c5a041c1e909e602c4041800b0cae1ce41d392bb062e45b42e291410c1a184430986210e66525434d86a90d8a575c15085e3078a0a6c1b894a51a29178e18b8541054a0f041ae820f1bd6096c57b8ac516162c0457e8af30d4a44321f6cf39041e39d46f58e911b4a39541c3815b24821fb2107c25b111e176c5ab84ab168107be6008dca83d3020c00586570e7202c41d392bb01521c3c2a0916d0b8a450430686130c421ccc34d86a90d8a551c0f783c506ba0a94686901104e600d40f4840d03fe327c107806b03ba1e5c3f583ed1bd60e1c87543ed84b61794447420f9926049c6cc8deb21d60e1c3f687eb0f621e5c1079041187107fe79c81ff1bd639320ffc4b317f907be32b87390106002c05883a7228207fc1e08371035607ba1d3c437214507be95d865703de1714306861305364aec0eb83171a2907fe5dd84ff0e661354306924f0b8907be8b684371bf902c600580b109d204c438f86f30d420e541c79330824f00ec01f8039180502c638f80a90de60e541da838f0736383a041c4f50152002c39c84f1037a0f0409384e71a8e06dc04186c72046170c379871b016210bc1508557011a07fc10381ef053603720ffc73909ce049c6a3842f0aae023405484f5001613c40de83c1036e020c36383f11a92076c8a683711a29020e2e186f30e6648ac092865503e20d6443082d68017002c32b808309e20fb2096c23f0602598a041c00b0152195c1f684f5188901862f181fe8017002c0968739010613d43928060863f0c94a7f8bff06d20dac7de412d8016020c39280a90e7206f42788061878a195c655400b8cae002c7fd84c080170f04041872501521ce432b812d086e3fec03084f309e206ac1d38e6100162e5c5308e6503ba39943f087990f3a2da43bd8d39063e346460296311a7529866958e911cea39146d28e0d046a40ba005c657001629845cbd3051b2929865308c9b046a08bc6d74a61993e07743cc877b271a326c18fc235045e34da005c00b083212c4b358a5e801729ac0058a61021e0c7c71f822f1c090c7e0268235063e36343c58d2505e204e2535d6911a06056c6914a619b3a08d460643a7acce0e9c7318d4f1d863c5c527c2dd2bf50e9e32b8ffb086e0e9c04685f8874f29ac6e240618cae1ce4041812d1ff610dc1b883c10e3a) (ReplayFast.packedGroup 6 0x548431c922b07ce542c60481d29937164c35f80c5036e13d464b839b0e59325e306953e992b363c673400f9e763c3c7af8df9001e33da646c2dd2d19003e074815b001d322617a82f31ea932066f68dbf05de376260bc22b1e050f6e7598e351bf233dc8f78159021e027460b81dc82370cec1ca89fc816b02d4005811b09e613942c583db147a32042d84c85a9f2096a640c6f3073606d41e381750682220c31c8c75a436074a1edc11b0b1613cc05a800b0aa606d42d882a38736542c15143d79d6638d46c091ef2c090a8e1e483c701fe433208dc0b5037213d40b981bb0cae046c0058a3d05460f5c1ca8399068240c41e643d787b60f5c1e34c719aea3092151c11b147a02d40dc81730376002c379839b078e0d0444186390545248612d85db16810f5e36383408237046c63886bf110a154c97083d700160f6c2aa80b5037606e409891d7072a0b5c99880271242195c260826594ca3e1c79d8fbb1dbe099487d4c71823616c25feccf11e6a03a45fe4c4592c226b42bf899082370e6c35f800b016a4e9c2aa86f3037606e431c811b03a6587c0a74a1b87320afa0ffc1ff0d41248607f892083ff17241229184816b07fc05a8a1a908335d47e583ed9f663f0205ac1ff10820a940b98657016a551c005870f0a820a8451e85571b8a3654207839b077a06b41bb813123ae0afc2d28273274e220c35493db03a64bac64983ed041e37ac7328c77007203b462290a91c2a08b47194c45807203b4b1790a91bee08b46de4c3f8b4a3eb44f24c3b980a38e461a8c3996d257f261aca5b1f5a25a2610cfad2085296e6238c810cba31da420c1ff1082286e0058657016a551c27984f5035a282e7d68a169083002c05a81ff02e61fb451e82a1108207441e583411106522c06e860d005a531a4fec8831c8521060ff800b0de60e6c1e582a3a196074a0ffc2a30b2a07fc9a482a28fdb01f403c855683ff210415282a3016a13c432b954700161c3c2a081b3249e27f40e881cd25d60ef48eb880b03fe34342d28273274e1aa41078deb21d6346c1c387ed0fd61df43cb93211b0607724fec39b077a074c4fe85c8908302d415186572a8e06cc030800b0cae493c71c8c052c0a169e2d38d56867b03d49be846110821612151c657001602d419e821f947a06dca1691fb1a1a00b405383b31106195410f82a2867b002c8ba80b5067a1a64a9b87270016155c0ba83ca93f345941e545a79b1619746c0433d867a002c1ed8fff23ae296a1edc72d21aa185c970433d816a002c32b93a7054228f40db863907361cb41e581d30c1a493c462842f0b8902d619e800b0362169c35f81b1016a4b8430b83b30e5902d627a86bf016a0ecc86a40b5835a13a40b986bf0de60e6c39689f90c32185c38d95bb2c220f6c05a49f98aa605cca8587c11235169e32b84c10b4d279650d89f914164fdc4f245a7867a3084a0086bf0016154c27a8c3518724b8430b845507ae1cb40d680610b4e1afc79d8fff07620384601ce65180530e661a800b1f961cf46108d74986b30845324c259f963cfc32e8fd28b4f01846028e6318521b7401c85a698431bcc19e84e90d7e1a8419e839b09ea04c4005910f23ae0f2c99886dd0b9130661cd83ca982f42b40c04c0398ee4b4467b4b55848e461252dc3791ce126961538a988f8303ec490433d80160cf42d887c10b4a135c32b84c10d7e0d9c379858b2b2a06dc3088617110a223c05b96130e5a022403b80e307620de41ab8b55134a1764b318fff14b6300c7594a5b9b0a53fc192825511021f943dc885314b60a9c1374a5bac92296a606cdf91b025af4ab14c039bf238d478795e51ebd0cf61cd86570016130435f85550aa6300c60b805301260cf46064c178cae002c2608c030d7e15542a986f32a16074c490910f24e5300e35f800b274e1554379808901c6305c110927303a618e407d965f036e4da42788c051c7258146ab91391b1608b46014c178d7e1cb430686f306760f2c07f81b7182313942788c910b95303e0499333004e446a606c5550aa6542c49083ca816b542c0e980b5181349c4961814e980b40947354c038cba31d2600ca4d280d2ff66fa8f591e1a33c4531c15b14c52fde05280c6975749c48e7814e81a3409cb3f80d0972f4ae40cc91ac96ab17142e3918524552bfe08a951e94d71abc35886ad15fd299650b84ab1439298e179800e89c313846084a6182de1f72526c1ed29f5292e0ba8340911f05bc4474a3d8122493251dc24b1dc525961cd81d6911f1bcc0a691a50d8e49c2430c14d2912053a259cf2b0965202e64f8a6a8e3710a420546db84a64b5a259c7df006d0eae6e78f4505ea3bba1acc3a90756390a05fc9d106d62782023cf291e6a3cc46658f3706b230fa005c00b008e1b6c05f871d077e05bc292855701220d04181931f0de6432c92581b8817f011c0058657096648c405f44b38db65a640b784b302a21354aaa44b38de60c0c363961109660efc0dc84e5243512ce1819403063f135484140bf808e1b6c005816f0de60c7c1df80bf077207642599529068202442ab8529075a0e948f980dd036a596cb0844b38de60c0c3638d6f2c2206d205fc16f038202fc1228341217617121acc4a1276d0c7e023800b0db605bc37984f509e2139c2178557243614a46d9953483df057c85440d1806e))) (q (q (ReplayFast.packedGroup 6 0xf9a4fccdcd139f4d746ab488fa672292c1e5460b8b4e170e60280612c0a38e21f3ca6507cd15eeab196871bb115c6b1b8dee89cb002c05a95810e62038432b839b110a13042728a61294a076c04485c289cb002c05a95810e62075c0ec816f029e00ac08380dd01c603ec2d393ef1809121615094a487cf5af46fc8c771b023eec7e6967319ed0d5e118822b1d7d0c1e24b8306861b0f9c5f942ff8cae130461f41f182be0564689412582be05946b140e18cae002c05a872b0aa6038430b860d07e207a2070c0b5001646dc07086bf0de603041c78395024a06f4272858b0c161a82092c0b5001646dc1ca838f0e56183407080c11fde453c35f86f30cae130430b837903564524305922b187d038637980b500161cac35f81b709ca1a8430b857b0cae13042a98555229e46dc060888f036a0d5c85f83b30762596c37080e1020a595c4fc40c1816a002cac140b5816a03040d08125016a03040d281f1139d0a76219848883e3049406084f5016a069400581a30912154c32b92c527a2195c05a80c1034a049427a84890aa64b149e086bf0016325c39681c91812123c30986f309d21a8408b835b061a0a7491991850c42068c53d86e105fe1212092c0c1024a05cc6e284f503e21c9c56385c883e302d4060812514d605cc2ab84e90ae244946e287ed09ea1bcc0f885c8958f03040b9812514d6155c27480b50ae244943f68a3d00161bcc0f886c70682068c1e341f189d21a840f8919094d72b1c535800b01821c9c363812502e628f41a083c6958f030405a81a30cae049405a800b054228f42d881c9274e0afc1e44125816a03040d0812494f706940d1870894d702d40d180c093f3195c2608a65141207fe6fc8f0f05e63d7a092c0c109ea1bcc35f84e90d4202d40ff835b034a002c8ba81c906f2154c32b8125248e407461f4125818202d4092800b03464f420ffc125018213a427a86bf00161bcc396860d0d4217cc8c285ca824b002c06086bf0dc21bcc27a84e903fd030632b812513f232e40604a1f992a30142d3935d1939197632e8e0093f34504060492194960f32060c125016a0a845fb80c1024a195c92791408b87292cb2f4265ace2170c30f420fad7a4c742d340c18cae0494005924f01820a84aa380b5263e454438d962314ca3eec7e78c0d0bca287a060d14d0cae049400580b5039228f415080c103560f1c1e48a4b11060afa060c2650cae049405a81c92a8e071c0c48187263e06f432b800b249e588c490820f18ee36046fc8cf702be4b4406083bd1e75083e2d2800b0fda28f42a086570966083c0ba8a4b244a522c36383210c1a3002107c25b079627f41528a6b041d248675d856f1241221621b900d13f115be6168eb708ca3aca132c0b5032e09942d8456dad7a332a131c0e701da2fe2092c125016a195c131856f0ada1b5627f83f10981098e05a812500161b5436e82630b6121c65b4932a8e532aec558857f15311b5609286878cae4504260426383924b1c1e54125816a049436a855504c61b7421b86bf00161bcc34381a703520e3c1ca83cd01fe092c26d8c0e8d0f1b7434346d5824a098c36e80b500160724343c1a7078d182e0918d50824b1a1c1ca838f0e52182c13186bf016a1bcc2d8856f0ada13fc09286d505ae16fc0fa94308d0f182c13186dd0d7e1b2c05a800b21aa33442b7856d09fe17045328d811dbe31347af4663ab8627f2305c00b016a072413186dd263e1afc9d383cb0496390c11082a5078e0d9c3968cd50e7a2a840e39623101617640bc870f0c1637ac87585a50cc621c47fa874d1c9a07743cb87eb07060e1c12a83530d0e405c563460b801602d40e482630dba1afc9d383cb054a0f1c1b3872d19aa1cf42ec817904ca16945ff4265831602d2131c0b51966029480e860b0d7e002c37986e1220e099453d8729071e0ec409281a9033e136c442826309fd29ee05a800b0cae29ea132c00b0d7e1b848839121196602d4052860b0de6195c673838f076e0ec4092819f110a102c998826499cf1afc370901d14f7069c53d83c89967182c35f80b500161b842d8856d19660ec40de4cb38d7e02d4379860b0b6215b4092856f09fe48ac00591070e5a1834a4793310b8d182e35f80b50016195c0e493a70e5a182c66a81a719653356aba92368c1702d466a81a9016a335400581c9034e182a66ac6bf00161bcc3708cd509ca13c40ff4cd580161afc3709121016a0724396860d038e16ac38281bd077a30940828c452029334686a872d0ada48da665d1ef2151331673e8dab05e6396265ec1ad079132e621b85f9048e3fea659c3c914f60f1a020c0411f9d32ae46088db041a231a64dd0db26f1302622785b09777280c4e6836d13ed27866048f42854713d40db40b5816a3f7c15185b0939f575c245c4f50911121646a89cf139627844e888fd13990f9e07996a885470e6c05a85930cae0a8c9678a3d00160f9c27a94250912522c0d6847794960f1a1f3c5930de60f9c2178557036e05bc0ba8477090a074c31c828507950f9ea128bbb0e590a8e05a800b0cae154c2c983e70916132464d84f50546122264fc15902ca376264ece011b9a197632e8df89937195c05a859300160f9c0dc4c099dda1734799448b818a06ea1f3c5550aa61afc64d84c90736164c9d386f30e5a183430b92370916) (ReplayFast.packedGroup 6 0x310464686d5180a169cb5e91390076057c11490a88dab05d41269289188a024a32ed2890981196e32b84d50da919660ed9417023a00da1ebc30d1f4231f46c38eb71e7e33ec0af8aa0801f0f5c0d6800e8c37169c4e6969b0a4a1972007c61b07ae1fc4007861b0ed6287c64a8a0313d2016c4f1865b2aa20dc41cb8393140a0754290895713b21964a5b8a7f14ae57ec520807f14f92816292852713de19645334a038c3645d24d2c1cb07951fc690c86388e4736047af8a4f1dbd186e1eb800f0cae0ddc2a7861b0e861c8c32a8639143d1dae50683d7980213d4563800f192e2fcc2a786570ed61fc41eb8fad0a4a149c1e581cb13de2cea3f8cc7b0c1a087a1ebc00f296a2b1c64b8c0109ea2fcc7d683cb072e1fc41eb8fad14be269473582a7143526967d68c9f134a28123f8cac7192e300427a8bf300c23eb429081d11406300c62643d79d6e31f471b83d720851dae7d68c251c7230146158c350a4a1dac4e687f12bcd30ae0308c051c7230d45b487991856077264bcac709163002563c6570982195c5ff8c0109ea183c64b8657001e2b1c2a7861b09aa0f2c1c9838d199614a408a8cb30d41332e27a860f03aa40ec0988cb3a6623fea30dc7430d8a16b41da87328c1f183c30d848e958f153c56390b4991b313479d8465188d31ee2d6907498e739ac6238d572c0e386a633c6c52905300600781b6943f074c29281d8801f003c5f981c50795003e0d3800e93a7360476f8f5f1f3a32346fc488f9b12274c7b1446f8d46405a007cbf32aa2068c5f98c3f1802076c5f9830d0a9a154432b8c510982041450f888f2cae11bc0074c5189aa49f2601c46f1805313679d96852d7130fe0e083ca98433d0492496b8981f37342248e6a981b07741588797046a4364628957119ad30267938dcd05e23c6a600cbf303920f2a5ffc0fd2a9d2fde178844897e7153c563c65700160ddc3a1400380064b4a05ec0bd054e55c2550c0972d4111be1bb8371072e0e4c32c846e94f736049ae8df893d70274b16456f8ade27aa510cd331cfa36acaf58e96911f27e47354659854e19644478abb152e46cc5484a1b9d7238442ad8ab0940b311c6108e1a940739f47358dab1d523a8411a957e93d732d49028c2c93d33cec70d8e6b1aae042c4f3c0f527dd279671c93210b4d278e7598d8113d238d24ecc05b1016255c0ef879721b235f49ae8d1f23e2323a4abcea91a6639f47598e110826255a4eac45914b61224b0384f50b4d274e16e8ee4939b3f347ea8f40911f29fc1538abc908336047ce8f5f2bd637e2395c4210bd11c16b288a7e898b13147e48c7b08c63ec2305cd072309139627a92cd036d13162628c6708c231ca262c46508d23eaa242c60d0c260a6a18cd2bb230a0c6222ec45d01ea03cc79b445d9cce03dc75743e781ea039c67943d782ca05646ea43af81ce03b45fa435b86b60eba17fc2432576461488842a1ac7e4b82134d1f1269a30720ffcb270afe2cca070d06b0cc9030650289cd140627dc59889e2816b5004ac08afe808f195c00580b50182182c13480e1001613cc02381ad0e1202d40d088e703fe030432b924f07ae31c2134c0c1144107fe02380e1016a002c39895810c722bfc0ff40478182195c272914d001602d48a380e105fe13cc27a80c10a82195c02384a7086613149278089111e0de41ca838f14960f341b381a311ce09a40fc85c884d32cac2d28aa107ce27944ea89e704a23cfc7978bc508b9011e00580b5228e038417f84f309ea030438d81730cae493c52d82a10aae037c207848514ca011c0d18f871f5a09a44e9448591ce210217fc0e10182002c05a87312b022bfc242421f886e503a060c0b5001646dc32b80c105fe1afc10f83b70dc1030607082ff035e002c05a872b0c1a038417f81ad0e0e030430b8657079a13d491885532292490c0f48c7085ff038427980e1018202d400589d90e56183437986bf236e453c382837909ea13a464b86a106b60bfa4f3c9d5054e0f9a4ecc0b500161cac30b85770c1a1c1407080c109ea325c32b84c113af35d443aca651f9507fe0d081d481c303840ff800b016a275c43a800b016a03840ff839b13af4ce48a291a514c2535a43ac39523490f5e2199596843f03fc1258a1a83ff21d41eb81ff13ae28820ffc1ff01c203fc5fb800b0cae07fc4eb821f0371275e32b89d708664b140ff49d7816a002c39589d70c2e42424ebc00b016a03840ff91b7076606e4052942c87af03840d489eb0016480c32b85932a8e29941eb41ff90ea28840ff43e787ce279a4eac9d713ba275440989d89443195c27241ff90ea0a8432b931301c227ac901800b016a1c6c43a8657249e29940ff85a690eb038443a8a0d886627ee0808657099121d600580b501c21afc8f9871b236e453c4f5838f0e7a0de44f789e71442283443a89fa94d7299400749efad06504c9ef49eb81c2002c05a839b0e6218e40ed41ffad7a33dc7dd8df91f9a3cec07491da801f07fc00749e981e65812490c0ed01750f9e4f589ef102627a2070c3e70cae0384272ccb9228112161cd848487cf02d400584e507ce562c8d2460ba28e34321f3c65707ce002c05a914701c234321f3c0e10cae493c27280e10016195c1f395470b16182c51e90bf035624821f3c00b016a451c38d84e501c2195c0db915b2a8e)) (q (ReplayFast.packedGroup 6 0x153400783b306b6148c1e083e70e5a3ffc37985210a4a147422c83bd061a140c64883ed01de06c40d6923681df195ca88880b03e603fc15f8c4f044a092c18789d32d7a03bc3d041f3ac46170c0f943ed8c2e1834a4f40efa2fa12bc07794e287cf0d6c29085250a3a116400783c1077a0c3428183ed0b6a163c8cb81a70346588c40583e687db0d6c290852508b2003c1d983c1077a0c34281891b03a6202c0d381ab2c460f9e27081dd1d6645ec2b7435b801e0f041d98473061a0d6c1f683e688e71b1439743ed89ba113ca5843e7801e0ecc1e083bd0a06076ca4d8eb91f4637fc7b183e717ed0d6e00783c1061a149c1ad89ef14390d6e00783b302de07640d1854f25110c3632b959d001d087e73d8e5705de3a520f8c37b165902f68049570801f003c0d580bc83d30be454840bd97e6003c0d981f1001e02f40f4859308e507c632b96a3001d07a6294800f017a153cb4c85250aa21354279821f024f2e945db8bbd175e04160769604817b003c0d980bc81df07c486c87851afa04ec43f810f1a3d02f60f48437001e153c27980bd0aa203bc699969b1b5503be00784f1017a07a4279850301de0ec49b48a1f05d659a403081f108fa11242b840ef83d2153c05e81050cae003c2788551086e13cc1e581d1061a03ba082c437001e13cc27886570aa2075c1d8810501e603be2d384c11016140c27281dd07da1e5c3c284b308c637bcb4d8d72817b07a4007854f09e65a640a484f126d202f47358e111d5234cc73e8c2d1d42042c0288161046a03bc208875a817b07a40a4854f26d202f2082c4f30cae0d6c70d8d572d3a581205ec437001e13cc0b784f10cae5a6429280550796072c18680bd09820414b2b8093010608941238126817b116405e435b88b231ca093c1250fc20c34391835b017b049461080bd055a0aa460640bd824e016c0ee90a90f322da430d841119d602f4634461b9c624d7c63740bd8f2e1e6486c8b690179170e27081dc8b4f1164272c80b0a0613947358c2d01de07ca272c4e51b9a13fe62395db1c35139607984ff09ca077227fc0f31a26365c3b38c1a89cb1e5c3c2887f0276083c0878bfa89c31e5c3cc878516d212cc9c0820f194112ce605887f183511f603083ed03e607743cb87990f0a2da423e8d13041e302a23ec87f1b2e4d8460d44738a0629941f6c0611bf23acc9ab8e3487b720041ff43d78cae48ca0f9cd33185a38440f98daa861f34cc73e8dab1c96331416e9456843f49c452686a126f60c0c1e541e9801e087c2198657098211f4239847903d1087e00781b317e6003c27985a70356170a107c7970f321e145b4920f027507d6087935483e721fc869935e833f043c969400f833e069c0f981f5033e153c5f9800f035a0ddc0c289d70aa24a220fac19f17e6003c28e8525034e06b41bb81f303ea21d41ed8d7483eb147493e41f3833e083c21b89fa833f083c2a78bf3001e195c1b881f303ea13542a8821f09c21a1c1eb80550a5241740cf86f529a6401a0cfd05d023a10dc4e6819f020a006c126933b07960c3c1f644b19f5a2cea1f6c6a11c5a38645f443d78cae003c5f9854f041e07d410f81a30d0e0184532861a86b712c4854421f836e13d42448a0a83eb32e426041f386ee0dc4107854f17e6003c2728551043e068c94483d7032a0644a4688d90dea148c292851d0fbe12cc27f9445200e495c0f981f50b7e0f2ca18835b052e29aa1ebc6570a9e083c272800f17e60ddc10f81a30b6a148c3798885072a0f5a10fc5210a3a195c0db84f509120fb46ba85790c22087a1f6cfcb1f82104c1f644e5841e153c32b855109ca068c32e44e589ca13047fd860f048e461481d4687891213d4628461b94f63aca107c20f09aa15345f9800f0cae069c1bb861b0aea4504acb8c708c37083c0d685510a9a153c5f9861b041e15344fd420f8a9e1e4c29284d517e6003c10781a320b615d434383cb243632145f74687a0b65a541ca949b17d9083e2a787932d322fcc3438c2514b6301403085a702be096c10781e70bca1e646098fce8f272fcc343800f0a060ddc6028061193a05643c981a3149d1e4e52d8c051c7227543c94a4fa67a169a3c9cc710ab230140ac8e3901321e4a1edc559200a06dc532920307b5293693890b9029503c6078913c810b03d404247178c7e1c5a3b5c15f0ed5286e376940492fb057c4be4a0d8dda51da502c2cd2d15280e075962693d3059cb1449e582b258aa4d1c6272845046608c89a2924b06b4492498f8096263a197c231065d278e208899c93b31bd4ab749cd837e564209ec15702791f7e26c87de889b089c9e243e9889a0fa24d3c245040d08ee11d8a4c92af0574ab348bd89b2269a428c64710a11fc60768c788ed703b488b46d596be12ac5a4465b983e099c70945e385d602a21ebc371036e22f481d400f8a060d9c00783d7034606b41d883bf06ee287ca8594910a9a13d432d806109123eb461d85d926d257a4175814901aa303c5538a5f159e0a9c6c285e31535196e36a8a1e87af003c32b854d0a9e459400783d7077e1b546128c050cb6069c034904513c91b5632b8bfe8c37169cb4d85990a4a186c6e6465b8b4e30140308a5b2c0a541471c8799037e53142328a7a87af153c2a6800f02ea0efc32d8c9529760ddc1d88a1f21f2016c0d3810507ae) (q (ReplayFast.packedGroup 6 0x1a9c1618bd910f90d4606184e106a2062c08b8f8e86a3030c0c58193230635d41a88fd9231d0d46061818b06a111765688ad727fa2b7a1a8ca311466288c4ed89ff13da045c35a862b0d4e193495542b386de29fa08bca312a2a276a061c4e1022e030c47390e0818713845538e891f16059c08b81bb037201a43cd882d01861b2c7c581331eb6152c8768f85081e3ddc08091352599030e0dc81bb1c4e3a2415988e700d21e7440f8f8f04b6136c32b835108b2030c062952515fe0e4c0ec80dd27ea0ae452d858f1f0a117420784ba86a347ec2b8839303b10ace0b38bd92802379c0878a311466288c50789db13fe01a4353850704a61e5c451925a822f148c0bc8aa7022e1d9cb268705058a094c1a987e911420acc7fc8b9885673fe45a74117954e1384744811700d21e6c4168799107e3e2c0b38f8f0ade11642918b8502f216142c088390bee2a9c5ec86a305662dcc59a8b5f15ce133c3578447058a21f438b42b38d46195c034879d0f8a2a9c35585a706a2210415c8f2121ee03cc1598323046e49543688605110d2106553929316062be241cc4e11d123e2c0b384db0d9617de876854b1eee103c20a8fe11f01136e3a18f94822f13842b7852308b22a9c7448f8b02ce17dc13984db022e0684ac78c5f2c4a33822fbcaa71d123e2c0b3915b19c2039c0f384db0f3206845b4938118bd15be29184e121c22a9c0bc8f8f1f163a240b380690f3620b42b784c11f0a20e43658f5a8adf01a43ce87c503fe57245538657175e1ca415c8f2101e60acc114822f1e024aec7684523831a148c2708179154e45248a58a452c823e14b2394b9298217dc16291bb0d4e15ba41cc7431f2a3f34b2394b906d65302291c4e109ae59045538f8b1d12059c8c484fb23d20fbc0d0940102663e0481685231bce435c43344e189c22a8451085ae8e2f20e42b545f794be592453c45a585f22c022c7c393110a0f12270c4e1230616ba270c4e10b5d15c627295c903fe2ef417c857f160113862db8aa10372169457f81bb0b323f7c2fb91fb03a60de41cb8aa70ae213842c745f783723f7c57f81bb23f617dc0e9825b06f20e5c2728aa50b1f163c59a45a58b5e16dc37a8393154206ec0dc92e11fbe04c415084d70c22185c22a82cf236a47ecb09942d078a21041e444e1954e13842d286810e2d2ef658b8b4905f22bca5dbd51107892ebe5538350974b0b9c3e6c7cd0df92c0e35585a70e220d444538a4129aa2aea57ccaa715ca2b245738a47151618ac0214ac795b615fc5674aa7958e2a9c1b790ee958f2b94564836d148d2a9e53e836916652a9635585a4954356bc2d747538d4e0b143a94a9b810e132253dc2db2bf529ae0ae81691b3929960b281591ba5296e0dc81bb15fe05aca00839303b20f1419b833b0e8612f48fd469d8d2e1a7418d4a4f821e4c2a526c37f06a9136e26d84fa948b113c2604a21a55e4b8250fca5906de2b2a505c2cf0d861a824fec5db1659275e20b8fb493ab16dc8a449d381ce516a4e6c15b1b4d246e04592469217068428048afa7fa2cb2456c36b0591221619c8337012521d6ac391c290830ee463a95288fbf0dac1b68a448f831aac94086d0833b06747ee4679831a15e22fbc67926124b8225fc5f70dbd12f625f84bd012519e68c492e1208e184430b80ff0bd619e23c9c0e71c551d9e95f8b3489cb1394599472f9ad23d4c16e8ed48e47184430b867a86b316b40a4835889cb13945cc46d5872a27f418b823d07951a1e5c98b2f05f22c1a32ecaf70b3e2c0230dc38d03ad02b607e80ac83ff07fc58b45cd9be638042e68dbe8b8718ac2b745a79666295ca6e8b1a8b4b1c544538ff50e9a1694a9c86010e16291a2d2d5191665163e5738a7f161a2af431588fc8ae329f45cc8aa51666541c585456f84a61d4a291c0f301da310a28ec433275d0a76217829c89cb0be458544e1972229e45978b31156d12ce39c9550891b1fa4457447da12e0d3412989ca888b1bac3599171216d0fb644e8253288d0c3e7fb91de861b22b488c42d7a83a51420f9cb2906fa2c0a007c377001d049e9c092072ae103be02987c0803718f457c400f801e0ecc1e083bd03e6597c07790af20020ad42a68551003503be007830d077a0f041d980ef03e647ec32b9353024e1494290854d0aa228ec771824307ce0c3a093c00f077a0f041d980ef06e207cc8fd965f00a6051c2a684d50aa228ec15b8ee301ba557c121802d031214a40a482d7024e0f9e27a85c8824f049c35041f381de003c1d983c1077a0c3428181f307da149423983e687db29947af8eb31f3a37e48f78bf687cf29947af8eb31f3a3f345f28cf717ce05948f781dd29361e5c3cc84dd29a643645b4942d2ba231dc1add38112164d320f9c5a506e2003c1d983c1077a0d9c281955121f2287c0d381a32c4607cc2cc85251016153c4208a2104b6170c36a84ab0c7e4e545ae41f383b627bc0a48b5f14ce2c6ca958af681df1534077800f00a607cc1ad900083e7003c1de83c1076603bc1b8965f00a611140f995f7139a52941adc551056d07ce007830d077a0f041d980ef06e2195c9a9805303e6149429085510b260adc771863909160c3e4058c93044a092c12189d32d7a1f841879693215107ceb2f805303ae14a40b78149056e18e406e965b0b261234b0881b681df) (ReplayFast.packedGroup 6 0x2b9a1f4c5ad16be1a0c5c9864108a2096c39e8b990c4616a45c084470b322b9c93f83e9113a41442b3856314fd1b6e37790548d071144abd825a88a31144307c59506ee1c32228c6830b321144355860f16ba2b441b58a670c564aac367c64516ad183e22885990d06183a345c34307260e5c6158b0b115a2a42307c4d506862a9c355936b115622a4421860f14fa2e2c12985b9258255f45a3460fa6d6229c3a688a910861aac3678fe71a1a15f48c58a5e8acb1894a1d44518b5a11445cc455d8c8e16e422386ef0c56094c36d8c0510d222542ae944c88a316b4573836b16be16a45c0844709aa1a0c2cc83e90dfe226c44a8843106a1594345957d169218a453f8c0517190fa64da84d5068615f4878927d07e23fec31b9141256e0fa4099813122fe4cc421b80932076031430743e989aa49f41f8863722824adc099917f086e024c29080c507d2183c2478451200d159e2b38685113e513453f46838d461a9457286a50d061b2c2d6859906861bc426a8ad115ce30ac3259337148e2be456791f726d5345631e8a209a271a8c3559284981b1ce42d88c0c9a230e0435b94aa90f71b0426a86a08e9f0fe42dc86ef099e111c43d932710d220443a785fe8ee71dcc9734d0f8d4e3fe41b791dc8eeb1dd4ab84d0d8c561bf241ec6411079342607584991361341e0ae920c9a0750040da4d01856e447a606c38f236d14661fc8518980303b49f840ab815648825d7cbaf1802303267ac4d528fd33ce20a93f090970f441ff46198c26186433a45499096152258cc6a306da414a0cdd2b903351c4e38991b095eb2bd417c8b1899e31b249524bed97da33b2176c6a32a2e226c42186e90c7a176c17693ac99db1ab431e94f299cf3dac24d8cd88ea70dac3a9448d8c9a123217bc2c305ed0cc60ad8330962303ccb5743018d562c4208cc301023133862bf9069213e1a04220868b295215922b6c05b0ad9196632c81d885ef0e0417b44098856102266ac40f07bd22f601a88bc82371ce408d45198b3614621cec62b07390cc61158330802708c400943db87b61d2a668c07700fa1322665c10308664332467c36d119d331635c95e0997301f403b84c29967073c8f644cb80fa01dc26544e1838e138264ec1cf280132063c5892898f732041788c7a992f1cec4b6c6510cf508864b68220954b18bc1d1431b954a0c6a648ce6f05e6394a644cf09191237b219bc08f01220d02190c395066e1b1c1904c8d88fe4b2a535c421083e34f2532c55102ed27365358a65139a39da642c00f008d2e5e2d893a90b69292e51e8a4a864353941904a358ca216d24f8c9f1146a2684508419b972e066c01b4b118d622c4263ec03b007e35ca63dc2f51ded31e607a937c98e7067c71443ab98e60eac6ed82f31df131de63b8f3a8503193414046318c621c1a63bcf33199a3cbc7758e1a98eb105420d8fa8982f08e460b4c7387560bc41778db898e317b48a04c6f88c657ba62fc54721a212e2628cd091a820bd46ac453b89aa14ea588c6ad1621308613a8c2092db1b244b64c4d82e246824abc04d12ad000e02687970f361e140018758988703f48144c3b82920e4c0ed45f7930217da4bec97d1d56106c74d497d883e106474e41639d561b34758416192fa058c0b0422384460884016808901b929ae0b38a6a986b1b2461a41619cee05840b28d2c986b05248f587be985b013c0258cc29857096c5738ac505f22b22612cd011b39308613c8cc29837091c1034c13995e39fc13e8e50981f135c27d4c0d9f1614346f347c58b5e1f12602c2530dde510a0a2c1452c1d12361bf848d212d2ffe38d8bfe8da71a943694c038c5e56e2600c5090a26378a5fdc5b90c925582202c03508090bf610683810c8a16e416186b517f621ec99387cf0a260bf25ffd0c3081919ee317867a97f719341c082c3235e540a5fbc62b1fe12fce795929697df189c153825104dd11162dc844497db45cca2a4be98d6a0c3a5f3c1db0fba07625f2caff24e62ef634c84fc977705b49394b258d561ad4592474f84fa46fa389d59911291b3e9b5874f23b112be31186a30bb61ab480b906d113a226c429885f1086517c2e9865f28aa1b3c11483f7095e1c4a5d7cf811efa142c6ef4a5b94b62c6a176d45505da141257cc63715f12e1639c91c089a316ec268887c909b213432f4b4f8d361b8a581c6a720a52be61f883a2954b506c1904aa188aa114c468803695373e346f4850b1f2921461fc885094c70ae42c688a504121764242910894b72a7c88c8af6949b194c15c8a458e824d2a510c5db20d9228e1f5961891031a9c8d5430f86fe0c3c440488787e24212442c685113e1c02420d1df1fee293241cc59b16b11f168708f948ecf0e0458347198aaa154c15b471794ba3e8a382c0e914c51b5e30886170ce91b4634d86e08c371a643704605aa1e4e521ecd34123d20f622fbc42b260a595a2f7c08f153517b62f785ed0125169e05f8bba8ae30d8c1b0826101a115be2189656805f4db401793648a473c8467082771e01138615c921689b7040c338960a87131b5c3504351a85a00b480840bf817e0da41b78a1481871c3427080c306a2460c76d818b073e06e457f861a86a3030c2709183170a0d4484a838903722bfc30d8a331446289c4f68a090d6a133c32683810e3222a451889ff022e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23540d88f3f265a06026bfc41d082e3cbc6bece731e6535ee0768eed009e42a26bbc167084642a26b3c225011202440468c41049a09147638eed03d600f47358c471e4e358466680ed1e86056417a8d671e7a4bfc3c5813f0e0e35ce2858e1b1ad7071c7a04d6782b23c9c62380ed049a3d0c0448091011a31047768245044a359c99e8d569acf3b1c01e804f09ea3cbc20e90a70eaa1e2c3d28707278e386c0d188d49ac7311c04c80ed25ba4cac46a81b11e7d35860768eed009e3d0c04b827d26321dc43d8927704220bac17a89e11b9a0cd479e8ad582ce2b526afd1370dce096a6aac0ad1999060670d8f410ab606026a8c303061658426a7c4352cad2d6e3cd832b16b535369018ccc9a9347ec6664d4183620f2227fc1a5035e13fa69cc4f71e5d34de7358d1d9aae04244f3420184023d0a600c4f5271a355a14bc1a1139d0a460eb81d50c720a4414b922c93bb3004623920313ba3332600cc011cd5204620a850d27e1196e28193f088bf3cfc623816701da077c3cc8d391e5e1e6c416879721b216645e38bc51a3a386c3de904325aa3cec22c846b08be10b49d78ccd2b964d3432782511fd22044251841510ce4fc432d8dcc9a3b068c69b8dcd2802140c2978d1d1e6534e620d93349a6f059c62380ed03be1e6c41688671e665b040b38c4701da077c3cc8b690f2e1e149f88929084600347a185c11a71341e79e8f411a6e37342858d071aae068c0d08c4701da52cc9f887970f32108c20d878516d23d0c79792d30b82003469cc8d5017134de79e8a071a6e355c0d09401188e140c07693f10846106c20a8f431e5e3b247994d37940e34dc6668d391a7b480c6234d39940e3cfc79e8d37199a059c076960908ca580479d4d378252140479e8f4102ce039c93a93ef0f2e003486c80cf09423ccc8cf91e8940f3cf450381a11aae34e466680e71a6d34e60e381bf1e825a9c6e64d37940e06846ab81a726ba373469ac1c10791281e79f8f3d02ce311c07681df0f2e1e6486c8b691a6e34d47a08d39199a025c9a6932b0942281c7974d35988e34dc79e81671e7e03b40ef879916d21e5c3c281c3278207246e68ccd1e4e34d404b8f1b265627947978d3b8a0614348f48f329a6b311c69a8d369a731e6c41681bf1b9a219c2858f33041e1164b104d379e7a059c79f80ed03be1e645b48f3b083e4e0c9f88ccd038e06fcb5f4d359e4e3cf40b38c4701da077c3cc877b0f2e43641e481a31aae4f9cb04935d001a11646e681bf199a4c6491c8eed098244c492e4d338f3234c63bd938c9a5b03d40738f3b003a3332695c1a9188d34966ab81a1188d2c2620f841308323cf47998b091e5d348eab28d569a4306ac1e64d1d80a228e40d08c47007203b492a90aa9a33106c20a8f2f1e660f4c9094a6581c6036a51ccbc902ce05940ac815f1e7a3c6c6e68d5720b6500418583030a3e1a823d4c62f2c2510961268c3c8403116412582011e5e11a48fd8c4684031164100824b049a3c6c1238ec7011a022403d87a90f561dfc2f6842509ea355c16e930724d2386c9e78dcc884b092c1268f1b02ca091c763803d04823bb4027822501123cf4b058f3b083e03d43ab42018496093478d82471d8e090477681eb044a0234044820104060b748fd8d57084a311a51bc4f521563cf2508c1ad0799109621282670ade10c40298a3b012657cc7358eed1e36013c0b280ed044a00e427a8f3d2156281e9f28f328cb7140ca0044258ade02dc01c8e4b1d7e03b4212804f11aa3b1c0d1865b140e32fc02995f31d9a059427a8ee12c7a10549f28ed8940f109476380ed0ade3afc13b84d321b21e5c29884f51dc11096125907d084a015476c8db709ea3b8420a850d180127de28687a293e31b9c7f2825a939708ac1168f64909b190c2ed884d29e923c62c59182850f1aec14348e38caa1cb23dec46520851c9e03681de8e0f043c17a81388c6309e4ae7447d85ea57e498c42878c920834a1b415193ee23c41db83b307360e641ca83bb071e0a941bc847d050e18c40a8912920ea183438387268c630a9483d86310e4d0546a8881510f7a1afc39e86e30b4e011c68e89f08f7b096c51689ed13b61ef451547278b4e272a23ec38f08fa0e6c1dd83b30c62169c39388e3076e30144fb88f107320a941bc89ca8b1304cc532447d91e227dc1d9839b07320eec1c78379140e0b1c045847c892b331c1798ca088fb40042d892c50b12169c23e8f8719ca2f743f28a3113da276c50e84950e9d281e47889f7058e0edc1cd839907760e3c1bc9129145a453451886230b4e11f43f488a113eb1bf44f9c6a304b5277607393f093970b1c23e87e91142272c13f8a37147252fc4ee49cb93e627d4a5f89ca93ef0e6c1ca8a0891e30e6c1ca838f140e27dc47883b707360eec1c791290d7e284402386e293ef238c7fe88f1871e0e6c50983bb1a321be41db83b313ee169c4784d19a29a0e6c1c78a1491c70e6c1c788cb07660e6c1dd8d191a3640644714d1b86d6230a68cc39b07320a9468d8d19118134766f482f31e09346e1ca839b118d346613f88da980b44b48b4902c97ef3a3c9a348ad87ee177c83f474f8dd22fda136c62b1a1a4fe4136470d80aa44ba37fc41b27e11bc635c874e8d07418c47545a9ac66159e1f8859322fd0fa622885ad04b61cf45cc83e90d4e) (ReplayFast.packedGroup 6 0x140c0fa4017823210140bc80c91cd6021402a8115002e059c0b28f3d1e360c14a05850302d240e42a79528802f04640e78f4106f2101400b81791cd6039c2698f3f11ce49d42ad87970f321e4441f81832bce160ca538ada89a704540b58e6b179213b427984f726863cf4797814f0907106c32d4119880a005c0bc80c917923c9c0e9827d1dda0f2c08a81191a8a21ec92e44059cd6039c189cd57268a355c9908e6a80df39ac0739504802f39ac26980171b9a056486c879724e9005e00b8e6b09a643643cb81791792101403784831e3604641898f3d0953059c93a4313822a4f6418986a0890743643cb93eb1cd501be20280171cd6134c86c879702f2039c06481d900de04547358d450a4a14c479e44059cd6134c86c879701ce10121ecc2f303d5005e73584d321b21e5c1ec8e6b01ce134c00b848305d643643cb81711cd602141a081dd02b2059c6e68f3d0a9e2bfa241d0d90f2e39ac202d5051aad0f669f58f1a84034fb46e6406f9e3605940ee40179dda39ac26990d90f2e039c0ee8e6b09a61dc43f9806f00e2059c0af96031e7a355c00b84f507c23cba0f5c15923e9060621584052b8d05a6219842f085231da042c08529da0602042c1eb1aae06040428f3d02d2080470d81c1039207147358dcd1e82333428580e721ea59920f5c0850402386c73581a5140d02161008e1b0302021462381a72a4d02160f5818107b2149c6e6815b03d60f642908f410a4e373428182011c3639ac0768779038a333404b80851e7603b4044809120824ecc10743d9816e28f4365848307b23732241c2011c36061c0f58181044a06fc4978e6b04c6178a1ecc1810646080470d8e6b01da0f34148c1a3139d0806735820108b206040b282912086311a148c291040207ac0c0832309063734508808d0122355cb4d85930a9e0f62241c201052207ac0c083230122149c2c98a112d550a46100845903020c8c79e8169090637342548c4705221e643bd93bd1422355a254d0431cd50a4673582910a61120e73595dd0302043c19194e105e63bb41208d5e87cf11fc2418f3b18f23cba100c1eb030202240488e6b02ca0f9c62380ed04023d0425496211e76410c3de81df08c63cfc3cc8f2f0ef613dc9908d56895339ac04c8ccd010a2022100c20107ce311c73581eb044a58840e68f3b1b9a2c249bb42019cd60f9c62380ed007206040b2822500b642a46668e6b0112024482087930f322da4261820112d10f9e0c08e6b02ca07ac112809125963cec07a879f0f3a47ec02d937d27ca3cba100c4a91e7507ae735822503023ccc3198c4703d601443f880ed007251b20f5c3e70302059470d81eb1e6602240488f3f040233343c4880989863cea100c633188e03b401c83e70302059470d8f3300a208948549043082e0802319c1eb1a9206040b283e71c363ccc07387891e76211c79784110c651e2664d879e8c6706040b28051044a52f21f3c18106460f9c62381a707990f9e3c481811e6618cc6e6815b1cd60f9c79f8051044a00e407684691e5e28dc4e747898c663ccc0d487891cd51fc620a84111e7a13c47974789988e37340c083230f123d040e48c09034a48446ab478981da37342898779038a3334250934d0ee21e24b3281a51aad1de60c08dcd06463024224463383020c8c61f41eb9e66060419181eb0c6630fc70d46339cd606040b28459064608941488e6b2086077c62387970f3a436440f857b1e5e211c79d9379265e33340e68f408af7014401f841121510a4673580e7134a33320f5c1eb08b23ccc0c08bc91b9a056c73583e71c3615ec7a090431e2a311c07a82911e7515ee0c0832308b237340ad8e6b07ce386c2bd8ccd03a20f2a2bdcdcd01ce4d5c6e6810f00a208942868f3d25523cbc60084f50ef2355c86c857b07ea47c21f3ce6b1b9a06041918225011a024450383e71e82071c0e48ccd1812039c05484490d96140c2ab43e79cd606040ad851307ce33340e28f272bba27921f3c0e724ea34cc1078d2483d739ac0f58c47007211647998051030208940b280ed07ce3cec23c8f2f08221fc470d81a503de355a1f3c0ed00723ccc02884130fe2386ca108f332d0a125c6b541eb88b23ccc0c0847f09063cec7978e6b02ca03d411292a883030894046808901223c6c6208245049a39ac0c081eb0c663cec07a8ec7007a3bb402790a902ce057c79e83e71aad18ce78d824d030207ac73582451d8e00f40448091011a3104776804f044a211c79792cb2486323422c84810cae18cc3298639199a039c40493a111260f3c28183df0ff61fdc79e87550a4e05646e648099e863ccc4f083d10bce4f541ef47a78342386a0f5cf430842107479d88471e5d060678d8e6b188e03b41228ec7007a0224048808d18823bb4027824d1e8608946bb8f3d03d6107479784f503021d8627881b6830313d40c08e6b188e03b40e089f883d7089478d824d011202440468c411dda013c1228ec7007a39ac62380ed030242a4735807102b2059c0af8dcd1e7a355c0e78457060a072c08a84f51e82386c57f892f199a3cbc2818f3313c2358c2508809080106067358c4701da0914763803d011202440468c411dda07ac027824d1e8608947938d61199a359c6e681cd037e386c04c8d771e7a35fc6bd815f1aae13d47978d630eca1d843d38791278e)) (q (ReplayFast.packedGroup 6 0xa3e0d281a108bd080606483cc830b05a46ab86cb020a005c51c8171030a373446981df26ae4bf43cd854305d64f241128340830b04549c44169820a06140b496051c35061606483c8820b03b40828c4682d305a422b81c482d303247918a7b1e35032600e801702d203240d8845e8193355c064825b02d2311c0768185038b4d746e6418582d2311c0768039003a005c51c88d727de5824afd810b1c3606ac79f84651e7634649f890a90a060caca018f1a82d306b40b481a7209105a600b9202820b005c0b440c9802e0414064816981ce33340518a64819304140648e1b035a0c4a082cc4701da032470d8169036204120b4c01d002e117c0db40c98a82005c5e481ab0346355c9ae8dcd247247345fb401d802e00742818f410a163734a0085410192311c0828e1b2806348468340c99e82005c51c801d0a06142479980c903be1e643bd850b1b9a50046ab8541052e06a468340c9802e03d40738f3b005e333200ec017003a3ccc20a89dc810b03b40738d4d188d00762a080171446007451c806f010a373429680c91aae05a470d81a90356311c79183c908ae3c6c16d8d2282d3005c5118a3900de02146e6852d0192355c085816900da43ca0b4c017144628e403780851b9a14b40648312820b04146ab40c9802e2f2482d81b1034a478c9a18f231c3647fc507408589fe05a2037c78f0f0a20cc3cb87270a8d00767a080171e7e341c0c293591c35005e7358017199a01bc6e6801d1e7a032462380ed038a3cec0428e1b038e281c7a0850b0402588423c86ff1e5d080600e8f3d00de373400b8ccd010a386c0e38f410a1639ac0648c4701da33cc7994085802e33340e28f3b1cd6032462380ed010a2da400e8f3d00de37340ac810f12d21164b108f3321ea4c2a0e2c0c9010a2da400e8f3d00de373473581c51c36352c69d966e838b007479e841f1cd6032462380ed00de373400b8ccd038e3d0428593f0819303240e28f3a8193005c66680c90a06007479e806f1b9a143479991e91e5e02143fb962126ca11641e7894e838b03242818017199a007479e806f1b9a142c7a0863904e6074479381c71c3639ac0ac805301ea34740ef81ad035e1e5c79180c30fd60d143878384819339ac0378dcd02b203243c287970522005c66681c501921e3c419801d1e7a01bc6e6962110ce3cca0e2c0c90f1e20cc00e8f3d1cd601bc6e68159038a386cb378f3b108e3cbc20d8546838b03243c788330f16007479e8e6b00de37340ac804d140e0f9c0398546819301bc6e681c51cd502160378dcd1cd61e1c04280c9038b21fc0cf87a71aad03263c380c91e4e01bc6e681c505ea3bb40428799003a3cf47358159002e33345e4850d1e6618e4147829504020a463cf8f3a840348b4b1041c5803a3cf4735806f1b9a056400b8ccd03d635cc09f40c9803a3cf40378dcd002e333473581c503a2386c4f48f40810b39ac62380ed0f3201bc100401d80de373400b8ccd010a032479d801d02e605d46ab8f1b052218d49718f2705e63bb414984d310fe074479985131e81134e07e9464852301bc6e68d5702123c6c73587870f0a1dec3cb92e51e460a440768c47034e0a5e9908e1a852301bc6e693ed1cd503260378dcd1a6e39ac07a806f1b9a056400b8ccd01923d040e381d109ea077c3cc8b69197a352a064c017199a032470d81a32c9d03260b98e6b00de37340ac80c9188e410c2318404819301bc6e68017199a39ac04280f92b26400c2178f331e5e144c9c79223033d01be00b8ccd1cd602140e581cd1e8201bc6ab816b019234b400e8f3b1a823cfc14880f92b26400c207842f1e663cbc24b83d108c212d440e87f319a90a4600b8ccd037e386c0e5806f1aae0324735816b010a007479d8d411e7e311c2328c3912d103260378d57002e33340df8e1b1cd63cf40b382911e76032462387bd20863cfc2318d3881933cf41488f3b083e032400b8ccd039a39ac0378d5700a606bc9f88503016a06b406142918192005c66681cd1e8239ac0378d5702d6014c04280fd0126103c2138f3303eb14249f840c9802e33340e68f411cd601bc6ab816b00a6021407180f501da024c79d8c47084e10b47998f2f0a120f443fd845923f501be73580691cd6005c66681bf0e3e386a00bc0171c3639ac073806f038237341488e6b002e386c03781c11b9a039c06481a5139d032673580171c3601bc0e08dcd01ce0a5c73580171c3601bc0e08dcd02b249d43cc8b690192039c0fa81bc880b13d4797406f802e386c03781a3079101be00b8e1b080a37340e18f41019239ac6ab806f0f322da41e4847d81ce06ac0d38f3f188e025c995876b1e5e12846be44059cd6005c70d80e705220f220fac1a5034213d479f8c471e5e025c995416990fe355a08cc10927cd032600b8e1b1cd6281c0d48c47012e03247a081c91e4e070c6e68f3d02ce039c0d281ab1aae3c8c084847d2b9e40ac776827305c2518476340c99cd63cf40b380171c36281c93a879721b2032498d8d2a819339ac79e816724ea1e6c416879916d21e5c86c80171c36281c2be80e7178e2f1479d81a9188e025c05d80b92c4a4d3431682510c9e12844078f330836109c2a385030815005e73580171b9a05640bc80c903aa04640738169073607742d787970ab21e444f54169802e3734735815901ce) (ReplayFast.packedGroup 6 0x18fc93f88951fc6064450e8a2b216e12bc2cc825b1416138a0c8c105141e27fc311927f112a3f8c8398a1c831f28c45168623072a28749508a23008e2e1412d927f113a214c34a8a2a827b28b451889ff027a289c0828a0f06d60b14064862324fe28ac44d889d0dde2df431e85b90c46235c4698a1d28d612bc4f68169a03a096a09ec105141e188c519927f112a3f8c515949b216d04ae49c93e11465045e47e89ec820b27fc4ed813d14120b0c08b8197144e05e41b881690e7a28c4353836f0c56063c51681052572064409591b90e7216644af905318363fec50b412b93fe1a9c08b819714661adc31f812a8323289c3768a23181a3b6c2d984cf0d7a28ccac48bd922e1063e4ff8117032e05e4aea873d1462289c946957b142e3b6c581416986e2276c09e8a0913fe045c0c9818f11b2096c35286b102d219fc518836f0c560614169825f2572463c44c837913da52ac5194185806e0fac552416986e20dcc516813d141227fc12d83270586045c0c9818f11b228c4082836f1a1e02c495c812911363cac01b884307d656f4369413d93fe045c0c9819711b20b341b8918f071627b4309825f219243145f98a310d4e0dbc31592a704b628c451986ab0c9a04aea4d92aa822f045c1b98a30822f045c1b889db212a27b412883630c561be44ff8a2715f2285c6ba91b1113a2fec515411791b223c2082ca3101920de44ff838f1466041494293e10d6a2824a4e8a2281931a9c4ff40bf941e282449c837b203a27b2042c085017e3392042c085196902b6b47812a810b009c03d813d00aa32840ac805919de015c663807900f600f411380ad19d6032408b8c8f010a1dfc75e921d19ed045e02c8cef00aa32840d0816909ea329c4fb8cf8819302b46758057198e089c01e80551942056402c8cef00b62fe4131826b219e323c0b484f52bda33e2056c057198e089c01e80551942056402c8cef00b610440568bf904c609ac7b38755219e11a45b48c8f19f64b740d28ca6815b032464781a100ae331c113807900ee01ec03e8d2700aa329c02c8cef07a210446508159015a335c02b8cc708b24aa41ef80f30fea005c3c28707076e33a2064c05519420164677807900ee01ec03e8d2708b2457205fccb5015a335c02b8cc700aa32841d883bd19d22c4400b40ad80ae01546508495015a032408b80bf191d045e06480ad00ae015424a8cc7045632840ad8117034232d4653878d033d05a6208841519d613d467c40c9804e01ec064813d840e32fa08bccb5015a015c02a84951942098c22440c9815a015465082dd05b2323c67281ad034632d41319357194d02b602b8055092a24f4056811700aa328402c8cef0a1a33e428183230fda1b2c36186e1019233ac27a85c1257902b602a8ca100b233bc2868cf90a0601e4056411780aa328402c8cef0a1a33e42818079027a02b402a8ca100b233bc2868cf90a0601e403e8cf7022e155a09ec05700aa125448c40ad815a289208bc05919de015402b8ca1198e08ac0ad86cb06621f6c45a8116819333dc02a8057194201646778cc70456056c01f80c906621f6c08bd21d1969032667b80550646015c18e82cd12a20c5c1bc80230052032416c860b197d032616080c916aa32fa064c05519420164677850d19f2144428b8057198e08ac0ad8ba900b60b7416f8c8f0bfe13cc4408cfb067a32d2056c05519420164677850d19f20c8c36186e100ee219402c8cef00aa32842868cf900f2140c51286cb00ae331c22c80ad19ae056c115849507e233ac20883d107be44fc3fe40bfa01e04f2056c5030a1a33e436e8a24810b0b849344017802e39aa00ed65d118d005e00b801d1e7a02b462380bf1e760324042857d08ca285c24581bc810b3cfc00e8f3d010a386c0d28d57017e3cec0568c4701da005c51c84f11e5e118cb0440c9810a386c0d18d57017e3cec0568c4701da005c51c81ab1e7e1194b0440bf802e021470d80bf2c02333205fc0ad188e021470d801d1e7a005c51c8097017e373498f811d24d63d0479984a113a502fe0568c47010a386c06481a5017e355a064c01d1e7a10cc0568c4701da005c51c8bc903be1e645b480c91aae045c9c08d54822f3cfc0568c47003a3cf42348404819302b462380ed002e28e40ef879916d2021470d801d1e7a10cc5e48129037a03246e6931f1e8211f46aa40c9815a311c05fc0ed26b902b600b9203003a3cf400b8ccd019202fc0568f4109361284a4d8f3b1e6610cc92192910e3502fe06480851c36069c79181a11aae3334073801d1e7a005c0cb8191022e10cc96590fd017e57ea08bcd57199a039c00e8f3d002e3cecb42926b0389032600b8a1c815b021470d81a11aae007479e931f1b9a3334073801714724cf2042c017010a007479e801714720c4c0568ccd013a032479f84f51e5e045c0ef81ad0f3221c462341178192005c7918709022d04161b789da8193007479e84f3062502b6189801d1e7a13cc0568f3b002e28e479f87bd1a7902b600e8f3d002e2f2421980ac803b00740b48d56803b007400b80c9051e386a064c185003a041400b8a390192117c298879b105a43b479788471eb63cea064c1af188e04140648f23002e28e40bc81dd0f322da496e88d5079a269c1b190190b4d061606482010522386c0c283c8852305a46ab801d002e))) (q (q (ReplayFast.packedGroup 6 0xa4c476864703910a4e49f815b05ea098a0e4c6a306f228844a088ff058e23742ae82d9132507164b9896f12ea2524479863d06da2882001c0430006072416f82e121621b1c14981c5126a24241bd894885c325ec170829512110b861bf88cd04d6252216fc00300863e740e482df1ada01647cd841300a60214075865705c2207425c42e180aa37b43be938c85bf000c0218f9d00b23e6c2098053010a03ac02a8ded0392195c17082df1f3213d47cf850d02ba317a170c0eb096e206440d90d916d247c49c08e2f0342319216fc46108c63e840d78c6484c7014c042805900aa098a0e4c00300860722131d58d1be507260ad8053010a0164064827d052a2432064cf9d09323e6a054c25117f5000e021800300b2014c2cc82628007000c06480a9008655e44e440c9800601e403b807b00fa072447280c90086194460141c9819256140e44297965a24cc10689068393000c4bd83970086056c1c989bc82b7014c042805900ae3c2c24c8f0e8193000c1bc807900ee01ec03e80a9138e1a8c472839704d60e4c06440a9808605444b64003808655e44b58379211a22ac42981c90086000c4e280a905be1a9449840a986f226ec456862f0646222c45d80590086014c042804900aa427448a80cb22fa327c85440038392000c4dc88db04d60e4c59682f9127d000e3178379211a22ac42981c90086014c0428059000602a4147909d1226237c1db83930cfa46f44a140a98392010c054909d122502a61bc908d1156214c445832311721acc02c804300a602140248055019645f464f90a901520fdca50400386f24234455885300861a8c45682df052e010c02980850196222c1bc805900aa000c2ec907720fe447424c8df9089245f2001c04300a6021406583230c960de402c80570092015433e85cd0766056c8be90a903ba22c445980032c3a09ac1ce93fd12650b7e3258053010a01643e0828f0bb256b214bc3790c5e192c021909d11d20e74483829184d62302147cf5f09323d5a0e4c04300b2014c0e4826393de25aa0e4c70f052e1c3c021807900ee01ec03e82df051e15f446c84d7039215e439183b304c50a3e021870f05be014c042805900aa44142db81c90b1638dc7e08dfb1d6e3f2c04e81590932274a100d0b7211a25ba063c2cd2245010e0219615136a08041478291133e1be43a180c7052f0a5c16fd1050b5d0a5eac388d8818f18fc2cc8297018e569c38883790d6e0b6416dc8c70676007216cc18d2a15031e03b802305b215f446c818d2a160ed406381ba85b3229c3a6890111b2015c0298055031a542c1dd83b90b160c945fe42978b32441414b88a72b12261214bc6f9188a1d344808926852709ac466429180861d0412d4043851e1be4100805300aa1b2c14887430e4a010c2d585ad03a6062c4cf8623133226444c289510b721ab42678881124d010e37c80428523080414988d90e76014c02a81d3031a062c148429580ae014c43c42938e760a3c100859906f223641c68393072e1a8c06486ab0e2a229c7fa874d12a20be438588ee8193256c48b894712060b1c31580c8851f0a3c4d6873506ee165c10080770046165486288d9018e184c1ba81bb031a0a462d7845112a10a3eb3a89ac84d70e340c5950a84c7349c0dd422785f22462100c96b0402089c4c8825fac7602fa113c20100b20154113859b04c62612113c60f040201644d68999273e26141fc82271f6e258488984ab04be096a131c6c52629089e4cc8447044e4ad441d8853114a17648a0425f8e6e267a113c05300aa05e4a4380be8403014c02a896b0402111c12f859b044e26d212fc9b5130a1c34029805900aa183c46c941703aa062c98a9633220a254435482f90d15089e83984cf114e20dc46c95330ad508064c8858b11ce063446c41c5a9861944029807b05720e648b0419189ba1bd436086a081930db4064418f91424e5a09ec5b9110104ae93f91670da5045e38d923b0dbd043612a86f0820b554c29491a4819356dc37e40bf8c1e010e4ff8105141e032451980bf13da28c41b5812b008502fe5188117017e0324519810d149a096a086c62f142e18a40828a0f0dde235c17c86a30d56282451585b90c8a27fc162836b24fe22049ca889d113613342cc880d10a61f2409e85d90bc2177c9c283472b4207e41ee84a728a20b9c236832d02520434513875b01c621942c58c0e827b210c2828cf11445045e0648a33017e23642c98ffb22820fc412385d9143a28ac83b8a2322fe154425e942f18e1032605f94c313fe04145078a09058e02fc518836b0d4e03240958117027a0d3c7ef413d941228c40828a0f017e0dac46c862f1ffa096c992832713da26845154117946202fc0828a0f022e04ae31589da822f28c408b873b07322e5c8a340c9820a283c1b5837906f627b4a40873b13b618ac5cb8105141e1cec4ed82532b4a28ac2dc86c514461bbc2c58a1d0c8e298c4278ff51fd2216c21d953c817f28c40828a0f145a188c06489ff058a0dac09e858b031e2824095927f11fa064444d89ed06f202fc3e494ad04b6011c19382e50252303a0c8c36b0dde49fc47e8601113622544f687cf1112402c80e8399295a51cc12d8a2323961ac4369850723a104ae0958a08831f04f426b858b0dea28c40828a0f145a27fc1b5862311ae234c46c818f1466) (ReplayFast.packedGroup 6 0xbac1878ba10b7a16ec2dc84f5179e0c745e082130f5e1eb43fb87970e4e0f8218ec311062a5842189cba11aa10c3e5d08bb902be059c0b28159175a2f545e58bb11aa22ee40ac8bb102be2eb408a816717aa01c42dd85b915fe24bc28184f517a24c3c5e742e189aa14e429f854d080d0b7e94e8d0c85b745fc9f2853a85b31d8c3cf419b81ea125c00241998332066a15bc6ed088e20f200cc01925bd07fe19b8c4082d30b6439a8b3302d22c8437c82d908b20e6480e873b295a096c58d8b2f03fe1a8c15b956c82d305a435180bf163658ec8868b2685b3407416c87310b56183c16d42d985be0b641bb950885b30b6428185910b62451a16fc25f05b72c9c12d8b3316361a8c88682d9a22a2c8215bc62510be27f4a1d42b18e762162150c4cf0b3a111214cc18d11210a5e1b39394852b107c2118fb8852705bc08d429186d20c3a147c2550ea5000e0018c04851b000c478418580060612135c0031a01066e001819a84c7000c665425780061c62113c003110d0806001857083bb000c2f6419d800606720eac0032a25072600184be8187000c06141c58006163a0cbc0030541034600180d082b7000caf9411b80064162088c0031f4d038600195e88197000c80340c98006531a063c003258502ce00192b28127000c271408580064a0a040c003230501f6001919080f7000c0594079800641f203bc003056d0166001902c80af000c7954055800640e201bc003006d014e00180928087000c80a40298052393c6484029984a3682013d29b0519007e32084ae803b18fc0704003803e261400e80271322000c253896b088e20544cc4027803e00743878028803f015400f801d00a602fc1358c3b03aa505c4a8893d02f20e5c9c9890c803f000c03b807d0992009c00f89ad00ae010c4b5405782f2166400e8197031a232c02b8d1b1fd9015e00e837906fe0a544604043803a007c01389ad02f2166438791570b6a0a540c5804312a20dfc4864043803a42344538ff512a20a5400e8057206a010c16082c70a7a24f2021c35511d1007e021801e80930b0c2ae4043803a000c03b805300aa01f40e9826b06f20e5c1c984c9004e012402c910500850166882826b0b32007410088a704b601644998601123101660298085003a015c02a82f9129222dc5968907052e22b484080cb1b7e39642f093288093000c03b807d0992009c00e87410086096c1bc8599003a080445388a90fa201244998b2d120e0bdc48e404986f200743008226808725144ac82f91389009e39f8026803f0074387801f24f616d2013c003216a0ddc84d84ca803b26d4013873b0039010678282f31e9900a6001807700fa21d42614027936a000c03b807d004e132443b80be804f266400184a700ee01f44c284c912d600a42a093dd1026009a014c059130a26644b583f900aa37cc03b800300fa130c35c84a71f7e142c7e191410bb221442238027932200962d580be80471afc36f401f9972000a00eccd10007007c001801d138600940118027005223744b8864b022100760638043003e01042cc8053010a01e403b805900f601f4320815b04c60444472804901920bd416d801d11be0c8c46d88c30d4a176c8fc404980f601dc32081110086098c0ad8053010a000c02c8049051e0bcc38288c7002e0e4415f404980f201ec03b807d003e190408888e5008601042cc8379211a22ac42f88b104c6056c029808500b201241db917d002e32540ac822904ee0ac48548627095a0204b5e41118086098c0ad801f00821664029808500b209ac8be91ef02b207743cb90d90f0a046c0648393072e0444179828f076e005c13b93b5019a245c483809f111904460ac81dd0f2e1e1497e84490272251c49989050d6a0444420411b85ea491498c40c78086007c020859900a6021402a897b119a18fc1358949018e542c0bc811b126a597448f8323067625d4352829323f1046e1be888d1bda3a5c12b815913a5031e135894907260e5c49a890905f225d439e89770c4623f448f404180ee0164011805300aa27bc4bd88cd04d62524a0b952d07260e5c0bc910a803f25ac0218003003e0164029808502b603241cc839b072a32aa00fc01f008209ac46e404180820de400f805700a601ec03e80c70bf209ac46d81c911bd031e1bc86bf018e09ac46d88cd118e08340ad404186f2007c14888d1185e525a00fc05900a601ec03e81c502361b2c2fc801f1222243c2ed80851f8a3f3c24c8908803f01ec03e811b0d9617e402086a300a60a6400f808504fa056a14cc379004e01544db89530c920dec4a088dd2cba524c190958b2d0224b44c982c10b3226244b9836b0219046e0e2890d12a20dec12d805500f6046c49e4041808245344bb401f803e0a4e2ed896e803f0de402b8053003d07262ed801e808301ec03e81c912b2254c59680410e7a25520e4c1c500aa01ec0e4914d122a27141bd811b1289010636585f90081072603d807d0d9617e40e28077057e0724020890f11f60a9c00b41c986f227041bb83c88083016402985db008202120e2c37900b201ec03e8c2f11c61b1435f85f90abe07144e089bb12ee262c14989c4838b01ec03e837911c61afc2fc86c500b2014c02b8299054a07140e48953165a25544a582938bb644ea0e4c37900a6015c14c88e30d7e1aa4152888304b6)) (q (ReplayFast.packedGroup 6 0x52e02880f300120c3c2dd85b9214e1d2c3ce880107fe140c57f95051759036e01e81ec800308a400040d9882a3b245e8402b80322f0c5dc80f3061e16f42dc8089011a089401580d917b6353c5e081e50f2e1eb4108827504ee2f340e58ba681b30894079830f084600045e0823f17960ccc3fc90e8800303cc18785bd0b7200045d381cb179a09d4108806b8f660792000c04f0b7a16e413b82110f5a1ec43a5877100020332015c225011a02245dc842d00322f0c00485bd0b7641740a5905b176600ac0838bad00d600ec5e5815b18822f6c5e08423009e036ca348ba7013a1d12035cbad005616e40358bdb048e353c5df8bc105ba1824139827701b22e9a035cbad17660ccc42b877b277900665dc8019001201ac57f8bad061e053422c847b174603b4b04414d8032040c5ee867320e101ae00c8203179610b40a6806b17a90536081816f052601ec627822504862f6c5e0814d177d080e124832080d7006421680a50a0601ac10a842304062f6a10ac30f0a8d080e5d685bd0b82482c5df406b8a82006421680a50a060c3c418882d0f5621243cd833317b61c9c5d6821500d6080c0f640a58a06040c187816b03aa01ec0298c4f17962f6c112824317822efc0a68bd50d9a108c2a4833280330064052850317722f4c5ea841f01ea08565ea81ef97720c3c92940a5814a2e9c025800915fe2eb401d8bb917a600645ea841f01ea0cc45e5830f21d20c3c9dd875917b608c40f6c5c1177d02960048aff175a2ee45e9801917aa107c07a8331179607b40a980a502d907b601d80090062086c5e0804f045607ba0b6d1e917a100665dc833117962f4c004830f0b7a16ec0b7842f02da2f6c1258a3b00f22e9c07f804b174600e404b81ed029e2bfc0838019175907b62dd85030a4a149c5ec8bd1263649b49bf416d82de03d4004830f0b7a16ec11c842102da2efc12180531dc603fc5d38ba3009600e492c809706261d14083814e82db08e4004803d0626298457f8bb3175a4824101414d807a16e418e83132c1a201a052cbd517a603d40e681f517b1002618780a5178207b40b68305179a05345e78009044a08b41148bdb178601e407d80ff17722e9c5d1821384fa5892004c215175a00ec0a68bcf03da02945e0804f00122f54175830f0b7a16e410987b504ce09141888bc306422f4c20f875701ea2ee2190c42d02062312188c1ed04ce091417585bd0b7202945e082130f5a1e5c10a8bad007605345e7804f00122f5418793d717a610b44628bb9020254745d1426785d616f42dc80a51782084c3d787a5029a2f3c0f6816d00122f545df844d0622107c2118bd317b601ec1268bc31d7a099c5d1431185d616f42dc80a51782084c3d787a5177e11340f682150f6e21743da8bad007605345e7816d009e0c3c3ab80e302b62f6c2f382af067908560a68bcf03da0c2c1818ba109dd05360f68305179a05b40528bc100122f5417585bd0b7616e420d8321175a0454188822d04522f6c5e183e10ffa1fd43da8801042a09f45d38a3b08562f441ff85090a062f640e6814c864300245ea841b03da0c145e680a517820bac18785bd0b720cb43fe87ff0f6a1e0c1098215045209cc13e8bc3174e03ec8b5832083db02945e0800917aa0bac2de85b9179608ac10987af0fee0c940f68bce864b2f2c0528bc104560bac2de85b904261ebc3d2832f175a080c5df800917aa1edc42e83330649080e2de82dd04050cbe0048bd517960bac2de85b9014a2f0411582130f6e21741998bdb0f5a1e5c0b58311179e2ee418795d303ce2f0c071824b00f10c4617585bd0b7202945e082130f5e1fdc0048bd503db16ecb1a40a580122f545d085bb0b720c241888315179602940b584ef179e106c1f087fd0fea1fdc42488010f320ccc5ed86a109aa4d1c2048bd107fe14245ec81cd177212a45d340a586122f2c18a831100122f541758bad014a1f5c42b81ed179e0ccc5ed85c1065e2efa199c5b90d9a08e421185e883db00241848bad17962f542dd841b07c21ff43ff87ab0f06004c95d8bbe814b2eb45e58bd5174216ec3bd87a50fee004c5df81ed0d42015c0529635179d02965d68bd509d64ef45d980a503790cb62dd83e08627149c5e88051061e0c7420b9372824303d40798bd31786017611e811a80130c4c5d682eb17422ee400484e724362f2c02e926505ba2efc090832d064b17045ed41218f5a4802004cbb906262eb417585bd0b722f3c0048309069e2f041a282130f5e1dec3fb93e71356041c9358bd080132f2c5e7800900ba0bac5d085bd0b720c940b7830f0b761ebc3d687f70faa26ac1f0833317a2107436585271b8a2f6a02ecba104560172004cbb902de0c3c2dd81210a3e50641a78bcb00120894039823507c22f0c3fb811b0f321e7c5e940098a3e0484a0c84d917720c4c5d6803b061e16ec1aa83e10fee1ffc3c1932127ce2ecc00481bf0eaa039c5d34355883210445e9936517a10d3e5dc8313175a0bac2de85bb0b720c141848bcd17820d1410987af0f621dec3fb877126424f9c1f08bb3001a01b40df9319174d0d16114833d97860cc61e18bdc865b0bac5d085bd0b72139c90d8bcb04720c96109805d80ba2f02190d21517650c762dd85b90a06149c5e8841707fd0c4e189832117710c4e1898bcb174208ac18e8bc08643) (q (ReplayFast.packedGroup 6 0xa1406e400180022ec40318bad0212001c5ea809512521e1c0008bb100c634c45d6400780c600ac0048ba700ce001c5e793b10a3900262dd85bd00022ec40318bad0212002402680671746025c3a387870ede1d140358bd100560c3c03a887f25c655c41fa82eb04e6263c1058bc125162efc00c82311786098c5e5407580022ec40318bad0212002402680671746025c07280a480d7019c5d180011762018c5d681090012001c5e7804d0b7a16ec1e993410a0601ac5d380970f8d01ae03a8007179e0f4c0338ba300564d0428180fd27d21164035407580ce2e8c0768bb880d700045d8830f041e52cc5dc4067800e2f3c423802a80c7001c5e784f517aa02540038bcf00022ec4187806717462ee4076806327e22f442118ec917b5019e04a8001176206845d98bb900cb4d5c03687a280c71054299806a8013001c5e78001176200ec032806700c62eb427a8bd50012255a015c007179e00ac5ea80750076036a03acbd3177203d40038bcf00022ec418785bb00ea2f6405e8bad0212077c3cb88010f0a0c1c05692d2817b001c5e7802b09ea2f5203ac075017a071c05f4075817a2e9c06c8bad00022ec40848bb9174e2f4c0038bcf061e1e7c3cb88010f0a4b4c281816d082601d206ccbb917a60c3c0d081a517462f5c16c9382817b2f4c0008bb11766043c06c8ba7013a02f206ccbb900022ec45d98bd301ea001c5e780d901322e8c9ab92fd0a0605b45e98bb9061e0bac07a8007179e00ac5ea842f00022ec40269435044a0064ac98bc30c7205d41458289075503660008bb1021e01342de85bb0e8e1e645dc800117622f4c07a93ec805700ac5dc40bd81d6001c5e780011762013418785bd0b761d1c0528787093204ec056d6c117a102962de85bb22a502560038bcf000200245d8402b97a603d420f8007179e00040158bb080d716ec2dc850d07fd00ae9f880098a0614340b6400780122f542dd80072c6900265dc8001176200245d68109000e16ec9f7806d07c1002600385bb00122f6c20e83e08013001c2dd83e100e601b420c841117a62f445dc8437061e00245d380fd00d600aa004c17300f62f0c21b800117620024070965717961c145e040098b7a16e40808ba300122f0413b8775042100260808ba300022ec418793670e3600d428192db2b8e0bac13980bd027d001e3fe87f50fee1ed486c87991772001c207807300da106c20c841d08222f545e98bdb17a200245e19505175a00ac07e8101174e2e8cab8827304ee2f049b380352b8d00ae0008bb10b7a16e40b980e12cae2f2c8328bc08013001c20e8bdb08322f4c20d8bd50ffe1e0c0008bb1061e01ec0b987691759001e5dc87f50f0a00045d8800717aa00ac5d68173012a03cc07a812100122f0c5e98bc11766098c1ec8bca812b2ee43fb879900024fb45d840758b7616e424c83fc80571ffc3c1800117620c3c3b44019846a08dc5e5936917b5001e5dc87ff0f0600045d8800702322eb2004c0ed03422e8a003c03f0fea1ffc5dc800717662ee43fb879900022ec40d094b31745001e3c280011762013418785bd0b76067c08789e90a06143409c874517b22f441758095013a02645d38ba301f2480c06e81d1179a1c1c5e0828920362f0c5ed80f3046e01d2000c0bf00122ecc0df8ba700022f3c0038bd508362ee4187832d0fee1e6493a400980022f3c0038bd508362ee40048bad065a48d4990400980022f3c0038bd5083600242dd85b915fe140c00c930f17a100660048aff1772006407980f517862f4c21380a48033002457f850300022f3c0038bd5083607ba003c16f0012001c57f8bad029e041c0008bcf01b20c3c0564007977200045e785bb0b72140c2938bd10822212c40188010fee1e5c1ef8459061e077c3cf80e310ca2f4a000c01917860c3c5dc80010f3a574a000c00700022f4c00485bb100a00ac8d28c6d0a06149c5ec937f17a100ae4028009000e416c5d68bb9007600045e9801917860c3c2dd85b917aa107c07b8bd100560ffc5e58503253d03de000814a800f00645e1800117a603dc1878007037e07040e18bb9174e2f345ec827928b2280a003c019178600045e980f7061e2ecc0038bd9039a073c5dc8ba7179a51648f34007820a2f44000800702972f5400c8bb917a6107c5e180f7061e07943cd882d2d82151a082c00117a6001c5ea841f061e16ec9e64007820a2ecc00380da820b00045e98019178600242dd931f023a2e3c53081bf17b224bc5e68503174e2f4413c937f24da22fa003c03b177210bc0b78019178600045e980f7061e0414003809d01322e9c5d19593044a42a42098e7317a104160858bb9007600045e98009061e16f42dd879f0f2e1d1402880d9866a2f42000cbb900022f540048ba1020a00045ea80d901b713d45d640d981b22f4400c8bc301e600045ea830f03be1e643bd8797100205bc00485bb0b724fbc99081071766053c98f81bf0a062f645d384a1080503660008bd50a4e4a1a015c23501e6014420a80db214e140c3bf8153020e4f9a000c42d0056036400080be81b716ec2dc841507b5036601d8039175a2e8c0b5810100a500060008bdb084600645e1823700562ee4079842d02962f441e993650286014c07e8ba7009635da000cbb900322f0c00480d900022f047648bd101b6052c1179023177d) (ReplayFast.packedGroup 6 0x25c0ef87970f3243645b480cf270202e421e864f08d609443af90c11022128a017c41907be1fdc99f402b8a1a018a006c00d09ea3de4279870909d23e5474680051bd200ac28185130a2a143c7c180071f2600146f4815903be1e5c3cc878516d200bc0d08c61266a4cac0089244805f1e6441f87970f223e4c7ca80011c5215d42ad95e715b62dfc0c18467110100ae74680051bd2001c9ab802b034238a2015cf93000a37a4746815918c252cc234820e80230bac0028de909ea3de420e8f9720364da4020400d800a2a6c7c68e8d000a37a40ac805d00de3e1c494819f001a38a40d281a11f263184a5980ed0f32083c9f88b6908b211a421180b91ef23e5c2e084db11a900165f0802b000a004401780b515fe030c276809c805f017c6b28e8d00223e340b3802f00da339493a876d27dd01b67468d6500be581471481bf017d017e0038e8c80230014746801115fe29846b295ff1c510046746800700220c541858f051e9a08ac0b2806900be359427a84f31ef215ec4c68f8280233a3400280070022077c036805f1aca5874a00405f8f321dec3cb90d9000a00bc74693ef2642003471480cf00bd01b67468005000e00440ef87990ef61e5c86c8be106120c0c1828f051ee658446b293ef26420034714931900bf474c67240119d1a2f840b2815f1e9a35941819610800b00447bc80051f0e3a3402f8f8d01ea120a002c05f1f1a3a340b3850300223de420d8547105a1e6c0028f8300da588493a8ce480db01b40158f951d1a017c7c681670a0600447bc841b0a8e20ac41f845908fe3e4c28081a12bce38a2036ce8d00be3e340b3850300223de420d85471052436441580051f0600bc63080ed266a3e4c6378f8700da164cb10406d805e4d346724011800a4f947c140059d1a017c7c681670056140c01783f3082a151c414882b10022da49c383fb1ef200440368f8700ea00144c3825a80eb3a3422c847b12423182002c06d1f0e140c02f8f8d082a00bc74681670a8e20a440093871ef210044178075000a03b40738c6123f6339203ac2250bc2019c1908f9700e3005c2e0822f1da501b6281802f00be3e3420a8e8d02ce00ac7ca85471052200420093871ef220bc40f83f3207e2f8407a819b097208942ee86571f2e21ec7f5405f8a0600bc74685271f06017c7c3806d02be359427984f51f264c447bc406d9d1a017c7c380f500da149c7c1850300e202fc0178e8d037e1e7c71487970f3220043bd935b26423de427a8d6480e300bc7468ce513621e7493a405f9d1a01d402f807080eb149c7c18503005e3a340af8d6509ea3de49c38801240101c62938f830a0602fc0b7802f1d1a01d40ef8f930f2e13c440093871ef101b62938f830a5205bc281802b17c201b4038841308223e1c7bc84f509e248ac7c9811f00ea437450282cf01261e02003c0ed000e318203ac02f1d1a00ac7ca81df0f2e1e7486c88450b46156c71481c1037e3dcc67289b101a6105c13c8f9700f63c8a017c0751aca3a340178e29021602544f38f86812b359402f93ee805f00bc05f802b1f2a070408e81bf031a33943e2849b2b02422c7c385ef029d00be05f81430a063a340178f8d012a01747c3409580ea3594746805f27e24fbc211810b1f2e38a403d8d34805f052403a8d651d1a00ac7ca8527005e3e0c6728497037e3e1c714805f2c0901d60158f95022a02fc03a84f31f2602540a48527005e3e0c6728497039606fc7c38f7308e638a4473851d0ab608045808b2706fa2e0204ac02b016a025204ed21b26860f1a03ac0bf005601d40a49581012b48f43e240759d1a3e340158f9515fe140c02e8f8700be01d49f88f8308364f947bc405f97c203cc07680e71e46318467291fb0c7211d4240828480bb03d4019c167083e494a017c02b1f2a128419a8f82805702947468be100ba3e0c0158b89196638a47b9802f017a3394019815f21963592019d5cb04fa3c141848334805f3a34052802b171238a46598f73012a3e340b381df0f2e43640178ce5013a572c8f3931904e63c8c782824906124a8c6a2402f839a480c681402b80ba3e0c0528e8d012a3d340b280331f1a00ac06c81cd23d200bc90194011ef23e1c63080ad00be03c206cc05d1f0600cc7c6802b1d1a3d340b280a5012a016c67280ad02d6327457f930d1ee60bac71481df2b961e6c139827d0fb23c149e581811f2d00ce02e8f83014a05bc9a08033209a0f1a05ec429039a487c981405d817a4c7c714805d1aca042c746809527dd017698f8e2902de02945f08c9d2b763dcc67290cb013a3a347a681650f26573c318849904fa3c8c7c3805d1e0902f60528e8d012a3e340b380bd02d6500464e8aff261a07347b982eb1c52077c67287970f36572c86c87d904f209f49bc8f231e0a3e1c184807b1e9a4f2c7cb40bd9f1a10547468051014a02546b280ad1712581471440ad9aca02b47c640679e9a08c403340ad9d1a00ec0b390a91e9a3a340b381e716b657ea033c0671da5029674680950a0614947c6852f19e63e0a04ac0ed01ce31849ba8ce48057107c01592131f0d01d620a81f4800f039c67291fb01ce339405180f31e4603d47c380e317c211d4240800680d706a47c940679e9a08e42e08f9680c747a47c1402b882a106c7c183d31ef100661e8841107bd00265b48856800f))))) (q (q (q (ReplayFast.packedGroup 6 0xc1e57f84fb2a6e5a5a182d01f00b90656a0480be82970b0c7fc8d0f11364bc40a540b3832a137404985730166086412c8617112d0c0e220857f110a15a20cbc18d032d0bf60018a4485f717cc10285c685e7099c10542dd96f620e45b642db8b6e5502057c6530c5e02ba029c43702ea014a003ccd91bb63db47b480071ed5036e30780da8023183c00842d98c1e5762168c60f0b4d0b3e30784e48557183ca6042a98c1e2a9a14ac60f0e510a2e30795c88183183c06042898c1e2dd2143c60f165509de307912684cf183c89542638c1e1d0a124c60f161d08e63078af0846f183c56042358c1e2aba119c60f163d08c63078b38845f183c5c8422d8c1e2dfa114c60f1599089e3078aec8437183c58542158c1e2b92108c60f1715082e3078b988407183c59942018c1e2dc20fac60f142907be3078b4683db183c5ae41eb8c1e2aea0f4c60f1625079e3078ac283cb183c59b41dd8c1e2baa0e7c60f14f9072e3078a828393183c54240078a1a001a0e0c4210846275a003c00724de32020dec4472362227444a8ae30e9d067e63f812719f905162ec819f0cc102a60c381310289014631680a8809b0144026851a82b3056458b419f8c7a2e32056c5870159065e2c591b505a20b3c0cb40cf9ff645045aa80ce833709443dc845b17dd064e0c69350823f1bbc2dc86b325b2111443e811e83070524ab9417386fa4f8c7fb886c82db052416d416380e21f8a082c1051cd904fe2cf813e80e3210c3e493f3283e01c20afc6b90a31048e28092cd037902ce34f82cf024602ca0adc1631ce905660b48a9681a7094c06940278c46009a0abc1a324710546a16848108ea354a0a6c1750dba3712084c1a30211052e3e882fa827f283445590b6827729fc09cc25b14a60be452b412599a6322c16e8cba82432a8481b40fd952e07a455e40df8bb2008a01fc251050d00f689980fd2126037a01dc03b007a00fc63e8d3f0b82450401d803d007e34fc63e85c10072302c1a88121108e19f2090c95d007600fc01c8c0b18fa266c9668d810956259a01fc03d0072049461b803f18d204842e084f50dce26fc12d41218242049649181ad035e0492090c039007e31a427b812112460496002870913520dbc47a41218072248c191803b0346307c1d8837106ee319447a894d13520d24687411f8fc615841a9411b8cae17ba057c25d015e4f0c14f4119859e537a088c8eb11f20cda085cf1d1b860bd47744109834a030a082ce8b1d0d04060ec80be81ef05cc15e80f580ce0162079c5510a9a0162078c151290103b600187410795039603b83c481b71d0c00240d9a2820fc431b9091091e10d492140d38c561d4a067c0ad13b102f698080bb04e102e69469180816b0aa415590a6815b113c113855522a9027604e80be814b31d47d784111f7d02763a08003221d0256ac280be8007000c0a8904e80f70494854407586ae272c77b40038e820af415d8003001a17ac37340738dde58e2038c6a528f901be20a829480db1bac17e40438dee2eaa006c5530aaa014a001c741057a010c2fa80030c321b5c19f83b7077a003495c835d06c21a6c34f8123039244940c98036801b1d041de873d154e0012001c2bd008617d419f83b7077a01b400187410c2a0aec15c873d023619ac333842d01864bbc03780c322422f945de81a503a616dc2d3800c80df44845de869b034a0d7a036c741057a01b402185f512bd01b63a0912880070cec3a086c3000501ae529836f1589019e1f781dd068d018e7b182ef1e25017eb2c8fa280bb31ec644404198a201046a182f31a15010617882ef1a0900ce7aa8f9f0d9a3e92017c3951fad00ae39c923e802356843a1400788263422002c0051bd200446b2810902ae3a3400392ec80233a3400380110a0600ac7c3802f1ef213d40198f8c805f00ac7c380111d1a003400380051bd2056402f8f8d09e614847c98f8308c20f44017402b8022140c746800d000e01040028de902b20134080805d1ef200fc02f802b1f1a05cc2a68053044a1d2c3c281a118e5017642380408057106c2088f8d0a423e0a008c02b1f1a13cc7c984f51ef205cc7468007008200146f4815903be06843cc879d1c521fdc40f8011044a01cc02e8f83133a3e1c080843300a501760398225000a37a40ac84292006564c07f810119ca005c7c395cb08c20aa425d40119d1a00146f48159000e077c3cb87850082068471481eb00563e3427a8f79007e01342bd90a900223e0a015ce8d000e010402f8f7900ba00ac20f88471f0d00ae0028de90056255a02ec05d1f2e017c7bc806702e201040ad80ff00e1017e7468007008200146f481590836017c79180ff00c601b47a6817100de10940888f831f0e14341e887a3275601ac714406f9f2e0176119822d00b901b6118822b00b9017e74680f300be018e0028de91d1a056402692e921fd017e117822900bb3b4c95d8f04808301040d2804109ee3de4630805d08c63e1c2798f8d083600146f48e290f46140c28693d31f0501760208c61000a37a47468159034a410c71440419d1a3184076800d0b3200146f481591f2601747c681bb03be02fc3cc81c716d233949c1804080bb31847c984f51ef211a474680ed001a00146f481590376077c05f8799038e2da49c08ce4808300146f48e8d02b22f7c0008ce52d6e) (ReplayFast.packedGroup 6 0x16ac1b3805f04b61ac40188047165e469c04c4031878200ec12d805f05d600e402d955107660ef404380d32a22022c80f8091010a102c02e80e31d6a01bc57f814f00f600c4808807481a70f04aa8808700be096c358803b05d600e402d800f0b560ecc38783bd06ce09cc9d382b500c647a47f596bd1d6a00cc03491ef0f2e1fac1c282c70132034c2b6807b15fe327a069c3290bca3d92048c2eb2a22022c80f82bf010a102c02e82251d6a2bfc0b0856c810f040c91992c5085a0afc03193a680bf0f0401c800f0b5655441d98599077a0a941b3805f0daa220c4758141026a022c31d80850aae4b1402d870f04b63ad4019806923de1e5c3cd87eb070e0e0c12a8087170e2d645b6822f16f604345704087810e073c100822d03da08443138a1a810f00ec35186231a2a41b480b8b5716f2179456a889517d60ada02fc25b160a2c1c68a821a8073003c1e0955107661c3c1de81cd26a61b5401c8273274e407402e8087201a096c048805e81332e1c5ac822f14f22dec351855c810f4d4c02e80870123011c583408787de018e34c95bf1779017e75a8033070e013e3f5920080730f041de800f039a55449a980fb0c72544404592f9057e28ec9628c93044a00ac2ab89cd00de096c4df80391d69003e1e083b3001e11cc07891472b1602fcaaf81dd2a2203ecaad40398072552a007c00f057a017c07a400f80be003c1e083bd07660d9c05f837100c6062408e80fb26a6021c092803b01320244207808b2a46438c8708f631d723c4c0b2822b009e552c8d48c7f02a23f3204cd353013228ec2ab90e113e1026688886c323820cc40774087a6a60a940a78aff0062041c808808701a602645738ac9148e2b8494a8214813300ec543888f01322cd40f18b20813302640e7951b14fd026604c820b2a5608ba04cc2530dde1a9c3158ff92a3609b444e889b13662dcc0fd87b90d7a09bc26890e501321e52069cac5161a2bf444785a115ed021e70b8e1f1a3e38bc709822b05de499a031c0bf06e20f041de83b303b6075c9a98179062e0174577821b158a034c529405f817e018c0b780ed010e023400783c1077a0ecc1b881db03ae4d4c0bc818d062e4384006825b185604ec167805f0d4a2a1c19e8aee81db0ecc15c955f017d018e00783c1077a0ecc076806305720dc418d80fd14ba0c8405f40fd81fa0c84b208fa281fb0c9407e4063801e0f041d980631f46590487081092a81018e05f808f258a0f04076803b04b6055400783bd07660dc4084832102025504615935321c2018c7e88f631d723f3449d8afd0a860cac8d440ed877a0ecc07680bf2a2204240eb816b076604041de952307821b8c34b93a30dce4654aa091e50b7e0f541424109801e0ef40c4810902ed003e1d98153001e02fc0cfc14303ad003e05f8371001e0ecc1de8c3502a6040407d83c1054a0d9c894825b059e09ac6158a8700ce1a1c68a819e84d70b3451d8312833f0b3c3518b2d06022e34b2185fa801f0ecc0a9810101f60f041de83670a9e003c12d80f30a9a15441178b93059a313c35186ab156e29e405f864d0c5601143b3918682a7054c0d181ab01e6467a0a9c153017e06260df811c82a70f041de83b32252096c05f81db06e2068c0d59353233e0c5c0078686824b4f3caa0411d876604040d3811d07820ef41b38371035606240c681a3068a0494870810102a61c5c0a082ff063a0a72092c371076604040d1818d034e06ac1a2811d07820ef415c826b17ce2984047819f024a43844f8900d0b8246520cfcbe7011e4b12092c19f06924384619812486930854b268ae115ce2b6c6708ace833f09cc22c90e1033d09ae15c8371034606240c681a703560d141e083bd07660504135829d0aa647020a9c101031a054c0a0831d0636049422c891b1865054e52e8d690e5e3a4cab28c62823b0ecc080811d078211cc8a3958b03ba054a092c125180e34bc61c9380853b05040df81c306925a5c5129699085e0a744f784b086930d2428092bb06aa01dc1a7831a86ab022c1f282190cb10c76ac5800305720af402c831d04b60d2428090e10ade3f9218ec42f053a289487084c506390d161a2854d233d0d161e083b3077a070c239814300b201dc0df81c3063607740ed808b2a220d1461d8a5d1f4633a46328fa121124b147ce43458fba0d141a7d0e1111d0d2691c908f145d0d1612182ff0632155c91c41ddaaa203c4ac5951117cd072e59681dd06d2072a035c06b04350cbe19781ce867f167c9b5433d86da170a19ac39506760f2a199c6230e06498a198cb4f086e1b42197ca5f0afe29ca196c5c509d61a82192c25b05d60c9c52e8f5481fb096c07e82cf02762bbc5988b0c864304cca25431d95322cf45a48acf17d22c5a18dc21515162b245738b31148d0c5615480048627297401942818c02229c1b58607217a3fca131c1490d9230ec252853e8337195c13140098dd6094432182a70c4e3fe4353889d230e09b43dc87c310be1a2435981fd17de0a044d1866503364e04004872a86230654ad5430f858e0c2e1b6855c859b01dc1e541c18c9204361b586a7058a0432017c49d005d01be53581c100de3f1a017c3a10d060dc495c802f078623dc11e821c805f0e841b89057005e0b34a0486f3078a14ac1d092b9059a0c6c0cac69b03290c2657f8a6109f5)) (q (ReplayFast.packedGroup 6 0x8d45568a9d15522a245478a3f152e1aec3538048808f008c02e800f000a00ee1008ad706de29b2012c3c7001e0f2a011c023209e2e1c02e80470d7e4634011904f170e1afc396805f0c2e02fc9c880251076217c4d18a76804b2d5c5bc956b0afa036416c402380be01748278025045e07b402380230bb2229482f88731346073a012c05d0d7e045c04186e900be0214012803b16a2133c56886a7244e470457b403b8d7e01d42be8085209e46dc2cc872d0106567c36f86b900be185c30688e30de61b2c1fc88a51f363efc42a905f104e21cc04384cd0d3e146c026815d007635e490882eb041a468c785403b9f7e15f401d84ef014a3ea42a5882f105a1e6c04884351f76121c23091bb168602d4a29409181c2038c0ef8ea8810f09341c484f909f604b421881711e1609d413e80171dc633ba012c025236d021604180750afa017c02e86bf0e5a185c8db859911c6413c2a0804716b20fe44128f9b1f8a133c0a6843716f644b404385ab27363c2c33194f68107017c02e86bf0e5a413c2ec808307f202147cd80df0dc21bcc35f85d9010a18340ba9121010e3c2c096823b2456172a043c27504fa005c0778cee810b4484205407580be017435f872d0c76238c82780751f4202142ec808307f23f0497c840d0e3633ec01a86e704fa506c78840858d723f4c91d8fc107f22d6404385d504ea41bc3538ad080eb017c02e86bf209e164c8dd8075022e02145ac80470dc6021c88e833b15ed021e427874d12022b42042c4c107f222947dd884f0e9a1bec35394b880eb01742ec8075209e1afc02e80830bb246dc36f854102be00945bd40838bb22d6403ac0470045017e02e86bf236e1664471805f008e2ad454f83f901be22944278855106e43044b18a99004648ec03a956b1f82161c558407580ba017c02386bf11c61cb430b8ab5153e037c45291b70b320fe442a90c112c62a64827857d01b1017e35f88e3209e2ada02ed1b70b5a02fa02dc59328e900ae0df915a80430e343a08003079100761c6818b06e20d84130940905aa0b4c0c24013972a0372007c021003a000c009800f0766096c05f8451005500861b8805b003a004c00783bd07660d9c2cc800305722a5c326805f057601740198231045208cc9b588a90c5e01c40108238806700cc3158a5680bf274450994db03e9017615c8a970c9a000c2cc8b250e22229c3a6802b13a203047fc81f480b7004c020801d0026003c1d980bf07d200ae2d7818d0dea18bc15e82b90172162c9a8861725de584c0e981b702d603d2010c6c92ca9007600980210416004c05f8021003a003c12d802b16e60fa4020402b801e004c28185af017e008401582a506ce1a8c80b889d10be2d7cac38537169101061b88b348057004c5c94021803a00841178367001e166412d86ab0d4629e4a8792ac8043003c00e8599054a0d9c020802b0041010631f862300674e5412d402b84b600a62ed82108043073c313802110de3f8ca78825a803b0f041de9129077a0f040078013017e00ac01980290b320a942d7958729ce0a24155801c8053166415283670c4644a402080b10e02405c340909f003a22ac42f80210bb2186c01491e1297100a60148ac68083188c2cc82a5113a225442f8fe3004256242ec861b00822cf429b8b4c808347842d740338056003c2cc803300820f048e481e506ce089c162848d03ce095c8e04041817e00ac019800f0b320d9c17f8ae10d4e2e1c359864525563fec8dd403386e2003c2cc803306ce2c1c35b803f14b22b2c31586a72a1a4aaa01fc1732a362922019c1e906ce0dc40e4817303c900ae00983c1077a0d9c5c9837114fe2b9c59a820b0c460a94058889d112a217c8058145251e1b9c883825714b900a605685ae802702fc1e0955100560c441d983bd0562530c80f82bb2b46000c00785ab0b32096c018805b035606c40d98593002600a4405804100d21e643bd812f271a4c841938d92802716642d5803104b60a1c354865106ce0734009871b02de4f6c1498dc5020e588c33a862100660c9c5458ac915a22b7c03d830c80675a24470806927de1e5c68b8c871ab6578c6ae401384b6407c32886f3054a0d9c031816123d2017c019805d0ce21704b1180131d4a31ac034879721b200fc03d832700ea321cb028ca480f72a2c1bd8ac8807f01ec1938a8b148e00fc56f407b9ea2107c7a740138fc2588c041801300f642a41948e1d2c0a356203dce4119622b42009c7e12c46020c7b0807b21521d6485387570ee21dfc3d580851952320c0098cac810b0214651962304d24c6469488e11c764c1c7014085983a2fc46139379185101ee194968911c201a43cb879921b21e9403d807518921264625407b996e33040fe92f680eb084c04b8ef1262e3bca019c08302c21844335866904ca01bcb118033043e33fc4df87e12152084c1948ef480bf1764317805d8cea10b433b405b8056000cad1869929860f04aa88307001e16641e083b32aa216ac1de802b0562530c188830500632c14580821b158a2bf457b8a9103822bba015c3c12aa20ecc379800f077a0a941b3803111f2407435f860d0056092ca1f959f008e0dc4608805b160e2e1c597827f156d016e36a831903860a8c2e5403186e200c201ccb8716b208bc53c8b7b15c21ab435182c50ab900c61e09551001e) (q (ReplayFast.packedGroup 6 0xe411784c716b100be00680bf1726153c01784d515c200e42ac822f165e546c58393e50a6900be0178ab9156d00be03d8ae1172608bc353839f0c9a2c1c35b8381230e0dbc53c400d801a02fa009c1950736008c379802f031639e455c940906e20d8434f82610026521c0218bbb176d003601c8559045e2db4267800d168615fc01f8b930b3a4284342889f22861a9c1a4403f845e00e40068b430afe2db4267855905ba4284342889f045e00e42bf9143004627ca01cc0bf007e2dec01c825b00ea0bac117963b0b160634aa08b930d0e06745ac85990c960a5a01fcb7b051a00341178629143200e45bd825b00ea0bac57a963b169500e601f828d007100fe05f8039031a017401195410b322cbc5c98075007e08ba02ec05f045d00e601c805d045d00e65148023170600e45148b2915722acc03a822f15ba1a9c53a862b1a2100e60418b67007202145c18add16a61f9c53a4085804628a201cc34300ea0bac0f9837b0071020e00e8b7a80eb01d45bd407b845e00348dd4075817e2c1c0cb825b00ea5334597407580ea08bcb1d958715c246ec5c9836b0c0901d62cc923c80cf16b4003c39b06e2062c003405d95ba0dbc53a4049879a01241e340238e720e6c01140598e72008a01ccab3203a2e0a006d14100b251049b18ffb2576091c10380390bb20fc402e8617089e0b7457085930a020e9c36c800d018a2dbc0db836700ce594c2d78b8700f629e2033c37103ed00e60338ffb2282091c2fc8ffb2282091c103805900ce460412d83f1045e10d42c98489034206b41b1805f00722cba033c059015a0b748a08ffb045e2d54033807501060dbca048a0080eb019c7fd914116aa01d4041d40913bd01d60338ffb22822d5405680590bb208bc03a8ad915ba2ba456984470b7222943238a01109e062c1b2868d151901d6117862b00ce3fec8a092bb025201640fc86a700ea0c8c3e682e880eb04a403a407b845e1a9c3158ff91e263f0c44e88950ba2173c4298fe3255601ec5bb4075845e1a9c31585d91ff201d444d884f114e1f2417382c316da01ec47b8b0680f708bc03d8b63198a2d8203dc8a520e62e7203ac6a72531019e02c91410bb208bc02f8067165a2b2c5918a59163a229435382de80cf02b40948059228217647fd81f9045e1ba4033862b04a601d456c8add15d22b4c2dc8647114a111c7ed40758c5604a47fd81f90d4e0b145d24067845e29245408a6914e21a9c16282e70f96229202fca1f06d60db4524405d8b26036202ccffb2282159c2a783a680ab0eb42d69551029251ec4b294a50156022401583bf06b100d62a785d6805702fc02a80010d8a1ccc32a863b0c2e11cc01983a523fa0a1c8dc84d5006a0a941e2832300b2017c005805d0a72021c0158ce680bf2adc1178a7916f6094431589f31a1a111c3a8405d89aa1b14399865508e6002c67a853924ba4f940158053184212446c2405989aa1b1439986550c1a3dac7c2805919b600aca518d471302171202cc25b094209e455b81eb156a27cc5f64035a372015436287330caa1834239803528f601641e1808b203e403402e8f6b19b63d2477e827d15210176616805d195e33646678ce31986059460b82ef126e36b202ec49b09323e049f285c480b33c7c6648f20806b1b1439986550a0600cc01591f32946557c6e182e100c2022472e8449006a087408540558d8a1ccc32a803302f202fc0f68a9f14ce0e943158b1b051e2b42029c1a9121500ce05f803303b20eb40eb8149000e46e418f804dacb6004a019c0bf03b200cc02d81b8806746e405f81d903ae2bfc6b781bb0afa52041d492f902d60454430863b0d8e42ec00386f32c76164c27b84ed050e486c35083c505820a94154825b0b8a176401986a323b241b444d8b870a0a2db2019c4c1055607b4100821107f23dea003c19522c5000e007808300060aec15e804900b2001c462816b078e19bc0da81b90b260d449c2400780b20aec15e8007078601540198003009206d40dc8593285a029c002836105a1001e2c480068067000c00380f3057200cc04180590c720134099967c809b0aec15e8055036900ce0018049000e0af40e9814301e9000e0038003003b54c405f40038092001c01882b90006007405f8049000e0ae415e950101e9007612d85990b6a007422882a9166a080c54a803280631cec9d4401d851a062c2da400780060af4003801d02de019cb4b401d800e00c400e84f1068d007602480bf0572557c02480030576001c05f801d0b5e03dcaa2403185760af402480530cde0f1a00ec73b298611da003c2b900060aec15e8049054a017c2be85930b160074379873b216219440788311298601d41e386990b320c8c02a88c509fa47a43d481b502f21384261825b055200c402e80072d1201ec026837b1ec206f4101401d810a007405f4085810a02fa043c2a91ee10216041805900be162c0428339064102162d782b900920aa452e90e11ee1020e04782bd00cd017e024805f0266016406180758e76194408883c680bf48e49c580c280bb056452081eb15622c6454c404d964e2c043e98b78809302fc1dd838d07660c52023c2412b8e06042fb82210a5a282ca7b4023a09e01740118b6d0d7e008c02e88e3008e005c19a80bf272200941e4832306ce0dc402482a714a229bc4d08a548093) (ReplayFast.packedGroup 6 0x4405f818d04b6076c00580150e66185c015859301b100ae39c8033025e02fc0c6825b02f2004c00e805526de18947f386a30056227444d801f10be210c181908716f100560bc812f00261a6436386c506122bfc00f857d0b262ef400e805507ba0c0c351833316a100460088739001604bc05f81c7037e096c00a801f175e00fc8cd92f8807f47a45ff803f1779007e5a68983040225fc00f8b6a802b002c09786c509be00aa008c12f002200540dd81b50b2613dc00e936f18a5005609780111c42002c7b68e7f006602fc0e68ddb0e721c8463386f30c7247ec2c981b902620194026850d1ed63da4a1e91e91e4a04cc02d4011802206ec8fd800b0e7200cc39080bf18ce004409786f3037618e40dc8131009a09cc09981cd0e1e116400a91e91e4a016c1c387eb0f2e01a44be804e80b701cc175805a80e70f1405683aa80b70f0c1a0823f0535013e8f487970fea01a41f18e80802b1164005812f0de606ec31c81b902620134139813301461ce438780d120420964a1380150f2e20a40348d9f1d0e219c7414015837603e43c287eb070e013c00a8d9f1bc2378c6ee8ddf02ce497c3f989e2802b0bc417a805b002a3d2c0ff8efe802b0054985405b9e8e07fc77d4015802a043c09b8e090ff6388a027cf7f1bca38945278f88809b028c9b780e3245a09640684011806602fc39c825b025e004c2c9801d00aa3f9c44e8895101a217c02d859326de00742be812f035e13dca3c945d009e1c7427686f30d420b042c9936f035e007409784f728f2402c31281cd0e720004009870f0022013417583870706532c03992fd087e110c6f08c1524a23772008c273070e0bac008400b801604bc00240e581ca096a097c0130551041e0888a5c81df041c0e740c3952e094452b40bd8eca02f203dc055041501de267886880b316f42dd81e11769015612f822d00aa0164100859b03d9016602a8201003a110405f80c30046096c0f689790421015602a807700b207ac061801d00f6039601180be80f716e431281ed04b6213421e85db047201cc437856480b3030c03b801d0c4a08dc03d837900b2096c072824880f7190c9b780c3003a18940f6843d017e0e6c0e58be3165a1b6c1244077875a02fa00ec01d03dd015605f84d50d8e55442d68149001614e200ec01d017e008c02a807b0006017c04c8c192a520cdc26180ee80ab02fc00e963b003a02fc011825b167e01dc59e86af003a188c02a8b17099e2b3c09e8b4080ef007405f802300aa2c5c1cd85ad2aa200c412d87df001611bc67a889d07e6214c6768b40803b2d2400e8021817e062c1b8838d06c606644518360803b04bc58b80bf003a008414c807704b62d0459d8b3f09aa114419f8645088e205c1314077a9d22cfa010cb3d03de007458b825b159e0dac0108b3b0c964e543158a5e8043168459d401d825e1b0c00e80bf06f207bc09a8143167a05242a784d522020cec04e86e5008a1a749b78021064217c476485f3187a05b403b92f3035e51220a1c6b5025e02fc0cb81ef159e1a9c04e91790b3a2cfa09ac7df162d00760f78b17026a050c59e94e9003a2cfa0a1cb3b162e07bc2d0813585022b3a097cb1703de2bcca8d8ace825b1a9c1b586eb1ff2094c315889d168a4aaa094c007017d04968fe80be8247065c05f411d8b4a2e0208bd4af167904461b8811106f24ae41b0826106be0b544518036822b2ae405f40e5909a07c2052c0a5017d006e06d80028023071c02d84f3026613b409884f70b2607445ca8011003631341a082450b9101360e8871d009a1a8200dc1d1078a000c033824b04861722008c1cd03a2004401283c501ca0a9400180ad03364dbc379871d0b5a513c20684390bb20aa41d5825b003641b410d4011972a0cdc62681d5275e31041e4848500221bcc38e87210d4255dc14d4111831602fa072c39701c9009e31e85db004d04360c3960e82170b3c12d4109958a2bf458282c52ced041ea83821a82070e6c05f40fdace24aec078404786b655c2009c657002500ae32b802a8043195c02340078042001a018c031000d000e0018006815f02bc00340fb8cae048a06cc65701b1036e32b80da807b00f4003409d813a001a04ac095000d03de32b95b481eb293400340f3830a001a078d099000d00be017800681df19ec00340ed946a001a071c65718850386a40800681bf0bf400340d38cae17da067d0c7000d030e32b82aa8183195cb0d40b99192001a05ac657130102b632b9352815755ec00340a7ab46001a052d559000d0266a618006812f195c9664091a206001a045c6570bf1021e2f58006810b1d0400340838ca6001a03dc651000d01d6317800680cf195c15f405f8e76001a02ec67d000d0156188801280872ac454f956b1555004e05f8067002500e62c980ce805f000c64b400d873e02fa003c00d017e00bc2d68007045e12cc12d86a300f60eb4021803914d22bec58e9557154500e6117825b0d460eb401c805514862a4c55f8a9717360c3a02ac07b045e2c1c02e86fd112a402c88c8b2e80870e6c117805f00a900fe0d281b1006500be0178075007e2e4c1178ae100863fe453c4043808600e203ac02f04b602fc1cf8039045e01ec5c98ae1165e49fc3558043912a3f8cacd8b58807f096c3558b9f162900be006802f1726153c8bf857d00f6)))) (q (q (ReplayFast.packedGroup 6 0x1b941d185c703f209c427a80b70ec100ae002820b0d6618fc2e9865f092607b2014c0bf000a082c133829904ed004e00280270722007c10a820b0336096c35280bf004a0c8c01491f9002654c413b402783d6001410580270d660842013c005001a080c105802b0429007e00282150416007c04e800d04b6080c355802703d600ae15482c8804f007c011c391010601d400180bf00160a7c07880d701aa086410b80c92b8200dc02b814102660432005c25d04b257040058036803f001400f80f5022a042a00fc01f042a073c002820b03d61934083821b0d6e09dcad482911152080c3e8821106e20bdc094825a803f007c10d802301be185c10881ed004e03d40f54027800a082c9fe81250401008e002825b051a0b3a00fc0050dea0854105800d0406135c00c81eb06fe007c22a845303da032c10087e7039d007e0c980be80331bd403a8003072202bc00c861d04b24d44ae0807c8033001404184d70b161bd430f829f01e2114c10c80cb006e01f404981312c1e073416d401587d2060a009c00505e500463158a528017015c05440058206001404c8095014a00c407085b1000a000c02f80a7073630641e49529066e292c031800b07e2130a005c02f000b02fc01180050b56096c00982870b5a04bc00f86af00161164008862313e627d444e889b112a1ee4429900b002a2cb44ca8a7715be2de44cb8b57058a094c8cc84d1056e05ec0be8ffb0b7a1d240fc80bc802b18f42ed86950a0a2b441628b1a80231abc14381cf0406085410881ed045a189c12982c50d4a16e431e844700ed002e009812f017e008c00285ab04b616b400f8599003a015401f9113004e2de2002c005017e3214011839b025e004c00581d902f206340d581a3034e0a1c12d80110a021ccc9f28cf5003e005491b801d00aa539c1818fe714e62d445bc83ed164d00561f8936e8017002c8cd86990752005405f8005190a008c09780132c76018c008828704b60f744b28aff23ca48e400e80550afa05a47f389f311360ccc00f810905da2d5a005c0bf0016008c00c8089016a1b1c002958b077e02fc1cd83192176171a00cc0bf002a039400590bb025e004c06e802d04be2be41d1801d00aa0f747f3889d10be006419782950afe1a4c5a84019825e02fc01180e51fce225441a889d13e60ccc5a8804316ae0144533400b802a02fc1cd8023001654a4aae94a4801702fc31c8015000a3214011812f0026096c005806307ba0fc400e80551fce27cc44a900b0022259457f81b70afa0ccc52d40118356055a005c0bf0046096c1cd8223002a4be431c8005190a004409780130de61ccc306800b228230c400e805526de3f9c030806f113a2254406900b003227346498a5b2a9a12ac854815a8033171c0df8aff24e206dc998832c801702d400592732949005605f839b000a32140118c670c1a33d49f280c10b89004600780048017023c046808a800b04bc00281030e72096c00a85990022002c0978001002602fc2d585ad050e006401980691ae21e5c3cc8791107e013401589f513e6226c44a8835008e336466e8cdb02ce107c01f87a127e20074357859319be160422382b7099e4ad41a580a110fa044c0bf4047825e1ce40008015017e16ac2d6803300d21e6441f804d005627d444a88351136208c00c80111ae2096c2cc800b008e00742c9804b1eda3dac7b78167083e16043d093f1088e126435784cf256a146c0bc94d8809704bc39c8001002a02fc2d585ad006601a43cc883f009a00ac4fa889520161e5c3f590d9003200446b8870f00964b9c0668387070a027c42d4047825e1ce40008015017e16ac2d6803300d21e6441f804d005627d444d884313e6096c44e885f210e20345b4879721b2006400982870b3200fc7b5804708e22de2015c0130e1e01ec22c802a809b1894311802a809700cc034879721b21e645b4812f0002004c00a80bf0b560a1c023879d103e20fc00c80111ae216b439c859904e6190c13c827b04fa012c62c8f1f1dfa03fc11e80668097004c143825b025e00fc015862313ea41b444e946728dd00ce00c8015017e16b42d5873904b61664008800b025e32bc7428e7f007e00cc3218c1304f239741e181050bb2034c8368e83093207b201fc01308b212ac02a811722262d42019ce87083e03ac0938c2300661ddc86c8821009e56c425a403381d64b9c45f8e091d0647a402940198e72096c008800b025e1c3c1eb811b26de11642c980fb003232bc73f8033078a39741a0827901d20bac093838718461fbc3b9892480670f0c963810480331ce49b7859308b2046c0098015017e16ac14385ad0e421664008800b025e000403487990f361e745b487f7107e20b400c81670056188c4fa8895106a00cc66f8581007e06ec1d78bf502f24c3405d8c9901364ad41074033825e1ce431189f5112a20d40b3936f0b26116408d80150e42166400086f30096039c9c080330b0200fc0dd8179261a112c60a894f10ce31548f48c56807f04bc39c862313ea2254253825b004e4dbc379922d049e0adc5ab4033a6de0f5c62e922d018a27ecb38866d081e3b3c4958f908057004c143825b03da08b410082150406161426786af2ad61a94162916e80333db466e936f08b200043cb879921b22da43fb804718b6025c07b8f7500323df200ac7390066) (ReplayFast.packedGroup 6 0xaa412d86ab00261a8c1c8800b003245e42cc923d2a8202ccb20400b80260024315825b0d46001c00682a90dfa22547f186ab003e0014003801300120034154862b04b61a8c37e8895201602fc1c8889b1086000c0cd863f004a003c191817928aa466456f40038722000c03a808300160a7c07880d501ae085c10c80c900ae22f407981410266031ca4c4001800a001c00682a900020e4400b93ff040a004400d80db01f9005e002800700020e4400682a90022006c06d8075281a02fc00581c501aa033a008c1ab0002162c004825b000e0034154800f0c961b3a007c0070722004c31593950b3202fc0eb814921bd00062c5857d000e003400482a9002618ac12d86ab0d46003c34786030d2200042fe939503560de42cc80bf03ae052495f8b31299d003e003800d0012096c2c9801d0b16004c31586a305521bf444e800f1662094c9608a9e801f030c54b8b270c9a5582004c25b000e003400480050636295c15494eb14810026002825b00261a8c003839100120d9c0078023033611bc1e5889b0646210ca2a8a768013001400682a901b6008a003c013000e00140088ae700422cd41b5825b161a0c9c35880090a061a8c09d862b017e005c80b80db11fa052c44d800f157a082403883970909005e002836b161a01d40148ff880230014008802118550046002825b0d560024351801706860be41b582c50bf6004449c86fd2a62225408e8fe32b362bda00bc0050012096c00b802115de009c00e863700e2571409d40278d563f9c05f88952a623f8c00fc033164d005e01082a8801300841548005004230ac004807504b61a8c00b801f15de01c444d8d0d0271007e35182f915fa0044a7e86fc802f001453f800504b600846158b0d16e62cd454380090d46094c05f8017109e009c00f402980e2226a00fc00516e616bc00f4027800a000c12d819316be187430b802722320d3455e8379053608242c68b8c804f01d40b1401f800a02fc35186e9247a047400f84cf0fc647145c6401f800a2c3435e86a3233205e4aa0811d16be0c2c5c640178e9a3432004c00500122b9c5b9801706e20acc06d4017800a2c34161825b064e26cc0cd86230d462cd4095836b272e150c2a280db1136225400787c9201604ec00b82e523320ab415795f480130014311825b0c7e1aac0108c2b0552344c9ca80270b4204e4b22802a800f004c00280070c461b2c014801f15ce29fc1b78009022a0dc455e80010c8609441468b81005a46c444e95610b520072004c005003e2b9c53f8007166a002494787e9031d00b600285a905150026002801f166a002457382c30d4e29fc014837914ba24e41f4803117022d7c5c686bb0615007e00280090052001c31186b70c7e00b4154802f0d4e546c05893e1255622541bc8a5d127216647f18031003e00ceacd8b1a8063051c0c891fd031a048499886110202067c17d85cb0b8e035403c402f948e46cc564402d801200a400386cb0222045495888ab114e1f0c3a6802f148e00b4545402f9ff224042be80810b520cba004c0050052001c3658b0d14a601ac562802f022204540048a90805f001456286a7000e2c3431f8a8715de0e7419e893902f22bdc017812d0876111c8fe8b00805f001458685992a821972014c005000e00a45868a5300d62bf456286b50d4e00ac8bc92850b425912014c00700521adc0178ad700761a9ca8d928502222c82017c007005200bc52386a70586546c52b8111232615f40408a73054229da017c0070c7e1adc8d9802b1592044408a92b1151622ac3e1802da8c62b7a015c63f0c461a9c1b79285255604440f14029800a29fc0028b730d7a2b9c1b782c30d4e001c31186e916be190401586110c6e00745c690b3087a16e41fc80291702045459a825325ae218c4348179059500ae002800716be19045b986bd15ce0dbc16186a70c461ba45c685b90052045459a830b04a62e04015928f06a624e40bc802d11361d74a26843b0afa19e42bb84cd10d500b63e4905f0b1a229417785d905ad00ae2dc87e5285600e400e4029800a041c55e946320c21eea003c0050dd2000c03a80df0172021c042809101ea185c31d902303f201749f28107015600ac2be800700522b9c53f8abd171a2d7c5b9836f0c56094410686bb07f2127c77d91c7008100a6014802d0c561adc37486a706de00bc5b58aab169a0944106849f0506471c2238b2101022d92017c005010a00bc54f8b5700da133c5a8819313a900be16187e72a5e22a43e482e3064601241b888af152d001e002810700062a445868a5300d62bdc57e8ac50fce168457783710102001c01e80ed0a4500ae002810700562c345298af715fa1c4c562402b800a00ac573802d88ba2a2a015c0050d4e0b0c0158b7314fe2af45c68b5f07f20dbc467820d00823bea015c00505861a9c014836f2362226c44a87c91fc60b8cad483230b324b24870861b27f500a653b8a6714824ff4536402796420df457e401f94e62c048d98b2680270014105801304361adc00f863f039e009c088811520ce07ac45587c328c60842013c0050416080c15480ee802700140138391042a003410182c50416007c31f801306761b0c08c82110b721acc01487111156229c3dc885310be3fd40e782a90c4e094ca9d835302f200ac2ec802d0c6e007496081ec805b)) (q (ReplayFast.packedGroup 4 0x1400380030012004c000809d017e0e4c31f833b001605243df80450d3e08240078a7716ae585c223812c801f001c00080030d8600d2005c0030026001c000809d0c460024353800d05521bf444a8fe329de0b14805889d0c7e29b45b582532332158c08f4005800a000c009800700020274311800900fe1a9c00682a90dfa22548058fe3156229cc1c8919916f202fc0bc90b70b32075c0a490e0801302fc00080070012065c56d40098026001c000809d0006188c0068ac9148e094c56f813f15a1000e0028ae7000a001c000800d166a02fc00a80050026001c0068b35000202740018b81272e226c16286a70dd22dcc26794391719000e003812300030014003800d00022cd40098ae700162af412d86a3058a29fc19e8003033605e47fc889504a618ac4d789b3017e00245c08059056e2d7a001c003017d002e002800114fe00140008b5f000a0004003800d166a0954009862b15ce3fe444a80bf00122e0444e8a0d17190026002800100261ba426b858b0cf210ec5af944317190006009825b000e0034004862b0552000405f800b247a4a4ca68400b800e0034009825b0d56002431586a305521bf444a8fe30002002c5988ab12b362a7a005c013001218ac12d86a3000e003415486fd112a3f8c355801e800300140008007001a) (q (ReplayFast.packedGroup 1 0x40918007001a001459380bf000e003400180130002027431180090d4e0aa437e88951fc653bc590833b072605243df80450d3e08240078b2c800b) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32612 : (runProg 6 (evenMask 217) (s32612,get4 s32612 0) p32612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h80 h86 h90 h96 h103 h106 h112 h114 h115
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s32612 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u50 50),(R (R Z4948 u15 15) u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1790,Z6736,Z1790,Z1790⟩,⟨(R u53 Z2725 53),(R Z7292 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z165 68),Z3840,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1153,(R (R Z5183 u86 86) u115 115),Z1153,Z1153⟩,⟨Z1966,(R Z6883 u64 64),Z1966,Z1966⟩,⟨(R u57 Z2914 57),(R Z7445 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4182 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1369,(R (R Z5481 u48 48) u112 112),Z1369,Z1369⟩,⟨(R (R u106 Z2188 106) u122 122),Z7037,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R Z3182 u64 64),Z7594,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4594 u48 48) u112 112),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1571,(R (R Z5822 u48 48) u112 112),Z1571,Z1571⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z7162 u64 64),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3418,Z7751,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u115 115),(R (R Z5010 u15 15) u103 103),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u4 Z1837 4),(R Z6781 u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,Z7353,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z192 1),Z3879,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1180,(R (R Z5263 u103 103) u115 115),Z1180,Z1180⟩,⟨Z1995,(R Z6916 u64 64),Z1995,Z1995⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R Z7467 u64 64) u80 80),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4278 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,(R (R Z5552 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2220,(R Z7070 u80 80),Z2220,Z2220⟩,⟨Z3245,Z7649,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4661 u48 48) u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1592,Z5914,Z1592,Z1592⟩,⟨Z2418,(R Z7193 u80 80),Z2418,Z2418⟩,⟨Z3475,(R Z7793 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3746,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z5066 u48 48) u86 86) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1879 53),Z6825,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2809 53),(R Z7402 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4056 u15 15),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1235,(R Z5305 u115 115),Z1235,Z1235⟩,⟨(R (R Z2077 u103 103) u112 112),Z6960,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z3028 121),Z7501,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z525,Z4356,Z525,Z525⟩,⟨(R Z1444 u90 90),(R (R (R Z5688 u48 48) u112 112) u115 115),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2242,Z7096,Z2242,Z2242⟩,⟨(R u96 Z3308 96),(R Z7686 u64 64),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨Z743,Z4716,Z743,Z743⟩,⟨(R u96 Z1647 96),Z6409,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u114 Z2602 114),Z7227,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3539,(R Z7829 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3801,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1069 117),(R (R Z5133 u86 86) u115 115),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1935,(R Z6847 u64 64),Z1935,Z1935⟩,⟨(R Z2881 u64 64),(R Z7426 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4114 u15 15),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1305,(R (R (R Z5399 u48 48) u90 90) u112 112),Z1305,Z1305⟩,⟨(R u121 Z2126 121),Z6998,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3100 u122 122),(R Z7560 u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4488 u48 48) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1497,(R (R Z5743 u103 103) u115 115),Z1497,Z1497⟩,⟨Z2310,Z7126,Z2310,Z2310⟩,⟨Z3372,Z7727,Z3372,Z3372⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R Z4919 u15 15) u86 86),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z6568 u64 64),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2675,Z7251,Z2675,Z2675⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R (R (R Z4959 u15 15) u48 48) u112 112),Z917,Z917⟩,⟨(R Z1815 u115 115),Z6746,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u53 Z2732 53),(R Z7297 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3859,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1161,(R Z5199 u90 90),Z1161,Z1161⟩,⟨Z1972,Z6895,Z1972,Z1972⟩,⟨(R u57 Z2920 57),(R Z7450 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4212 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R (R Z5491 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2194,Z7042,Z2194,Z2194⟩,⟨(R Z3207 u122 122),(R Z7604 u64 64),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u78 Z627 78),Z4608,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u96 Z1580 96),(R (R (R Z5844 u48 48) u112 112) u115 115),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u106 Z2380 106),(R Z7171 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3425,Z7759,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),(R Z5032 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),(R Z6787 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),(R Z7361 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3883,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1189,Z5277,Z1189,Z1189⟩,⟨Z2031,(R Z6932 u80 80),Z2031,Z2031⟩,⟨Z2999,(R (R Z7473 u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z440,(R (R Z4294 u90 90) u115 115),Z440,Z440⟩,⟨Z1403,Z5562,Z1403,Z1403⟩,⟨Z2225,(R Z7075 u80 80),Z2225,Z2225⟩,⟨Z3257,Z7661,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4665 u48 48) u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1597,(R Z6097 u64 64),Z1597,Z1597⟩,⟨Z2440,(R Z7200 u80 80),Z2440,Z2440⟩,⟨Z3493,(R Z7802 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u68 Z1013 68),(R (R Z5084 u86 86) u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1887 53),Z6832,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2819 53),(R Z7409 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z281,(R Z4066 u15 15),Z281,Z281⟩,⟨(R u57 Z1253 57),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6972,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z3041 121),Z7516,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z538,(R Z4380 u103 103),Z538,Z538⟩,⟨Z1459,(R (R Z5692 u48 48) u112 112),Z1459,Z1459⟩,⟨(R Z2267 u48 48),Z7109,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3321,Z7691,Z3321,Z3321⟩⟩,⟨⟨Z747,Z4732,Z747,Z747⟩,⟨(R u96 (R Z1656 u80 80) 96),(R Z6492 u64 64),(R u96 (R Z1656 u80 80) 96),(R u96 (R Z1656 u80 80) 96)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7231,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3566,Z7837,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3808,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1090,(R (R Z5144 u86 86) u103 103),Z1090,Z1090⟩,⟨Z1942,(R Z6862 u64 64),Z1942,Z1942⟩,⟨Z2898,(R Z7432 u80 80),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z340 4),(R Z4124 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1314,(R (R Z5408 u90 90) u115 115),Z1314,Z1314⟩,⟨(R u106 Z2166 106),(R Z7008 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7568,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4526 u48 48) u103 103) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1505,Z5794,Z1505,Z1505⟩,⟨Z2320,Z7142,Z2320,Z2320⟩,⟨Z3378,Z7734,Z3378,Z3378⟩⟩,⟨⟨Z811,(R Z4928 u15 15),Z811,Z811⟩,⟨(R u114 Z1744 114),(R Z6672 u64 64),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2690 u50 50),(R Z7256 u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3682,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,(R Z4975 u15 15),Z940,Z940⟩,⟨(R u4 Z1822 4),Z6752,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),(R (R Z7306 u64 64) u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3866,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1169,(R (R Z5215 u48 48) u112 112),Z1169,Z1169⟩,⟨Z1976,Z6903,Z1976,Z1976⟩,⟨(R u57 Z2927 57),(R Z7455 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4240,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1381,(R Z5502 u115 115),Z1381,Z1381⟩,⟨Z2204,Z7051,Z2204,Z2204⟩,⟨(R Z3232 u64 64),(R Z7629 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4624 u48 48) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1584 96),(R (R Z5848 u48 48) u112 112),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u78 Z2384 78),Z7176,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3441,Z7764,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5040 u15 15) u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),Z6799,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2781 117),(R Z7382 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3898 u15 15),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1203 u32 32),(R (R Z5285 u48 48) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2042,(R Z6937 u80 80),Z2042,Z2042⟩,⟨(R u57 Z3003 57),(R Z7477 u80 80),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4308 u90 90),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1418,(R (R Z5569 u48 48) u112 112),Z1418,Z1418⟩,⟨Z2234,(R Z7080 u80 80),Z2234,Z2234⟩,⟨Z3261,Z7667,Z3261,Z3261⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4670 u48 48) u112 112),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u96 Z1633 96),Z6193,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2449 u103 103) u112 112),Z7209,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3501,Z7812,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3787,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5093 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),(R Z6838 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2834 117),(R Z7413 u80 80),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z304,(R Z4092 u15 15),Z304,Z304⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5366 u48 48) u90 90) u103 103) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2097 57),Z6986,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3074 u64 64),Z7528,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z544,(R (R Z4396 u48 48) u112 112),Z544,Z544⟩,⟨Z1471,(R (R (R Z5725 u48 48) u103 103) u112 112),Z1471,Z1471⟩,⟨(R u106 Z2272 106),Z7114,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3337,Z7700,Z3337,Z3337⟩⟩,⟨⟨Z751,(R (R Z4907 u15 15) u86 86),Z751,Z751⟩,⟨(R u1 Z1663 1),Z6541,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2633,Z7242,Z2633,Z2633⟩,⟨Z3575,(R Z7847 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3827,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1101,(R Z5161 u86 86),Z1101,Z1101⟩,⟨Z1948,Z6869,Z1948,Z1948⟩,⟨Z2904,(R Z7436 u80 80),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z347 4),(R Z4134 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1347,Z5429,Z1347,Z1347⟩,⟨(R u106 Z2173 106),Z7023,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7581,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4538 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z5800 u48 48) u112 112),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2336,Z7146,Z2336,Z2336⟩,⟨Z3385,Z7738,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z845 65),(R Z4933 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u114 (R u106 Z1755 106) 114),(R Z6716 u80 80),(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R u114 Z2706 114),Z7272,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,(R Z4998 u15 15),Z954,Z954⟩,⟨(R u4 Z1831 4),Z6762,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),Z7337,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3875,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1176,(R (R Z5251 u48 48) u112 112),Z1176,Z1176⟩,⟨Z1984,Z6907,Z1984,Z1984⟩,⟨(R u121 Z2937 121),(R Z7461 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4256 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,Z5528,Z1389,Z1389⟩,⟨Z2210,Z7061,Z2210,Z2210⟩,⟨Z3237,Z7641,Z3237,Z3237⟩⟩,⟨⟨Z637,(R (R (R Z4656 u48 48) u112 112) u115 115),Z637,Z637⟩,⟨(R u96 Z1588 96),(R (R Z5852 u48 48) u112 112),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2401,(R Z7189 u80 80),Z2401,Z2401⟩,⟨Z3470,(R Z7775 u64 64),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3737,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5049 u15 15) u115 115),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1865,Z6812,Z1865,Z1865⟩,⟨(R u117 Z2787 117),(R Z7397 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3962,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1217 96),(R (R Z5295 u48 48) u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2055 u48 48),Z6953,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3013 57),(R (R Z7487 u64 64) u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4342 u48 48) u112 112),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1426 96),Z5584,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2238,Z7087,Z2238,Z2238⟩,⟨(R u96 Z3297 96),Z7676,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4700 u115 115),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u96 Z1639 96),(R Z6309 u80 80),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7217,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3531,Z7821,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3795,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5111 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,Z6842,Z1924,Z1924⟩,⟨Z2869,(R (R Z7422 u64 64) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z328,(R (R (R Z4096 u15 15) u48 48) u112 112),Z328,Z328⟩,⟨Z1299,(R Z5386 u90 90),Z1299,Z1299⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6992,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3095,(R Z7551 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u4 Z551 4),Z4416,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1479,(R (R (R Z5734 u48 48) u103 103) u112 112),Z1479,Z1479⟩,⟨Z2295,Z7119,Z2295,Z2295⟩,⟨Z3353,Z7719,Z3353,Z3353⟩⟩,⟨⟨(R Z755 u80 80),(R (R Z4913 u15 15) u86 86),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u65 Z1700 65),Z6557,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,(R Z7247 u64 64),Z2666,Z2666⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3833,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1137,(R (R (R Z5174 u48 48) u86 86) u112 112),Z1137,Z1137⟩,⟨Z1961,(R Z6877 u64 64),Z1961,Z1961⟩,⟨Z2908,(R Z7441 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4170 u86 86) u115 115),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1364,(R (R Z5459 u103 103) u115 115),Z1364,Z1364⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z7030 u64 64),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3158,Z7588,Z3158,Z3158⟩⟩,⟨⟨Z599,(R Z4550 u103 103),Z599,Z599⟩,⟨Z1553,(R (R (R Z5818 u48 48) u112 112) u115 115),Z1553,Z1553⟩,⟨Z2346,(R Z7157 u64 64),Z2346,Z2346⟩,⟨Z3412,(R Z7747 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z864,(R (R Z4940 u15 15) u90 90),Z864,Z864⟩,⟨Z1782,(R Z6730 u64 64),Z1782,Z1782⟩,⟨(R Z2717 u115 115),(R Z7282 u64 64),(R Z2717 u115 115),(R Z2717 u115 115)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z888 u50 50),(R (R Z4950 u15 15) u90 90),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1791,Z6740,Z1791,Z1791⟩,⟨(R u53 Z2726 53),(R Z7294 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z166 68),Z3841,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1155,(R (R Z5185 u86 86) u115 115),Z1155,Z1155⟩,⟨Z1968,(R Z6886 u80 80),Z1968,Z1968⟩,⟨(R u57 Z2916 57),(R Z7446 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4188 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1370,Z5484,Z1370,Z1370⟩,⟨Z2189,(R Z7038 u80 80),Z2189,Z2189⟩,⟨Z3183,Z7595,Z3183,Z3183⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4595 u48 48) u112 112),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R Z1576 u15 15) u32 32),Z5834,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z7167,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3420,(R Z7753 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z969 u115 115),(R (R (R Z5022 u15 15) u48 48) u112 112),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u4 Z1838 4),(R Z6783 u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),Z7354,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3880,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,(R Z5264 u103 103),Z1181,Z1181⟩,⟨Z1998,(R Z6917 u80 80),Z1998,Z1998⟩,⟨(R u57 Z2947 57),(R Z7468 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4285 u48 48) u90 90) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1394,Z5555,Z1394,Z1394⟩,⟨Z2221,(R Z7071 u80 80),Z2221,Z2221⟩,⟨Z3246,(R Z7651 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4662 u48 48) u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1593,Z5989,Z1593,Z1593⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z7194 u80 80),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3488,(R Z7795 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3749,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5069 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1881 53),Z6826,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2810 53),(R Z7403 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4060 u15 15) u90 90),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1239 57),Z5308,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6961,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z3029 121),Z7506,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z526,Z4360,Z526,Z526⟩,⟨Z1447,(R (R Z5689 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2250,Z7098,Z2250,Z2250⟩,⟨(R Z3311 u112 112),(R Z7687 u64 64),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z744,Z4720,Z744,Z744⟩,⟨(R u96 Z1650 96),Z6453,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u114 Z2605 114),Z7228,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3540,(R Z7831 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3803,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R Z1070 u86 86),(R Z5135 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1937,Z6853,Z1937,Z1937⟩,⟨Z2882,(R Z7428 u80 80),Z2882,Z2882⟩⟩,⟨⟨Z334,(R Z4116 u15 15),Z334,Z334⟩,⟨Z1310,(R (R (R Z5400 u48 48) u90 90) u112 112),Z1310,Z1310⟩,⟨(R u121 Z2128 121),Z6999,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3101 u122 122),Z7561,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4518 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1498,(R Z5749 u103 103),Z1498,Z1498⟩,⟨Z2313,(R Z7127 u64 64),Z2313,Z2313⟩,⟨Z3373,(R Z7731 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R Z4921 u15 15) u90 90),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R (R Z1738 u42 42) u50 50),Z6577,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨Z2683,Z7252,Z2683,Z2683⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3672,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z922,(R Z4967 u15 15),Z922,Z922⟩,⟨(R (R Z1816 u103 103) u115 115),(R Z6747 u64 64),(R (R Z1816 u103 103) u115 115),(R (R Z1816 u103 103) u115 115)⟩,⟨(R u53 Z2736 53),(R Z7299 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3860,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1163,(R (R (R Z5201 u48 48) u90 90) u112 112),Z1163,Z1163⟩,⟨Z1973,Z6898,Z1973,Z1973⟩,⟨(R u57 Z2921 57),(R Z7451 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4226 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1377,(R (R Z5492 u48 48) u112 112),Z1377,Z1377⟩,⟨Z2196,Z7044,Z2196,Z2196⟩,⟨Z3208,(R Z7617 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z628 78),Z4616,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u96 Z1581 96),(R (R (R Z5845 u48 48) u112 112) u115 115),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7172 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3427,Z7760,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R (R (R (R Z5037 u15 15) u48 48) u112 112) u115 115),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),(R Z6791 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),Z7363,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3884,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1192,(R (R Z5278 u48 48) u112 112),Z1192,Z1192⟩,⟨Z2033,(R Z6934 u80 80),Z2033,Z2033⟩,⟨(R u57 Z3000 57),(R Z7474 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4298 u90 90),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1409,Z5564,Z1409,Z1409⟩,⟨Z2228,(R Z7076 u80 80),Z2228,Z2228⟩,⟨Z3258,Z7663,Z3258,Z3258⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4666 u48 48) u112 112),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1598,(R Z6100 u64 64),Z1598,Z1598⟩,⟨Z2443,(R (R Z7201 u64 64) u80 80),Z2443,Z2443⟩,⟨Z3495,Z7805,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3763,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5085 u86 86) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1888 53),Z6833,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2820 53),(R (R Z7410 u64 64) u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z291,(R Z4068 u15 15),Z291,Z291⟩,⟨(R u57 Z1254 57),(R Z5336 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2082 u112 112),Z6976,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3052,Z7520,Z3052,Z3052⟩⟩,⟨⟨Z540,Z4388,Z540,Z540⟩,⟨Z1461,Z5704,Z1461,Z1461⟩,⟨(R (R Z2268 u42 42) u48 48),Z7110,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3323,Z7692,Z3323,Z3323⟩⟩,⟨⟨Z748,(R (R Z4904 u15 15) u86 86),Z748,Z748⟩,⟨(R u96 (R Z1657 u80 80) 96),Z6493,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7232,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,⟨Z3568,(R Z7839 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3809,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1093,(R (R Z5145 u86 86) u103 103),Z1093,Z1093⟩,⟨Z1944,Z6863,Z1944,Z1944⟩,⟨Z2901,(R (R Z7433 u64 64) u80 80),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4126 u86 86) u90 90),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1341,(R (R Z5410 u90 90) u115 115),Z1341,Z1341⟩,⟨(R u106 Z2167 106),(R Z7015 u64 64),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7576,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4528 u48 48) u103 103) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1507,(R (R (R Z5797 u48 48) u112 112) u115 115),Z1507,Z1507⟩,⟨Z2321,Z7143,Z2321,Z2321⟩,⟨Z3380,Z7735,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z814 1),(R Z4929 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 (R u106 Z1746 106) 114),(R Z6685 u64 64),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R u114 Z2703 114),Z7259,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3683,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z941,(R Z4976 u15 15),Z941,Z941⟩,⟨(R u4 Z1825 4),Z6753,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),(R Z7319 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3868,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1172,Z5218,Z1172,Z1172⟩,⟨Z1978,Z6904,Z1978,Z1978⟩,⟨(R u57 Z2928 57),(R Z7458 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4244,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1386,Z5504,Z1386,Z1386⟩,⟨Z2207,(R Z7052 u64 64),Z2207,Z2207⟩,⟨(R Z3233 u64 64),(R Z7631 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4636,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1585 96),(R (R Z5849 u48 48) u112 112),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z7177,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3445,(R Z7765 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R (R (R Z5041 u15 15) u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1862 68),Z6803,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2782 117),Z7386,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3902 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1207 u32 32),Z5288,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2046,(R Z6940 u80 80),Z2046,Z2046⟩,⟨(R u57 Z3010 57),(R (R Z7478 u64 64) u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4316,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1419 u32 32),(R (R Z5570 u48 48) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2235,(R (R Z7081 u64 64) u80 80),Z2235,Z2235⟩,⟨Z3263,(R Z7672 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4671 u48 48) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1634 96),Z6253,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2450 u112 112),Z7211,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3503,(R Z7814 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3789,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z5095 u48 48) u86 86) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1914 117),Z6839,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2836 117),(R Z7414 u80 80),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z306 u15 15),(R (R (R Z4093 u15 15) u48 48) u112 112),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1279 121),(R (R Z5369 u90 90) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),Z6989,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3075 u64 64),(R Z7530 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z545,Z4408,Z545,Z545⟩,⟨Z1472,(R Z5728 u103 103),Z1472,Z1472⟩,⟨(R u106 Z2282 106),Z7115,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3341,Z7702,Z3341,Z3341⟩⟩,⟨⟨(R Z752 u80 80),(R (R Z4909 u15 15) u86 86),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u65 Z1689 65),Z6545,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z7243,Z2634,Z2634⟩,⟨Z3577,(R Z7851 u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3828,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1129,(R (R (R Z5165 u48 48) u86 86) u112 112),Z1129,Z1129⟩,⟨Z1952,Z6871,Z1952,Z1952⟩,⟨Z2905,(R Z7437 u80 80),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4148 u86 86) u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1349,(R (R Z5447 u48 48) u112 112),Z1349,Z1349⟩,⟨(R u106 Z2175 106),Z7024,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7582,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4540 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1530 96),(R (R Z5801 u48 48) u112 112),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2342,(R Z7151 u64 64),Z2342,Z2342⟩,⟨Z3386,(R Z7740 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z851 65),(R Z4934 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6719,Z1765,Z1765⟩,⟨(R u114 Z2707 114),(R Z7277 u64 64),(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z964,(R Z5000 u15 15),Z964,Z964⟩,⟨(R u4 Z1833 4),(R Z6763 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2749 117),(R Z7342 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3876,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1177,Z5256,Z1177,Z1177⟩,⟨Z1986,Z6910,Z1986,Z1986⟩,⟨(R u121 Z2938 121),(R Z7462 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4258 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,(R (R (R Z5535 u48 48) u103 103) u112 112),Z1390,Z1390⟩,⟨Z2215,Z7062,Z2215,Z2215⟩,⟨Z3242,(R Z7642 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z639,(R (R Z4657 u48 48) u112 112),Z639,Z639⟩,⟨(R u96 Z1589 96),(R Z5863 u115 115),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2412,(R Z7190 u80 80),Z2412,Z2412⟩,⟨Z3471,(R Z7781 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3738,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z5054 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,Z6820,Z1871,Z1871⟩,⟨Z2806,(R Z7398 u80 80),Z2806,Z2806⟩⟩,⟨⟨(R Z250 u14 14),Z3966,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1226 96),(R (R Z5296 u48 48) u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2056 u48 48),Z6956,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3014 57),(R (R Z7488 u64 64) u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4343 u48 48) u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1427 96),(R (R (R Z5656 u48 48) u103 103) u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2239,Z7089,Z2239,Z2239⟩,⟨(R u96 Z3299 96),(R Z7677 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4704 u115 115),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u96 Z1641 96),(R (R Z6345 u64 64) u80 80),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7220,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3534,(R Z7822 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3797,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1064 117),(R (R Z5127 u86 86) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1928,Z6843,Z1928,Z1928⟩,⟨Z2875,(R Z7423 u80 80),Z2875,Z2875⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4104 u15 15) u115 115),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1300,(R (R (R Z5390 u48 48) u90 90) u112 112),Z1300,Z1300⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6995,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3097,Z7554,Z3097,Z3097⟩⟩,⟨⟨(R u4 Z554 4),Z4420,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1485,(R (R (R Z5735 u48 48) u103 103) u112 112),Z1485,Z1485⟩,⟨Z2299,Z7121,Z2299,Z2299⟩,⟨Z3355,Z7720,Z3355,Z3355⟩⟩,⟨⟨(R Z756 u80 80),(R (R (R (R Z4914 u15 15) u48 48) u86 86) u112 112),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R Z1706 u113 113),Z6561,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2671,Z7248,Z2671,Z2671⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3835,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1143,(R (R (R Z5175 u48 48) u86 86) u112 112),Z1143,Z1143⟩,⟨Z1963,Z6878,Z1963,Z1963⟩,⟨Z2909,(R Z7442 u80 80),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4172 u86 86) u115 115),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1365,(R Z5460 u103 103),Z1365,Z1365⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z7033 u64 64),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R Z3179 u64 64),Z7590,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z618,(R Z4552 u103 103),Z618,Z618⟩,⟨Z1564,(R (R Z5819 u48 48) u112 112),Z1564,Z1564⟩,⟨Z2347,Z7159,Z2347,Z2347⟩,⟨Z3413,Z7748,Z3413,Z3413⟩⟩,⟨⟨Z869,(R (R (R Z4941 u15 15) u90 90) u103 103),Z869,Z869⟩,⟨Z1787,Z6732,Z1787,Z1787⟩,⟨(R u53 Z2721 53),(R Z7289 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 Z894 114),(R (R Z4951 u15 15) u90 90),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R Z1813 u103 103),Z6742,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2728 53),(R Z7295 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z167 68),Z3854,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1158,(R Z5188 u86 86),Z1158,Z1158⟩,⟨Z1969,Z6889,Z1969,Z1969⟩,⟨(R u57 Z2917 57),(R Z7447 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z384 u80 80),Z4196,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1373,(R (R (R Z5489 u48 48) u112 112) u115 115),Z1373,Z1373⟩,⟨Z2191,Z7040,Z2191,Z2191⟩,⟨(R Z3205 u122 122),(R Z7596 u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4596 u48 48) u112 112),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5837,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z7168,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3422,Z7756,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3721,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R Z5026 u15 15),Z970,Z970⟩,⟨(R u68 Z1848 68),(R Z6785 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),Z7358,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3881,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,(R Z5266 u103 103),Z1182,Z1182⟩,⟨Z2003,Z6921,Z2003,Z2003⟩,⟨(R u57 Z2950 57),(R Z7469 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4286 u48 48) u90 90) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1396,Z5556,Z1396,Z1396⟩,⟨Z2222,(R Z7073 u80 80),Z2222,Z2222⟩,⟨Z3247,Z7654,Z3247,Z3247⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4663 u48 48) u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1595,(R Z6028 u64 64),Z1595,Z1595⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z7196 u80 80),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3489,(R Z7796 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3750,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5076 u86 86) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1883 53),Z6827,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2817 53),(R Z7405 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4062 u15 15),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u57 Z1242 57),(R (R (R Z5320 u48 48) u90 90) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u103 103),Z6964,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z3037 121),Z7510,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z531,Z4364,Z531,Z531⟩,⟨Z1450,(R (R Z5690 u48 48) u112 112),Z1450,Z1450⟩,⟨Z2252,Z7105,Z2252,Z2252⟩,⟨Z3317,Z7688,Z3317,Z3317⟩⟩,⟨⟨Z745,Z4724,Z745,Z745⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z6489 u64 64),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7229,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,⟨Z3548,(R Z7832 u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3805,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1087,(R Z5136 u86 86),Z1087,Z1087⟩,⟨Z1939,(R Z6855 u64 64),Z1939,Z1939⟩,⟨(R Z2883 u64 64),(R Z7430 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4118 u15 15),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1311,(R (R (R Z5401 u48 48) u90 90) u112 112),Z1311,Z1311⟩,⟨(R u106 Z2163 106),(R Z7000 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z3102 u122 122),(R Z7565 u64 64),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4522 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1499,(R (R Z5789 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2316,(R Z7136 u64 64),Z2316,Z2316⟩,⟨Z3375,(R Z7732 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4925 u15 15),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u106 Z1740 106),(R Z6669 u64 64),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2684,Z7253,Z2684,Z2684⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,(R (R Z4968 u15 15) u103 103),Z935,Z935⟩,⟨(R (R Z1817 u103 103) u115 115),(R Z6749 u80 80),(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,⟨(R u117 Z2737 117),(R Z7301 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3861,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1165,(R Z5204 u90 90),Z1165,Z1165⟩,⟨Z1974,Z6899,Z1974,Z1974⟩,⟨(R u57 Z2922 57),(R (R Z7452 u64 64) u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4228 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1378,(R (R Z5493 u48 48) u112 112),Z1378,Z1378⟩,⟨Z2198,Z7046,Z2198,Z2198⟩,⟨(R Z3209 u122 122),Z7619,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u78 Z629 78),Z4618,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u96 Z1582 96),(R (R (R Z5846 u48 48) u112 112) u115 115),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2382,(R Z7173 u80 80),Z2382,Z2382⟩,⟨Z3428,(R Z7762 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R (R (R Z5038 u15 15) u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),(R (R Z6792 u64 64) u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2763 53),Z7368,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3885,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1195,(R Z5280 u115 115),Z1195,Z1195⟩,⟨Z2036,(R Z6935 u80 80),Z2036,Z2036⟩,⟨(R u57 Z3001 57),(R Z7475 u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4300 u90 90),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1410,(R (R (R Z5567 u48 48) u112 112) u115 115),Z1410,Z1410⟩,⟨Z2230,(R Z7077 u80 80),Z2230,Z2230⟩,⟨Z3259,Z7665,Z3259,Z3259⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4668 u48 48) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1599,Z6129,Z1599,Z1599⟩,⟨Z2446,Z7203,Z2446,Z2446⟩,⟨Z3498,(R Z7807 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3784,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5086 u86 86) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),Z6836,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2821 53),(R Z7411 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4080 u15 15) u103 103),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1274 121),(R Z5338 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,(R Z6981 u64 64),Z2083,Z2083⟩,⟨Z3072,(R Z7521 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z541,(R (R Z4393 u48 48) u112 112),Z541,Z541⟩,⟨Z1469,(R (R (R Z5718 u48 48) u103 103) u112 112),Z1469,Z1469⟩,⟨(R u106 Z2270 106),Z7111,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3331,(R Z7696 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z749,(R (R (R Z4905 u15 15) u86 86) u90 90),Z749,Z749⟩,⟨(R u96 (R Z1658 u80 80) 96),Z6533,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2623,(R Z7237 u64 64),Z2623,Z2623⟩,⟨Z3570,(R Z7841 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3823,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1098,(R (R (R Z5158 u48 48) u86 86) u112 112),Z1098,Z1098⟩,⟨Z1945,Z6864,Z1945,Z1945⟩,⟨Z2902,(R Z7434 u80 80),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4128 u86 86) u90 90),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1343,(R Z5413 u90 90),Z1343,Z1343⟩,⟨(R u106 Z2169 106),Z7016,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7577 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4534 u103 103) u115 115),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1509,(R (R Z5798 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2325,(R Z7144 u64 64),Z2325,Z2325⟩,⟨Z3382,Z7736,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4930 u15 15) u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u114 Z1750 114),(R Z6708 u64 64),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2704 114),(R Z7264 u64 64),(R u114 Z2704 114),(R u114 Z2704 114)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3684,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,(R Z4977 u15 15),Z943,Z943⟩,⟨(R u4 Z1827 4),Z6754,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2743 117),Z7326,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z175,Z3873,Z175,Z175⟩,⟨Z1174,(R Z5224 u103 103),Z1174,Z1174⟩,⟨Z1981,Z6905,Z1981,Z1981⟩,⟨(R u57 Z2929 57),(R Z7459 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4248,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1387,Z5505,Z1387,Z1387⟩,⟨Z2208,Z7056,Z2208,Z2208⟩,⟨(R Z3234 u64 64),(R Z7632 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4653 u48 48) u112 112) u115 115),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1586 96),(R (R Z5850 u48 48) u112 112),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z7182,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3446,(R Z7767 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R (R Z5047 u15 15) u115 115),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1863 68),Z6804,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7387 u64 64),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z225,(R Z3910 u90 90),Z225,Z225⟩,⟨(R u96 Z1213 96),(R (R (R Z5293 u48 48) u112 112) u115 115),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2052 u48 48),(R (R Z6945 u64 64) u80 80),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3011 57),(R (R Z7482 u64 64) u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z493,(R Z4328 u103 103),Z493,Z493⟩,⟨(R Z1420 u32 32),(R (R Z5571 u48 48) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2236,Z7083,Z2236,Z2236⟩,⟨(R u96 Z3294 96),Z7674,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z4672 u48 48) u112 112),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u96 Z1636 96),(R Z6289 u64 64),(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R (R Z2451 u103 103) u112 112),Z7213,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3505,Z7818,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3791,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5106 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1917 117),Z6840,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2847 117),(R Z7417 u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z315,(R (R (R Z4094 u15 15) u48 48) u112 112),Z315,Z315⟩,⟨(R u121 Z1280 121),(R (R Z5371 u90 90) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6990,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3086,Z7536,Z3086,Z3086⟩⟩,⟨⟨Z546,Z4412,Z546,Z546⟩,⟨Z1473,(R Z5730 u103 103),Z1473,Z1473⟩,⟨(R u106 Z2284 106),Z7116,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3351,(R Z7704 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z753 u80 80),(R (R (R Z4910 u15 15) u86 86) u103 103),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u65 Z1692 65),Z6549,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z7244,Z2635,Z2635⟩,⟨Z3581,(R Z7852 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3829,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1134,(R Z5168 u86 86),Z1134,Z1134⟩,⟨Z1954,Z6872,Z1954,Z1954⟩,⟨Z2906,(R Z7438 u80 80),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4161 u48 48) u86 86) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1358,Z5450,Z1358,Z1358⟩,⟨(R u106 Z2177 106),Z7025,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7586,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4544 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1536 78),(R Z5809 u115 115),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2344,Z7152,Z2344,Z2344⟩,⟨Z3388,Z7743,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z854 65),(R Z4935 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,Z6721,Z1770,Z1770⟩,⟨Z2709,Z7279,Z2709,Z2709⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u115 115),(R (R (R (R Z5005 u15 15) u48 48) u103 103) u112 112),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u4 Z1834 4),(R Z6764 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),Z7344,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3877,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1178,(R Z5259 u103 103),Z1178,Z1178⟩,⟨Z1988,Z6911,Z1988,Z1988⟩,⟨(R u121 Z2941 121),(R Z7463 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4260 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R Z5538 u103 103),Z1391,Z1391⟩,⟨Z2216,Z7066,Z2216,Z2216⟩,⟨Z3243,Z7643,Z3243,Z3243⟩⟩,⟨⟨Z641,(R (R Z4658 u48 48) u112 112),Z641,Z641⟩,⟨Z1590,(R Z5865 u115 115),Z1590,Z1590⟩,⟨Z2413,(R Z7191 u80 80),Z2413,Z2413⟩,⟨Z3472,(R Z7786 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3739,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5057 u86 86) u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),Z6821,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2807 53),(R Z7399 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z251,(R (R Z4049 u15 15) u86 86),Z251,Z251⟩,⟨(R u96 Z1228 96),(R (R Z5297 u48 48) u112 112),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2068,Z6957,Z2068,Z2068⟩,⟨(R u57 Z3015 57),Z7492,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z517,(R (R Z4344 u48 48) u112 112),Z517,Z517⟩,⟨(R u96 Z1438 96),(R (R Z5673 u48 48) u112 112),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2240,Z7093,Z2240,Z2240⟩,⟨(R u96 Z3303 96),(R Z7681 u64 64),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z4708 u115 115),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u96 Z1643 96),(R (R Z6348 u64 64) u80 80),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7221,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3536,Z7825,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3799,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1065 117),(R Z5129 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1929,Z6844,Z1929,Z1929⟩,⟨Z2878,(R Z7424 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R Z330 u103 103),(R Z4108 u15 15),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1302,(R Z5393 u90 90),Z1302,Z1302⟩,⟨(R u121 Z2121 121),Z6996,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3098,Z7555,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4485 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1495,(R (R (R Z5736 u48 48) u103 103) u112 112),Z1495,Z1495⟩,⟨Z2302,Z7122,Z2302,Z2302⟩,⟨Z3357,Z7721,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z4916 u15 15) u86 86) u115 115),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1712,(R Z6565 u64 64),Z1712,Z1712⟩,⟨Z2673,Z7249,Z2673,Z2673⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1146,(R (R (R Z5176 u48 48) u86 86) u112 112),Z1146,Z1146⟩,⟨Z1964,(R Z6880 u64 64),Z1964,Z1964⟩,⟨Z2910,(R (R Z7443 u64 64) u80 80),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z367 68),(R Z4174 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1367,(R (R Z5474 u48 48) u112 112),Z1367,Z1367⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z7035 u64 64),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R Z3180 u64 64),Z7591,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z619,Z4590,Z619,Z619⟩,⟨Z1566,(R (R Z5820 u48 48) u112 112),Z1566,Z1566⟩,⟨Z2348,Z7160,Z2348,Z2348⟩,⟨Z3415,Z7749,Z3415,Z3415⟩⟩,⟨⟨Z875,(R (R Z4944 u15 15) u90 90),Z875,Z875⟩,⟨Z1788,(R Z6733 u80 80),Z1788,Z1788⟩,⟨(R u53 Z2722 53),Z7290,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4952 u15 15),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R (R Z1814 u103 103) u115 115),Z6745,(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,⟨(R u53 Z2729 53),(R Z7296 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3858,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1160,(R Z5194 u90 90),Z1160,Z1160⟩,⟨Z1971,Z6890,Z1971,Z1971⟩,⟨(R u57 Z2918 57),(R Z7448 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z387,Z4200,Z387,Z387⟩,⟨Z1374,(R (R Z5490 u48 48) u112 112),Z1374,Z1374⟩,⟨Z2193,Z7041,Z2193,Z2193⟩,⟨(R Z3206 u122 122),Z7599,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4602 u115 115),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R (R Z5843 u48 48) u112 112) u115 115),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u106 Z2379 106),(R Z7169 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3424,(R Z7758 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5029 u15 15) u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),(R Z6786 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2757 53),Z7359,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3882,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1186,(R Z5267 u103 103),Z1186,Z1186⟩,⟨Z2030,(R Z6931 u64 64),Z2030,Z2030⟩,⟨(R u57 Z2953 57),(R Z7472 u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z436,(R (R (R Z4288 u48 48) u90 90) u112 112),Z436,Z436⟩,⟨Z1398,(R (R Z5559 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2224,(R Z7074 u80 80),Z2224,Z2224⟩,⟨Z3256,(R Z7659 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4664 u48 48) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1596,Z6061,Z1596,Z1596⟩,⟨Z2439,(R Z7197 u80 80),Z2439,Z2439⟩,⟨Z3491,Z7801,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3754,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R (R Z5081 u48 48) u86 86) u90 90) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1885 53),(R Z6828 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),(R Z7408 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4064 u15 15),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u57 Z1248 57),(R Z5325 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6970 u64 64),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z3038 121),(R Z7511 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z532,Z4368,Z532,Z532⟩,⟨Z1458,(R (R Z5691 u48 48) u112 112),Z1458,Z1458⟩,⟨(R (R Z2264 u42 42) u48 48),Z7107,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3319,Z7690,Z3319,Z3319⟩⟩,⟨⟨Z746,Z4728,Z746,Z746⟩,⟨(R u96 (R Z1655 u80 80) 96),(R Z6491 u64 64),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7230,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,⟨Z3550,Z7835,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3806,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1088,(R (R (R (R Z5141 u48 48) u86 86) u103 103) u112 112),Z1088,Z1088⟩,⟨Z1941,Z6860,Z1941,Z1941⟩,⟨Z2895,(R Z7431 u80 80),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z339 4),(R Z4120 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1313,(R (R (R Z5402 u48 48) u90 90) u112 112),Z1313,Z1313⟩,⟨(R u106 Z2164 106),Z7003,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3104 u122 122),Z7567,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4525 u48 48) u103 103) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1500,Z5792,Z1500,Z1500⟩,⟨Z2319,Z7139,Z2319,Z2319⟩,⟨Z3376,Z7733,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z4926 u15 15) u103 103),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u106 Z1743 106),(R Z6671 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2689 u50 50),Z7254,(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,(R (R (R Z4972 u15 15) u48 48) u112 112),Z938,Z938⟩,⟨Z1818,Z6750,Z1818,Z1818⟩,⟨(R u117 Z2739 117),(R Z7305 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3862,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1167,Z5213,Z1167,Z1167⟩,⟨Z1975,(R Z6900 u64 64),Z1975,Z1975⟩,⟨(R u57 Z2926 57),(R Z7454 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4236 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R Z5501 u115 115),Z1379,Z1379⟩,⟨Z2202,Z7047,Z2202,Z2202⟩,⟨Z3211,(R Z7622 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4622 u48 48) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1583 96),(R (R Z5847 u48 48) u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u78 Z2383 78),Z7174,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3430,Z7763,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R (R (R Z5039 u15 15) u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),Z6798,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7369 u64 64),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3886,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1198,Z5283,Z1198,Z1198⟩,⟨Z2040,(R Z6936 u80 80),Z2040,Z2040⟩,⟨(R u57 Z3002 57),(R Z7476 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4303 u90 90),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1415 u32 32),(R (R Z5568 u48 48) u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2233,(R Z7079 u80 80),Z2233,Z2233⟩,⟨Z3260,(R Z7666 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4669 u48 48) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1605,(R Z6168 u64 64),Z1605,Z1605⟩,⟨(R (R Z2448 u103 103) u112 112),Z7204,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3500,(R Z7811 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3786,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R Z5090 u86 86),Z1023,Z1023⟩,⟨(R u117 Z1905 117),Z6837,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2822 53),(R Z7412 u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4088 u15 15),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1276 121),(R (R (R Z5356 u48 48) u90 90) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z6982,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3073 u64 64),Z7527,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z543,(R (R Z4394 u48 48) u112 112),Z543,Z543⟩,⟨Z1470,(R Z5723 u103 103),Z1470,Z1470⟩,⟨(R u106 Z2271 106),Z7112,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3335,Z7699,Z3335,Z3335⟩⟩,⟨⟨Z750,(R (R Z4906 u15 15) u86 86),Z750,Z750⟩,⟨Z1659,Z6537,Z1659,Z1659⟩,⟨Z2632,Z7238,Z2632,Z2632⟩,⟨Z3574,(R Z7842 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3826,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1100,(R (R Z5160 u86 86) u115 115),Z1100,Z1100⟩,⟨Z1947,(R Z6868 u64 64),Z1947,Z1947⟩,⟨Z2903,(R Z7435 u80 80),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z346 4),(R Z4132 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1346,(R (R Z5424 u48 48) u112 112),Z1346,Z1346⟩,⟨(R u106 Z2171 106),(R Z7021 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7578,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4536 u103 103) u115 115),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1518,(R (R Z5799 u48 48) u112 112),Z1518,Z1518⟩,⟨Z2334,Z7145,Z2334,Z2334⟩,⟨Z3384,Z7737,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4932 u15 15) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u114 (R u106 Z1752 106) 114),(R Z6712 u64 64),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R u114 Z2705 114),(R Z7271 u64 64),(R u114 Z2705 114),(R u114 Z2705 114)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3686,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z948,(R (R (R Z4995 u15 15) u48 48) u112 112),Z948,Z948⟩,⟨(R u4 Z1828 4),Z6758,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),(R Z7331 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3874,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1175,(R (R Z5228 u48 48) u112 112),Z1175,Z1175⟩,⟨Z1982,Z6906,Z1982,Z1982⟩,⟨(R u121 Z2935 121),(R (R Z7460 u64 64) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4252,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,(R (R Z5525 u48 48) u112 112),Z1388,Z1388⟩,⟨Z2209,Z7057,Z2209,Z2209⟩,⟨(R Z3235 u64 64),Z7637,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4655 u48 48) u112 112) u115 115),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1587 96),(R (R Z5851 u48 48) u112 112),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u78 Z2394 78),(R Z7187 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3469,(R Z7768 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R (R Z5048 u15 15) u115 115),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1864 68),(R Z6805 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7394 u64 64),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z228,Z3918,Z228,Z228⟩,⟨(R u96 Z1216 96),(R (R Z5294 u48 48) u112 112),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2053,Z6948,Z2053,Z2053⟩,⟨(R u57 Z3012 57),(R (R Z7485 u64 64) u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z509,(R (R Z4341 u48 48) u112 112),Z509,Z509⟩,⟨(R u96 Z1425 96),Z5582,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2237,Z7084,Z2237,Z2237⟩,⟨Z3295,Z7675,Z3295,Z3295⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4696 u115 115),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u96 Z1637 96),(R Z6292 u64 64),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z7214 u64 64),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3506,Z7820,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3794,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z5108 u48 48) u86 86) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1919 u103 103),Z6841,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2859,(R Z7421 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z321,(R (R (R Z4095 u15 15) u48 48) u112 112),Z321,Z321⟩,⟨(R Z1282 u90 90),(R (R (R Z5383 u48 48) u90 90) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6991 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3087,Z7550,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z548 4),Z4414,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1474,(R (R (R (R Z5733 u48 48) u103 103) u112 112) u115 115),Z1474,Z1474⟩,⟨(R Z2293 u112 112),(R Z7117 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3352,(R Z7717 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4912 u15 15) u86 86),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1698 65),Z6553,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z7246,Z2639,Z2639⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3830,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,(R (R (R (R Z5173 u48 48) u86 86) u112 112) u115 115),Z1135,Z1135⟩,⟨Z1957,(R Z6873 u64 64),Z1957,Z1957⟩,⟨Z2907,(R Z7439 u80 80),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4162 u48 48) u86 86) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1363,(R (R (R Z5457 u48 48) u103 103) u112 112),Z1363,Z1363⟩,⟨(R u106 Z2180 106),(R Z7026 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7587 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4548 u103 103),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5813,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2345,Z7156,Z2345,Z2345⟩,⟨Z3390,Z7745,Z3390,Z3390⟩⟩,⟨⟨(R Z859 u113 113),(R (R Z4938 u15 15) u90 90),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1771,Z6725,Z1771,Z1771⟩,⟨Z2710,Z7281,Z2710,Z2710⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u115 115),(R (R Z5009 u15 15) u103 103),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u4 Z1836 4),(R Z6778 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7352 u64 64),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3878,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1179,(R (R (R Z5261 u48 48) u103 103) u112 112),Z1179,Z1179⟩,⟨Z1990,Z6915,Z1990,Z1990⟩,⟨(R u121 Z2944 121),(R Z7466 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4272 u90 90) u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,(R Z5540 u103 103),Z1392,Z1392⟩,⟨Z2219,(R Z7067 u64 64),Z2219,Z2219⟩,⟨Z3244,Z7646,Z3244,Z3244⟩⟩,⟨⟨Z651,(R (R Z4660 u48 48) u112 112),Z651,Z651⟩,⟨Z1591,Z5870,Z1591,Z1591⟩,⟨Z2415,(R Z7192 u80 80),Z2415,Z2415⟩,⟨Z3473,(R Z7790 u64 64),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3743,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5064 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1877 53),Z6823,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2808 53),(R Z7400 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4054 u15 15),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1231 u86 86),(R Z5303 u115 115),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2072,(R Z6958 u64 64),Z2072,Z2072⟩,⟨(R u121 Z3026 121),(R Z7500 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4352 u115 115),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1439 96),(R (R Z5680 u48 48) u112 112),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2241,(R Z7094 u64 64),Z2241,Z2241⟩,⟨(R u96 Z3305 96),(R Z7684 u64 64),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨Z742,Z4714,Z742,Z742⟩,⟨(R u96 Z1645 96),Z6361,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u114 Z2598 114),(R Z7226 u64 64),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3538,(R Z7826 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3800,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5131 u48 48) u86 86) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1933,Z6845,Z1933,Z1933⟩,⟨(R Z2880 u64 64),(R Z7425 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4112 u15 15),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1303,(R (R (R (R Z5398 u48 48) u90 90) u112 112) u115 115),Z1303,Z1303⟩,⟨(R u121 Z2123 121),Z6997,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3099 u122 122),(R Z7556 u64 64),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4486 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1496,(R (R (R Z5737 u48 48) u103 103) u112 112),Z1496,Z1496⟩,⟨Z2304,Z7123,Z2304,Z2304⟩,⟨Z3359,(R Z7722 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4917 u15 15) u86 86),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R Z1734 u42 42),(R Z6567 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2674,Z7250,Z2674,Z2674⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3839,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1151,(R (R (R Z5177 u48 48) u86 86) u112 112),Z1151,Z1151⟩,⟨Z1965,(R Z6882 u64 64),Z1965,Z1965⟩,⟨Z2911,(R Z7444 u80 80),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z372 68),(R Z4176 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1368,(R Z5476 u115 115),Z1368,Z1368⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z7036 u64 64),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R Z3181 u64 64),Z7592,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4593 u48 48) u112 112),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1568,(R (R Z5821 u48 48) u112 112),Z1568,Z1568⟩,⟨Z2356,Z7161,Z2356,Z2356⟩,⟨Z3417,Z7750,Z3417,Z3417⟩⟩,⟨⟨Z885,(R (R (R (R Z4945 u15 15) u48 48) u90 90) u112 112),Z885,Z885⟩,⟨Z1789,Z6734,Z1789,Z1789⟩,⟨(R u53 Z2723 53),(R Z7291 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32612 ok32612)
