import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s19737 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1008918473160163404) (lf 286731) (lf 286731)) (node (lf 11216124826914795094032) (lf 7674539170375017906196) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1117015867454570696) (lf 3178765)) (node (node (lf 13624270987) (lf 1022421580158320678) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124557991190806554) (lf 8191075027137100775446) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1013431976714698912) (lf 3490133)) (node (node (lf 1253401) (lf 7231844329804901122060) (lf 1253401) (lf 1253401)) (node (lf 14564335817) (lf 8191246166121964421146) (lf 14564335817) (lf 14564335817)) (lf 109412288176133264657432618) (lf 1089582)) (node (node (lf 15100813457) (lf 6789095451536813932558) (lf 15100813457) (lf 15100813457)) (node (lf 132505178579089) (lf 7674674288259443916838) (lf 132505178579089) (lf 132505178579089)) (lf 1728691) (lf 1015815))) (node (node (node (lf 1597603) (lf 14362001486) (lf 1597603) (lf 1597603)) (node (lf 2007225) (lf 6789149498030877360148) (lf 2007225) (lf 2007225)) (lf 120960373571738) (lf 3162407)) (node (node (lf 9597698182) (lf 5534662810227242549260) (lf 9597698182) (lf 9597698182)) (node (lf 1597507) (lf 7674701301061115166742) (lf 1597507) (lf 1597507)) (lf 128108474179749) (lf 3359079)) (node (node (lf 12416393365) (lf 8560081960708442816524) (lf 12416393365) (lf 12416393365)) (node (lf 100344827939109294114947140) (lf 7010555469509138186272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315693613) (lf 131950321729594)) (node (node (lf 56628540203047) (lf 7969714093854136991758) (lf 56628540203047) (lf 56628540203047)) (node (lf 51133264076821) (lf 7969876242132420296752) (lf 51133264076821) (lf 51133264076821)) (lf 7986798647) (lf 16643981356))) (node (node (node (lf 1368199) (lf 1015892) (lf 1368199) (lf 1368199)) (node (lf 135802505339063) (lf 8191210134026410508308) (lf 135802505339063) (lf 135802505339063)) (lf 6510338127) (lf 3424567)) (node (node (lf 10805715085) (lf 7231790286609372577804) (lf 10805715085) (lf 10805715085)) (node (lf 1026930679425286276) (lf 6493974574551758274586) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9076870067985174806694) (lf 3506547)) (node (node (lf 2214764557) (lf 8117504218126684389388) (lf 2214764557) (lf 2214764557)) (node (lf 121509793800333) (lf 8191210140623480274976) (lf 121509793800333) (lf 121509793800333)) (lf 7584161873) (lf 117656804573268)) (node (node (lf 7046832169) (lf 7674701296663068655630) (lf 7046832169) (lf 7046832169)) (node (lf 119311441748167) (lf 8191345261806441168952) (lf 119311441748167) (lf 119311441748167)) (lf 136905775456441) (lf 1015854))) (node (node (node (lf 1646725) (lf 15436054630) (lf 1646725) (lf 1646725)) (node (lf 11511308765289750265880) (lf 7231817313704694988822) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 6510288929) (lf 3195205)) (node (node (lf 12013756563) (lf 5903651734897633214476) (lf 12013756563) (lf 12013756563)) (node (lf 5436416071) (lf 7674638252865355120666) (lf 5436416071) (lf 5436416071)) (lf 136905372803301) (lf 3342721)) (node (node (lf 4228079639) (lf 5682272792713718054926) (lf 4228079639) (lf 4228079639)) (node (lf 100949364644900102929465358) (lf 8560262115688654241824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1085498367650955440) (lf 1080990363466727526)) (node (node (lf 11476942986) (lf 8560289127390813863950) (lf 11476942986) (lf 11476942986)) (node (lf 9076798001593970114710) (lf 8191291225207982391364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389599329) (lf 136351656640566)))) (node (node (node (node (lf 1138821) (lf 117661435084876) (lf 1138821) (lf 1138821)) (node (lf 131953274978448) (lf 8559982885914686996500) (lf 131953274978448) (lf 131953274978448)) (lf 9150593986187843141784) (lf 3244303)) (node (node (lf 5167751181) (lf 1022435875017654328) (lf 5167751181) (lf 5167751181)) (node (lf 4228341807) (lf 8191102048734865047574) (lf 4228341807) (lf 4228341807)) (lf 843875) (lf 3473751)) (node (node (lf 5972893719) (lf 8117288045344570212364) (lf 5972893719) (lf 5972893719)) (node (lf 5302231115) (lf 8560226083593100328986) (lf 5302231115) (lf 5302231115)) (lf 1941675) (lf 100064618512438)) (node (node (lf 11208532131) (lf 7674539167076483022862) (lf 11208532131) (lf 11208532131)) (node (lf 1008921229187940496) (lf 7969849215037097885734) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8121131109) (lf 12214255660))) (node (node (node (lf 303109) (lf 136347764326478) (lf 303109) (lf 303109)) (node (lf 2007189) (lf 8117360107336654782484) (lf 2007189) (lf 2007189)) (lf 6510321749) (lf 3391789)) (node (node (lf 3288473615) (lf 6493893502061884063756) (lf 3288473615) (lf 3288473615)) (node (lf 14161584323) (lf 7305793441184017317910) (lf 14161584323) (lf 14161584323)) (lf 9003074083391570215076) (lf 3539303)) (node (node (lf 14564139161) (lf 7231979437793722482700) (lf 14564139161) (lf 14564139161)) (node (lf 100344827939109294114897932) (lf 8191147090228696973344) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16175177957) (lf 112159246368844)) (node (node (lf 127005875314855) (lf 7010510423617259749390) (lf 127005875314855) (lf 127005875314855)) (node (lf 102762089264516544363790356) (lf 8191345257408394657840) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712130743) (lf 475182))) (node (node (node (lf 598033) (lf 136353804124246) (lf 598033) (lf 598033)) (node (lf 105015642742935) (lf 8191291198819703324692) (lf 105015642742935) (lf 105015642742935)) (lf 1843297) (lf 3227961)) (node (node (lf 14027071633) (lf 8117234002149041668108) (lf 14027071633) (lf 14027071633)) (node (lf 56630687948871) (lf 7305631313796454940698) (lf 56630687948871) (lf 56630687948871)) (lf 66528037642343) (lf 3219847)) (node (node (lf 1279072873855795212) (lf 8191327223218675843084) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 8117504253868195217548) (lf 7969876233336327274528) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 111225344864161882050265136) (lf 688133)) (node (node (lf 12416524455) (lf 7305793436785970806798) (lf 12416524455) (lf 12416524455)) (node (lf 122610110881943) (lf 7674737351848366751806) (lf 122610110881943) (lf 122610110881943)) (lf 136904835801273) (lf 918834387863830582))) (node (node (node (lf 1384601) (lf 639588119544446988) (lf 1384601) (lf 1384601)) (node (lf 12416639145) (lf 8117261029244364079126) (lf 12416639145) (lf 12416639145)) (lf 123710025212113) (lf 3440973)) (node (node (lf 10268876947) (lf 7010456379322219577356) (lf 10268876947) (lf 10268876947)) (node (lf 5973286981) (lf 7010591495007622332442) (lf 5973286981) (lf 5973286981)) (lf 136904835899561) (lf 8925954092)) (node (node (lf 6375858203) (lf 6789077437138304417806) (lf 6375858203) (lf 6375858203)) (node (lf 53331750412365) (lf 8117360116132747804708) (lf 53331750412365) (lf 53331750412365)) (lf 1007699) (lf 15436144742)) (node (node (lf 11068532857727317475340) (lf 7010438369321756573716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526963769431) (lf 8117504250012521594950) (lf 66526963769431) (lf 66526963769431)) (lf 211114286514272) (lf 131948912214074)))) (node (node (node (node (lf 1138823) (lf 1035940072803582028) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 7010483405318030360596) (lf 1466531) (lf 1466531)) (lf 14967087259) (lf 3490077)) (node (node (lf 112159649513604) (lf 1044959920871243838) (lf 112159649513604) (lf 112159649513604)) (node (lf 1564849) (lf 8191147084731138834454) (lf 1564849) (lf 1564849)) (lf 1859747) (lf 3342681)) (node (node (lf 3825475609) (lf 8117306059743079727116) (lf 3825475609) (lf 3825475609)) (node (lf 1663171) (lf 8191345245313766752282) (lf 1663171) (lf 1663171)) (lf 1859787) (lf 100064618840118)) (node (node (lf 55528357404707) (lf 8559982882616152113166) (lf 55528357404707) (lf 55528357404707)) (node (lf 8855446076609772716176) (lf 7010591507102250238000) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 7852564565) (lf 639020))) (node (node (node (lf 1351813) (lf 14362001492) (lf 1351813) (lf 1351813)) (node (lf 34638441930775) (lf 8117396136133673811988) (lf 34638441930775) (lf 34638441930775)) (lf 6241820749) (lf 3440943)) (node (node (lf 5435957261) (lf 8190993956846249820172) (lf 5435957261) (lf 5435957261)) (node (lf 42336097181763) (lf 8117504223624242528278) (lf 42336097181763) (lf 42336097181763)) (lf 108203214782563297027211302) (lf 3457387)) (node (node (lf 3959644171) (lf 8117423153333391573004) (lf 3959644171) (lf 3959644171)) (node (lf 112713566560397) (lf 7969822190140798730272) (lf 112713566560397) (lf 112713566560397)) (lf 7584211047) (lf 13691297868)) (node (node (lf 1035927981128999046) (lf 7674638246268285353998) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 52232775720983) (lf 7969849224932702535736) (lf 52232775720983) (lf 52232775720983)) (lf 1117028512710705334) (lf 131948912214062))) (node (node (node (lf 1106053) (lf 136354475212896) (lf 1106053) (lf 1106053)) (node (lf 9076653869361651925158) (lf 8560262109091584475156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510338137) (lf 3359035)) (node (node (lf 1543675923) (lf 5903633720499123699724) (lf 1543675923) (lf 1543675923)) (node (lf 127008023044291) (lf 8191075029336124031002) (lf 127008023044291) (lf 127008023044291)) (lf 108807751488355205487591464) (lf 3441021)) (node (node (lf 6375612443) (lf 5534689832924518449166) (lf 6375612443) (lf 6375612443)) (node (lf 8707854109071898083468) (lf 8117459193125526880288) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507057856721) (lf 1080981567373705302)) (node (node (lf 15637749925) (lf 8191246159524894654478) (lf 15637749925) (lf 15637749925)) (node (lf 122609976631447) (lf 8560226103384309628990) (lf 122609976631447) (lf 122609976631447)) (lf 9187586568371679461560) (lf 12214501430))) (node (node (node (lf 1006739467) (lf 1044959917650018318) (lf 1006739467) (lf 1006739467)) (node (lf 1515673) (lf 6493974572352735019030) (lf 1515673) (lf 1515673)) (lf 123710025113761) (lf 3440975)) (node (node (lf 84023517546404981246148614) (lf 7969687071156861091852) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7047159881) (lf 7231979445490303877146) (lf 7047159881) (lf 7047159881)) (lf 9150666052579048063144) (lf 136348368306220)) (node (node (lf 6375858191) (lf 7674521152677973508110) (lf 6375858191) (lf 6375858191)) (node (lf 101553901283135817486237712) (lf 8117459195324550135844) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2007267) (lf 16107044871)) (node (node (lf 34637770711055) (lf 8117243013746342936596) (lf 34637770711055) (lf 34637770711055)) (node (lf 103972048137830297449857048) (lf 8191327260602071187536) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3449251) (lf 15033172026)))) (node (node (node (node (lf 1335435) (lf 136353133035596) (lf 1335435) (lf 1335435)) (node (lf 1466533) (lf 7969714097152671875092) (lf 1466533) (lf 1466533)) (lf 14966939803) (lf 3195173)) (node (node (lf 81605370723237347941498886) (lf 1044959922616074328) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1515681) (lf 7969822184643240591382) (lf 1515681) (lf 1515681)) (lf 107598678076773038304280612) (lf 3375461)) (node (node (lf 10805780631) (lf 7010555458514021908492) (lf 10805780631) (lf 10805780631)) (node (lf 51132727140421) (lf 8117306070738196004896) (lf 51132727140421) (lf 51132727140421)) (lf 8389533805) (lf 112159112134714)) (node (node (lf 10773348923201055662084) (lf 7010483402019495477262) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1761491) (lf 8117423173124600873008) (lf 1761491) (lf 1761491)) (lf 8121147495) (lf 1080987063388209196))) (node (node (node (lf 319495) (lf 15435874388) (lf 319495) (lf 319495)) (node (lf 93696104730989123407855654) (lf 7305766418486741418004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15034196172) (lf 3211569)) (node (node (lf 9731956877) (lf 6124985642184786214924) (lf 9731956877) (lf 9731956877)) (node (lf 97926090784102505085681668) (lf 8191345243114743496726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 128108608413863) (lf 3359091)) (node (node (lf 6241394715) (lf 7969876222341210996748) (lf 6241394715) (lf 6241394715)) (node (lf 114912724033677) (lf 7305766425083811184672) (lf 114912724033677) (lf 114912724033677)) (lf 7449927727) (lf 123154362794062)) (node (node (lf 7046766631) (lf 7010591488410552565774) (lf 7046766631) (lf 7046766631)) (node (lf 103367511432038939215151126) (lf 7969876246530466807864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121032761) (lf 15301640238))) (node (node (node (lf 1646727) (lf 136354743648356) (lf 1646727) (lf 1646727)) (node (lf 1515577) (lf 6125012669280108625942) (lf 1515577) (lf 1515577)) (lf 6510321753) (lf 3506491)) (node (node (lf 14161191059) (lf 7674521151578461880332) (lf 14161191059) (lf 14161191059)) (node (lf 1035945575462789254) (lf 6789149501329412243482) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 132506789404873) (lf 3383707)) (node (node (lf 4228128783) (lf 7010429358823966933006) (lf 4228128783) (lf 4228128783)) (node (lf 52232238784527) (lf 8191291205416773091360) (lf 52232238784527) (lf 52232238784527)) (lf 1085498367919587536) (lf 1035953267547095140)) (node (node (lf 1400875) (lf 8560226076996030562318) (lf 1400875) (lf 1400875)) (node (lf 8191327264458147414166) (lf 8560280146579838173246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007675) (lf 125356540198966))) (node (node (node (lf 11476770955) (lf 1044959918455324698) (lf 11476770955) (lf 11476770955)) (node (lf 11585104751532957909034) (lf 7305631311597431685142) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 123709622460577) (lf 3342673)) (node (node (lf 963853893275631750) (lf 6125039685380314759180) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15638012103) (lf 8117423161029972967450) (lf 15638012103) (lf 15638012103)) (lf 893027) (lf 8926167086)) (node (node (lf 270361) (lf 8559964868217642598414) (lf 270361) (lf 270361)) (node (lf 123709085556937) (lf 7010555472807673069606) (lf 123709085556937) (lf 123709085556937)) (lf 2023635) (lf 16643981319)) (node (node (lf 91277957943850287122137102) (lf 6493947549655459119124) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 136903762043081) (lf 8560289163674697580624) (lf 136903762043081) (lf 136903762043081)) (lf 3178761) (lf 16643981370))))) (node (node (node (node (node (lf 286739) (lf 1117004865827668044) (lf 286739) (lf 286739)) (node (lf 11216124826914660876304) (lf 7969687075554907602964) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1008925627905540248) (lf 3195149)) (node (node (lf 11476885643) (lf 1044959919260631078) (lf 11476885643) (lf 11476885643)) (node (lf 1564735) (lf 8560009908611962896406) (lf 1564735) (lf 1564735)) (lf 1013431976446263456) (lf 3359063)) (node (node (lf 1677910037) (lf 7305631306099873546252) (lf 1677910037) (lf 1677910037)) (node (lf 15638077641) (lf 7969930273233320935450) (lf 15638077641) (lf 15638077641)) (lf 1958125) (lf 1105966)) (node (node (lf 123156108083344) (lf 7010456380421731205134) (lf 123156108083344) (lf 123156108083344)) (node (lf 132506252353737) (lf 8560118003799113007142) (lf 132506252353737) (lf 132506252353737)) (lf 1108019663920054450) (lf 1106044))) (node (node (node (lf 7158066364012550996100) (lf 15033172046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416491669) (lf 7010510426915794632724) (lf 12416491669) (lf 12416491669)) (lf 122059885199514) (lf 3211559)) (node (node (lf 1187857) (lf 5682236762817187397644) (lf 1187857) (lf 1187857)) (node (lf 4765294659) (lf 7969849206241004863510) (lf 4765294659) (lf 4765294659)) (lf 9003074085041039229124) (lf 3408231)) (node (node (lf 14563877013) (lf 7010591487311040937996) (lf 14563877013) (lf 14563877013)) (node (lf 100344827885064449117683724) (lf 7674638256163890004000) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8389501005) (lf 136348368306234)) (node (node (lf 88858040197222780681601030) (lf 8117288046444081840142) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933972254741) (lf 8117450194722365145136) (lf 48933972254741) (lf 48933972254741)) (lf 7986667575) (lf 1015852))) (node (node (node (lf 1630343) (lf 123159664394326) (lf 1630343) (lf 1630343)) (node (lf 135802102669463) (lf 8117450179329202356244) (lf 135802102669463) (lf 135802102669463)) (lf 6376054863) (lf 3522871)) (node (node (lf 11879456909) (lf 7305577262904345001996) (lf 11879456909) (lf 11879456909)) (node (lf 1026932878448541828) (lf 6789122479731647971354) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1908841) (lf 3252619)) (node (node (lf 6241394709) (lf 8191291194421656813580) (lf 6241394709) (lf 6241394709)) (node (lf 130305886822541) (lf 8560145022098342395936) (lf 130305886822541) (lf 130305886822541)) (lf 7584161841) (lf 126452763508820)) (node (node (lf 7046897705) (lf 7969849201842958352398) (lf 7046897705) (lf 7046897705)) (node (lf 119311441748119) (lf 8560289150480558047288) (lf 119311441748119) (lf 119311441748119)) (lf 136905641238745) (lf 1008906378532044854))) (node (node (node (lf 1253521) (lf 136355548954736) (lf 1253521) (lf 1253521)) (node (lf 1405189058262794264) (lf 7305604289999667413014) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 6510223393) (lf 3162439)) (node (node (lf 14161240211) (lf 6125012663782550487052) (lf 14161240211) (lf 14161240211)) (node (lf 5973286983) (lf 8117360110635189665818) (lf 5973286983) (lf 5973286983)) (lf 132506789388489) (lf 1105925)) (node (node (lf 6375563287) (lf 5903633721598635327502) (lf 6375563287) (lf 6375563287)) (node (lf 100949364644900102929432590) (lf 8191345248612301635616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1085497268139327664) (lf 15435874309)) (node (node (lf 26941055082509) (lf 5682272796012252938260) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 8560226106682844512324) (lf 1777753) (lf 1777753)) (lf 8389533793) (lf 12214829110)))) (node (node (node (node (lf 1204357) (lf 1008918475039309900) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 6125039689778361270292) (lf 1466419) (lf 1466419)) (lf 1117015867454455960) (lf 3195157)) (node (node (lf 81000834017446539126980612) (lf 1044959920468590648) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228309039) (lf 7010555464011580047382) (lf 4228309039) (lf 4228309039)) (lf 1876195) (lf 3211609)) (node (node (lf 2214797333) (lf 8191075021639542636556) (lf 2214797333) (lf 2214797333)) (node (lf 13758980291) (lf 8117540254620284813338) (lf 13758980291) (lf 13758980291)) (lf 1958115) (lf 1008906381149601846)) (node (node (lf 11476967587) (lf 7969687072256372719630) (lf 11476967587) (lf 11476967587)) (node (lf 1080978823225868432) (lf 8117423167627042734118) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 8121131093) (lf 131948912001068))) (node (node (node (lf 565253) (lf 16643981390) (lf 565253) (lf 565253)) (node (lf 1098979476094877844) (lf 8560081965106489327636) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 6510321741) (lf 3440941)) (node (node (lf 5435957263) (lf 7010402336126691033100) (lf 5435957263) (lf 5435957263)) (node (lf 13624729795) (lf 8117450180428713984022) (lf 13624729795) (lf 13624729795)) (lf 1892455) (lf 3309929)) (node (node (lf 7969822190145161576596) (lf 7305766414088694906892) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 114912724082885) (lf 8560081971703559094304) (lf 114912724082885) (lf 114912724082885)) (lf 16175177933) (lf 112159112200268)) (node (node (lf 819747502366670982) (lf 7305658328797149446158) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 102762974726248130400632852) (lf 8560280138883256778800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577781975) (lf 112155421147182))) (node (node (node (lf 598041) (lf 14362312790) (lf 598041) (lf 598041)) (node (lf 135802505322663) (lf 8560226080294565445652) (lf 135802505322663) (lf 135802505322663)) (lf 53332690051161) (lf 3277113)) (node (node (lf 14027202705) (lf 8191020978444014092300) (lf 14027202705) (lf 14027202705)) (node (lf 98530627489893313900199942) (lf 7674566195271317061658) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 66528037642341) (lf 3375485)) (node (node (lf 2214813719) (lf 8560262104693537964044) (lf 2214813719) (lf 2214813719)) (node (lf 8707800064226900869260) (lf 8117450185926272122912) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507192074449) (lf 1089620)) (node (node (lf 15637749927) (lf 8117450176030667472910) (lf 15637749927) (lf 15637749927)) (node (lf 135804250415303) (lf 8191246185913173721150) (lf 135804250415303) (lf 135804250415303)) (lf 1121531563521933528) (lf 112162400469046))) (node (node (node (lf 1646745) (lf 1044959917515800588) (lf 1646745) (lf 1646745)) (node (lf 12416639129) (lf 8191048005539336503318) (lf 12416639129) (lf 12416639129)) (lf 123710025212065) (lf 3457357)) (node (node (lf 83572884127876) (lf 7231817308207136849932) (lf 83572884127876) (lf 83572884127876)) (node (lf 7047028805) (lf 7969822186842263846938) (lf 7047028805) (lf 7047028805)) (lf 136905372803273) (lf 125353251864620)) (node (node (lf 4228046863) (lf 7010438366023221690382) (lf 4228046863) (lf 4228046863)) (node (lf 62127843434573) (lf 8117396144929766834212) (lf 62127843434573) (lf 62127843434573)) (lf 811059) (lf 131950456045680)) (node (node (lf 34637904994343) (lf 7305586274501646270484) (lf 34637904994343) (lf 34637904994343)) (node (lf 66526963769429) (lf 8191327255104513048646) (lf 66526963769429) (lf 66526963769429)) (lf 3162371) (lf 688186)))) (node (node (node (node (lf 1204359) (lf 126457528238156) (lf 1204359) (lf 1204359)) (node (lf 1466515) (lf 7231844334202947633172) (lf 1466515) (lf 1466515)) (lf 14832787611) (lf 3408159)) (node (node (lf 112159850864772) (lf 1022431477776384068) (lf 112159850864772) (lf 112159850864772)) (node (lf 1564833) (lf 8560081966206000955414) (lf 1564833) (lf 1564833)) (lf 1876069) (lf 3318163)) (node (node (lf 5972959257) (lf 6494001588452941152268) (lf 5972959257) (lf 5972959257)) (node (lf 1663115) (lf 8560280126788628873242) (lf 1663115) (lf 1663115)) (lf 1663147) (lf 12214255621)) (node (node (lf 10773096719422698307588) (lf 6125039686479826386958) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5839167571) (lf 8117396151526836600880) (lf 5839167571) (lf 5839167571)) (lf 16712114405) (lf 131948912214060))) (node (node (node (lf 1613957) (lf 123153624596564) (lf 1613957) (lf 1613957)) (node (lf 31339772698647) (lf 8191183112428646236180) (lf 31339772698647) (lf 31339772698647)) (lf 8389369941) (lf 3457327)) (node (node (lf 3288604689) (lf 5682263784414951669772) (lf 3288604689) (lf 3288604689)) (node (lf 55530236715075) (lf 8191291199919214952470) (lf 55530236715075) (lf 55530236715075)) (lf 131407277777095) (lf 3285391)) (node (node (lf 10403070090) (lf 8191210129628363997196) (lf 10403070090) (lf 10403070090)) (node (lf 121509793849485) (lf 8117396142730743578656) (lf 121509793849485) (lf 121509793849485)) (lf 7584211023) (lf 13691314252)) (node (node (lf 1035927981061849222) (lf 8117360104038119899150) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48934106488855) (lf 8117423177522647384120) (lf 48934106488855) (lf 48934106488855)) (lf 2039929) (lf 688174))) (node (node (node (lf 1187975) (lf 15033401440) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925142) (lf 8191345242015231868948) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510338129) (lf 3391803)) (node (node (lf 10134659219) (lf 6124994649384040972300) (lf 10134659219) (lf 10134659219)) (node (lf 963880284776317062) (lf 8560009910810986151962) (lf 963880284776317062) (lf 963880284776317062)) (lf 132506789404901) (lf 3473789)) (node (node (lf 2214780943) (lf 5682263785514463297550) (lf 2214780943) (lf 2214780943)) (node (lf 44535523139655) (lf 8191246169420499304480) (lf 44535523139655) (lf 44535523139655)) (lf 132507057856689) (lf 14362001413)) (node (node (lf 12416589993) (lf 8560181040999756775438) (lf 12416589993) (lf 12416589993)) (node (lf 122609976533143) (lf 8117540274411494113342) (lf 122609976533143) (lf 122609976533143)) (lf 1121531562716496056) (lf 8265105215404137693238))) (node (node (node (lf 1812045835) (lf 1044959918052671508) (lf 1812045835) (lf 1812045835)) (node (lf 2039993) (lf 6789122477532624715798) (lf 2039993) (lf 2039993)) (lf 123709890961617) (lf 3457359)) (node (node (lf 118209782161559) (lf 8117261023746805940236) (lf 118209782161559) (lf 118209782161559)) (node (lf 13490512069) (lf 7305766421785276301338) (lf 13490512069) (lf 13490512069)) (lf 8855486620552901755048) (lf 360453)) (node (node (lf 10551960982613844508694) (lf 7969669057857863204878) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 101553901350691461298487312) (lf 8117504231320823922724) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2007251) (lf 16107233392)) (node (node (lf 91277957943850287122169894) (lf 8191029990041315360788) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709622509769) (lf 8560262142076933308496) (lf 123709622509769) (lf 123709622509769)) (lf 3514795) (lf 15301640250)))) (node (node (node (node (lf 1597579) (lf 13691224140) (lf 1597579) (lf 1597579)) (node (lf 1466517) (lf 8117288049742616723476) (lf 1466517) (lf 1466517)) (lf 122060556353738) (lf 3227941)) (node (node (lf 79174434898054) (lf 1044959922884509788) (lf 79174434898054) (lf 79174434898054)) (node (lf 1450145) (lf 8191183113528157863958) (lf 1450145) (lf 1450145)) (lf 107598678076771388835266596) (lf 3424613)) (node (node (lf 12416393367) (lf 7231916387398939181068) (lf 12416393367) (lf 12416393367)) (node (lf 44535388872717) (lf 6789149504627947126816) (lf 44535388872717) (lf 44535388872717)) (lf 7584194605) (lf 123151745236997)) (node (node (lf 15369281699) (lf 7231844330904412749838) (lf 15369281699) (lf 15369281699)) (node (lf 1728707) (lf 8191210149419573297200) (lf 1728707) (lf 1728707)) (lf 8121147479) (lf 15033172012))) (node (node (node (lf 581639) (lf 1117024657037197396) (lf 581639) (lf 581639)) (node (lf 93696104730988573316399126) (lf 7674701299961603538964) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1826911) (lf 3244337)) (node (node (lf 10805715087) (lf 6493920523659648335884) (lf 10805715087) (lf 10805715087)) (node (lf 125907840344261) (lf 8560280124589605617686) (lf 125907840344261) (lf 125907840344261)) (lf 9076870068535266394310) (lf 3391859)) (node (node (lf 1812111373) (lf 8117450174931155845132) (lf 1812111373) (lf 1812111373)) (node (lf 130306960662733) (lf 7674701306558673305632) (lf 130306960662733) (lf 130306960662733)) (lf 7449731119) (lf 131950455947342)) (node (node (lf 3288670245) (lf 8191183109130111352846) (lf 3288670245) (lf 3288670245)) (node (lf 103367511405016791359471638) (lf 8117450199120411656248) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8120901689) (lf 15435874350))) (node (node (node (lf 1187973) (lf 15301836900) (lf 1187973) (lf 1187973)) (node (lf 1405154423445192728) (lf 6493947550754970746902) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 6510321745) (lf 3522875)) (node (node (lf 10403111059) (lf 7969669056758351577100) (lf 10403111059) (lf 10403111059)) (node (lf 1035945575395639430) (lf 7010510430214329516058) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132506789404841) (lf 3178881)) (node (node (lf 6375612431) (lf 7674512145478718750734) (lf 6375612431) (lf 6375612431)) (node (lf 52232104501263) (lf 8560226086891635212320) (lf 52232104501263) (lf 52232104501263)) (lf 1085498367919587504) (lf 15301640197)) (node (node (lf 3154485291) (lf 8117540248023215046670) (lf 3154485291) (lf 3154485291)) (node (lf 9076798002144061571222) (lf 8117459212916736180292) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8389501021) (lf 126456051843126))) (node (node (node (lf 13624254603) (lf 1022421579755667488) (lf 13624254603) (lf 13624254603)) (node (lf 11585104751532957909018) (lf 7674566193072293806102) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1013431976714764496) (lf 3375445)) (node (node (lf 7896026202252887867526) (lf 6493974566855176880140) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14027399365) (lf 8191210137324945391642) (lf 14027399365) (lf 14027399365)) (lf 892971) (lf 117656804573230)) (node (node (lf 270353) (lf 5903651735997144842254) (lf 270353) (lf 270353)) (node (lf 132505178579145) (lf 8117360117232259432486) (lf 132505178579145) (lf 132505178579145)) (lf 2023603) (lf 16644104312)) (node (node (lf 91277957943849737030778894) (lf 6789095454835348815892) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 136903762043033) (lf 8191345279398627213400) (lf 136903762043033) (lf 136903762043033)) (lf 3227913) (lf 1015866))))) (node (node (node (node (node (lf 548899) (lf 13690896460) (lf 548899) (lf 548899)) (node (lf 16174686377) (lf 8117261028144852451348) (lf 16174686377) (lf 16174686377)) (lf 1117015867454570648) (lf 3244301)) (node (node (lf 13624369291) (lf 1044959919931719728) (lf 13624369291) (lf 13624369291)) (node (lf 34638576148527) (lf 8117306065240637866006) (lf 34638576148527) (lf 34638576148527)) (lf 1013430876934635680) (lf 3408215)) (node (node (lf 2214797335) (lf 7674566187574735667212) (lf 2214797335) (lf 2214797335)) (node (lf 15638143177) (lf 8117504225823265783834) (lf 15638143177) (lf 15638143177)) (lf 1941731) (lf 100064484081718)) (node (node (lf 1335331) (lf 7231817309306648477710) (lf 1335331) (lf 1335331)) (node (lf 132506252353681) (lf 7305766428382346068006) (lf 132506252353681) (lf 132506252353681)) (lf 2007157) (lf 376876))) (node (node (node (lf 106501) (lf 15435874382) (lf 106501) (lf 106501)) (node (lf 16443187349) (lf 7010555462912068419604) (lf 16443187349) (lf 16443187349)) (lf 1810525) (lf 3260711)) (node (node (lf 1140973581) (lf 5903597691702104670220) (lf 1140973581) (lf 1140973581)) (node (lf 13356277955) (lf 8117423158830949711894) (lf 13356277955) (lf 13356277955)) (lf 9003074085041039229092) (lf 3424615)) (node (node (lf 12416458905) (lf 8117396131735627300876) (lf 12416458905) (lf 12416458905)) (node (lf 100344827939109294114947084) (lf 7969786161343779700768) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8389500973) (lf 1089594)) (node (node (lf 88859811084653856798556166) (lf 8191075022739054264334) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132995510293) (lf 8117504237917893689392) (lf 51132995510293) (lf 51132995510293)) (lf 16712130791) (lf 1008906378532012078))) (node (node (node (lf 598023) (lf 126458199326806) (lf 598023) (lf 598023)) (node (lf 105015642841239) (lf 8117459186528457113620) (lf 105015642841239) (lf 105015642841239)) (lf 15101321431) (lf 3178809)) (node (node (lf 14026940557) (lf 7674512144379207122956) (lf 14026940557) (lf 14026940557)) (node (lf 1026932878649892996) (lf 7010483408616565243930) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 62129454243941) (lf 3449251)) (node (node (lf 6241394701) (lf 8560226075896518934540) (lf 6241394701) (lf 6241394701)) (node (lf 130306960629901) (lf 7305793446681575456800) (lf 130306960629901) (lf 130306960629901)) (lf 62129454063665) (lf 126452897726548)) (node (node (lf 11342766245) (lf 8117423154432903200782) (lf 11342766245) (lf 11342766245)) (node (lf 122610110881991) (lf 7969876249829001691198) (lf 122610110881991) (lf 122610110881991)) (lf 136905641238713) (lf 12214288438))) (node (node (node (lf 1384593) (lf 16107143280) (lf 1384593) (lf 1384593)) (node (lf 1515703) (lf 7674539171474529533974) (lf 1515703) (lf 1515703)) (lf 106389051217826615441096736) (lf 3211591)) (node (node (lf 1220629) (lf 6493947545257412608012) (lf 1220629) (lf 1220629)) (node (lf 7047028807) (lf 8191147086930162090010) (lf 7047028807) (lf 7047028807)) (lf 132506789388457) (lf 8925855788)) (node (node (lf 4228079631) (lf 6124994650483552600078) (lf 4228079631) (lf 4228079631)) (node (lf 100949364644899552838074382) (lf 8560280130087163756576) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 958547) (lf 15436128358)) (node (node (lf 90673421184014633310388236) (lf 5903633724897170210836) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 53332287348821) (lf 8560262135479863541828) (lf 53332287348821) (lf 53332287348821)) (lf 8121098337) (lf 13690830906)))) (node (node (node (node (lf 1335429) (lf 123158993305676) (lf 1335429) (lf 1335429)) (node (lf 3959873587) (lf 6493974571253223391252) (lf 3959873587) (lf 3959873587)) (lf 14967087315) (lf 3162391)) (node (node (lf 79174300680324) (lf 1022431477373730878) (lf 79174300680324) (lf 79174300680324)) (node (lf 1564854) (lf 7674638250666331865110) (lf 1564854) (lf 1564854)) (lf 1892579) (lf 3277145)) (node (node (lf 3825410069) (lf 8560009903114404757516) (lf 3825410069) (lf 3825410069)) (node (lf 1679563) (lf 8191327230915257237530) (lf 1679563) (lf 1679563)) (lf 1958091) (lf 1026920779524898870)) (node (node (lf 11476983971) (lf 8117261024846317568014) (lf 11476983971) (lf 11476983971)) (node (lf 1080987069898653840) (lf 8117504232420335550502) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 8389566565) (lf 475180))) (node (node (node (lf 1155205) (lf 1015886) (lf 1155205) (lf 1155205)) (node (lf 1499191) (lf 7010591491709087449108) (lf 1499191) (lf 1499191)) (lf 8389402717) (lf 3457325)) (node (node (lf 2214731789) (lf 7674485122781442850828) (lf 2214731789) (lf 2214731789)) (node (lf 8338874188302428700867) (lf 8117459187627968741398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 108203214782563847118798918) (lf 3359083)) (node (node (lf 1269787) (lf 7674701295563557027852) (lf 1269787) (lf 1269787)) (node (lf 121510062301387) (lf 7010591498306157215776) (lf 121510062301387) (lf 121510062301387)) (lf 15906676941) (lf 963882479503720524)) (node (node (lf 1035920284480454790) (lf 8117315068041846112270) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 102762974726248130400518164) (lf 8560289146082511536176) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16577781943) (lf 13690830894))) (node (node (node (lf 598057) (lf 126458870415456) (lf 598057) (lf 598057)) (node (lf 135802505322647) (lf 8117540251321749930004) (lf 135802505322647) (lf 135802505322647)) (lf 6510338141) (lf 3309881)) (node (node (lf 7674638256168252850316) (lf 8559955859918876213260) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 98531217821732469624815622) (lf 7969714100451206758426) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 66527500738633) (lf 3391869)) (node (node (lf 2214813711) (lf 8191345237617185357836) (lf 2214813711) (lf 2214813711)) (node (lf 8707854109071898132620) (lf 7674737335355692335136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507192074417) (lf 1106004)) (node (node (lf 11879653541) (lf 8560172033800502018062) (lf 11879653541) (lf 11879653541)) (node (lf 119311441649815) (lf 8117504245614475083838) (lf 119311441649815) (lf 119311441649815)) (lf 1121531563521933496) (lf 1116992771199713334))) (node (node (node (lf 1646761) (lf 1022425976594284558) (lf 1646761) (lf 1646761)) (node (lf 16711622839) (lf 8559982887014198624278) (lf 16711622839) (lf 16711622839)) (lf 123710025179345) (lf 3490125)) (node (node (lf 1237015) (lf 7305604284502109274124) (lf 1237015) (lf 1237015)) (node (lf 5973352521) (lf 8117396139432208695322) (lf 5973352521) (lf 5973352521)) (lf 136905372803241) (lf 126452763508780)) (node (node (lf 6375530511) (lf 7231799294908138962958) (lf 6375530511) (lf 6375530511)) (node (lf 62127843434513) (lf 8117423166527531106340) (lf 62127843434513) (lf 62127843434513)) (lf 111830139851395718072385586) (lf 16107044869)) (node (node (lf 26941189316623) (lf 7674521155976508391444) (lf 26941189316623) (lf 26941189316623)) (node (lf 103971162662587912732344344) (lf 8191345269503022563398) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3293443) (lf 1008923970718318650)))) (node (node (node (node (lf 1597575) (lf 131955086458956) (lf 1597575) (lf 1597575)) (node (lf 12282388643) (lf 7305631310497920057364) (lf 12282388643) (lf 12282388643)) (lf 14832722075) (lf 3490079)) (node (node (lf 1171471) (lf 1044959921273897028) (lf 1171471) (lf 1171471)) (node (lf 12819243169) (lf 7010591492808599076886) (lf 12819243169) (lf 12819243169)) (lf 57731139018789) (lf 3490145)) (node (node (lf 5973155865) (lf 7010510422517748121612) (lf 5973155865) (lf 5973155865)) (node (lf 1679437) (lf 8560289133987883630618) (lf 1679437) (lf 1679437)) (lf 1071986468854513834) (lf 12214902838)) (node (node (lf 88255274378863047984037892) (lf 6493974567954688507918) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5704933443) (lf 8560118009296671146032) (lf 5704933443) (lf 5704933443)) (lf 2040053) (lf 688172))) (node (node (node (lf 122887) (lf 15033172052) (lf 122887) (lf 122887)) (node (lf 30239992635415) (lf 8560117993903508357140) (lf 30239992635415) (lf 30239992635415)) (lf 8389369933) (lf 3506479)) (node (node (lf 5436088337) (lf 5903624713299868942348) (lf 5436088337) (lf 5436088337)) (node (lf 55530505183301) (lf 8560226081394077073430) (lf 55530505183301) (lf 55530505183301)) (lf 135805324288199) (lf 3457393)) (node (node (lf 2214813717) (lf 8560145011103226118156) (lf 2214813717) (lf 2214813717)) (node (lf 121510062301381) (lf 8191183119025716002848) (lf 121510062301381) (lf 121510062301381)) (lf 7584210991) (lf 9060384846)) (node (node (lf 3288670247) (lf 8191147080333092323342) (lf 3288670247) (lf 3288670247)) (node (lf 52232641372183) (lf 8191210153817619808312) (lf 52232641372183) (lf 52232641372183)) (lf 8121131065) (lf 14362001454))) (node (node (node (lf 1253511) (lf 126459138850916) (lf 1253511) (lf 1253511)) (node (lf 9076626847213796245654) (lf 8560280123490093989908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332689952801) (lf 3440955)) (node (node (lf 10403094675) (lf 6493929530858903093260) (lf 10403094675) (lf 10403094675)) (node (lf 1035937878814244998) (lf 7010501423015074758682) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 136904835916005) (lf 3506557)) (node (node (lf 4228128791) (lf 5903624714399380570126) (lf 4228128791) (lf 4228128791)) (node (lf 52232238784583) (lf 7969930276531855818784) (lf 52232238784583) (lf 52232238784583)) (lf 132507057660081) (lf 14362402902)) (node (node (lf 15637815465) (lf 8117504219226196017166) (lf 15637815465) (lf 15637815465)) (node (lf 135804653068439) (lf 8191327250706466537534) (lf 135804653068439) (lf 135804653068439)) (lf 1121530463204868280) (lf 117659958689846))) (node (node (node (lf 9597722763) (lf 1022421579084578838) (lf 9597722763) (lf 9597722763)) (node (lf 16711622825) (lf 7010483406417541988374) (lf 16711622825) (lf 16711622825)) (lf 123709890961569) (lf 3490127)) (node (node (lf 118209782145171) (lf 8191048000041778364428) (lf 118209782145171) (lf 118209782145171)) (node (lf 14027399367) (lf 7674701303260138422298) (lf 14027399367) (lf 14027399367)) (lf 9150634525732254580904) (lf 8925954094)) (node (node (lf 10551960982613844508686) (lf 8117243010447808053262) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 101553901350691461298454544) (lf 8117540260117842952228) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2007219) (lf 16643981317)) (node (node (lf 91277957880799342247591950) (lf 5903651739295679725588) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 136904298930391) (lf 8191345275000580702288) (lf 136904298930391) (lf 136904298930391)) (lf 3547567) (lf 15435874362)))) (node (node (node (node (lf 1335443) (lf 131948912214094) (lf 1335443) (lf 1335443)) (node (lf 1515685) (lf 8191075026037589147668) (lf 1515685) (lf 1515685)) (lf 122060556353690) (lf 3260709)) (node (node (lf 79174434898054) (lf 1044959923018727518) (lf 79174434898054) (lf 79174434898054)) (node (lf 12416589985) (lf 7231979443291280621590) (lf 12416589985) (lf 12416589985)) (lf 130307766132933) (lf 3457381)) (node (node (lf 14563877015) (lf 7674638245168773726220) (lf 14563877015) (lf 14563877015)) (node (lf 51132727140365) (lf 7010510433512864399392) (lf 51132727140365) (lf 51132727140365)) (lf 8389501029) (lf 125353251864634)) (node (node (lf 1026913085091496068) (lf 7305631307199385174030) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1728659) (lf 8560145030894435418160) (lf 1728659) (lf 1728659)) (lf 8121147447) (lf 15301640236))) (node (node (node (lf 1171591) (lf 16107044948) (lf 1171591) (lf 1171591)) (node (lf 105015777091763) (lf 7969849205141493235732) (lf 105015777091763) (lf 105015777091763)) (lf 53332690001999) (lf 3260721)) (node (node (lf 11879456911) (lf 6789068428839538032652) (lf 11879456911) (lf 11879456911)) (node (lf 918844288368394372) (lf 8560289131788860375062) (lf 918844288368394372) (lf 918844288368394372)) (lf 9076870068535266394278) (lf 3424627)) (node (node (lf 6241345557) (lf 8191237151226128269324) (lf 6241345557) (lf 6241345557)) (node (lf 121510062301325) (lf 7969849211738563002400) (lf 121510062301325) (lf 121510062301325)) (lf 16175194343) (lf 638981)) (node (node (lf 3825541157) (lf 7231979438893234110478) (lf 3825541157) (lf 3825541157)) (node (lf 103367511432038389123694614) (lf 8117504242315940200504) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 66527500640313) (lf 16107044910))) (node (node (node (lf 1253509) (lf 131956831289446) (lf 1253509) (lf 1253509)) (node (lf 1405189058262908952) (lf 6789095455934860443670) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 6510321697) (lf 3350935)) (node (node (lf 12013723795) (lf 8117243009348296425484) (lf 12013723795) (lf 12013723795)) (node (lf 1646665) (lf 8117315074638915878938) (lf 1646665) (lf 1646665)) (lf 136904835915977) (lf 3277185)) (node (node (lf 6375858209) (lf 8117234003248553295886) (lf 6375858209) (lf 6375858209)) (node (lf 100949364644900102929465414) (lf 8117540257918819696672) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8892402629997261095088) (lf 15301910628)) (node (node (lf 3959791659) (lf 8191327224318187470862) (lf 3959791659) (lf 3959791659)) (node (lf 9076770979996205891734) (lf 7969930296323065118788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14020088513050675347548) (lf 131953610063926))) (node (node (node (lf 10403045515) (lf 1044959918857977888) (lf 10403045515) (lf 10403045515)) (node (lf 11585104751532957843482) (lf 7969714098252183502870) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 8302034753247350751392) (lf 3424597)) (node (node (lf 963870386017198214) (lf 6789122472035066576908) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 14564270277) (lf 8117450182627737239578) (lf 14564270277) (lf 14564270277)) (lf 811051) (lf 125353251864622)) (node (node (lf 794657) (lf 6125012664882062114830) (lf 794657) (lf 794657)) (node (lf 132506252353741) (lf 8560081975002093977638) (lf 132506252353741) (lf 132506252353741)) (lf 1859795) (lf 1015813)) (node (node (lf 1450033) (lf 7010456383720266088468) (lf 1450033) (lf 1450033)) (node (lf 136904298930377) (lf 8560289168072744091736) (lf 136904298930377) (lf 136904298930377)) (lf 3260681) (lf 112158508171340))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963882478765523020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174686353) (lf 8191048004439824875540) (lf 16174686353) (lf 16174686353)) (lf 1117012018962432152) (lf 3326221)) (node (node (lf 1155085) (lf 1022421581366280248) (lf 1155085) (lf 1155085)) (node (lf 4228341815) (lf 7674593214670058078230) (lf 4228341815) (lf 4228341815)) (lf 827491) (lf 3424599)) (node (node (lf 3825410071) (lf 7969714092754625363980) (lf 3825410071) (lf 3825410071)) (node (lf 1663051) (lf 8191291202118238208026) (lf 1663051) (lf 1663051)) (lf 1941707) (lf 100064484294710)) (node (node (lf 2617548835) (lf 7305604285601620901902) (lf 2617548835) (lf 2617548835)) (node (lf 1080987069898653896) (lf 7674701309857208188966) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 8389599349) (lf 1080963973643681836))) (node (node (node (lf 172037) (lf 16107044942) (lf 172037) (lf 172037)) (node (lf 1351829) (lf 7674638249566820237332) (lf 1351829) (lf 1351829)) (lf 68725987057749) (lf 3375405)) (node (node (lf 2214731791) (lf 6124958620587021942796) (lf 2214731791) (lf 2214731791)) (node (lf 13624713411) (lf 8191210135125922136086) (lf 13624713411) (lf 13624713411)) (lf 9003056068993060733092) (lf 3457383)) (node (node (lf 14563942553) (lf 8191183108030599725068) (lf 14563942553) (lf 14563942553)) (node (lf 100344827939107644646129676) (lf 8117360113933724549152) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7315497005) (lf 1105978)) (node (node (lf 88859811120682653817520134) (lf 8560009904213916385294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102762974726248130400632900) (lf 8191291214212866113584) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130775) (lf 12214255662))) (node (node (node (lf 598021) (lf 131955757547606) (lf 598021) (lf 598021)) (node (lf 100617327796375) (lf 8117504222524730900500) (lf 100617327796375) (lf 100617327796375)) (lf 15034212566) (lf 3211577)) (node (node (lf 11879587985) (lf 7969660049559096819724) (lf 11879587985) (lf 11879587985)) (node (lf 1630279) (lf 7231844337501482516506) (lf 1630279) (lf 1630279)) (lf 66527500755045) (lf 3187075)) (node (node (lf 6241296397) (lf 8117540246923703418892) (lf 6241296397) (lf 6241296397)) (node (lf 8707854109071898132676) (lf 7674728328156437577760) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7583965233) (lf 131950455947348)) (node (node (lf 11879653543) (lf 8191210130727875624974) (lf 11879653543) (lf 11879653543)) (node (lf 135804653084887) (lf 8117450202418946539582) (lf 135804653084887) (lf 135804653084887)) (lf 136905641107641) (lf 9150503894947532996662))) (node (node (node (lf 1646737) (lf 16644014200) (lf 1646737) (lf 1646737)) (node (lf 16711622839) (lf 7969687076654419230742) (lf 16711622839) (lf 16711622839)) (lf 123710025212121) (lf 3375437)) (node (node (lf 10182981044251920580612) (lf 6789095450437302304780) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5436416069) (lf 8560081968405024210970) (lf 5436416069) (lf 5436416069)) (lf 136904835899593) (lf 100064484048940)) (node (node (lf 6375563279) (lf 6493929531958414721038) (lf 6375563279) (lf 6375563279)) (node (lf 1712209) (lf 8560289137286418513952) (lf 1712209) (lf 1712209)) (lf 958515) (lf 15435874311)) (node (node (lf 11068532859376786292748) (lf 6789077440436839301140) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 66526426882133) (lf 8191345268403510935620) (lf 66526426882133) (lf 66526426882133)) (lf 211114554949728) (lf 639034)))) (node (node (node (node (lf 1597573) (lf 125358016593996) (lf 1597573) (lf 1597573)) (node (lf 1499315) (lf 6789122476433113088020) (lf 1499315) (lf 1499315)) (lf 14967087307) (lf 3293463)) (node (node (lf 918813498284261508) (lf 1022435875420307518) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1564857) (lf 8117360108436166410262) (lf 1564857) (lf 1564857)) (lf 1859779) (lf 3293529)) (node (node (lf 5972893717) (lf 7231862344203410636812) (lf 5972893717) (lf 5972893717)) (node (lf 13758980235) (lf 8560262112390119358490) (lf 13758980235) (lf 13758980235)) (lf 1958059) (lf 1080963975187660854)) (node (node (lf 1351717) (lf 8191048001141289992206) (lf 1351717) (lf 1351717)) (node (lf 1080987069898621072) (lf 8191345251910836518950) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 8389566549) (lf 13690830892))) (node (node (node (lf 1220741) (lf 117656066375764) (lf 1220741) (lf 1220741)) (node (lf 34638441930791) (lf 7969822183543728963604) (lf 34638441930791) (lf 34638441930791)) (lf 68725718556749) (lf 3408175)) (node (node (lf 3288473613) (lf 8117206980551277395980) (lf 3288473613) (lf 3288473613)) (node (lf 1613893) (lf 8191246163922941165590) (lf 1613893) (lf 1613893)) (lf 108203214782563847118798886) (lf 3391851)) (node (node (lf 483355) (lf 7969849200743446724620) (lf 483355) (lf 483355)) (node (lf 114912724082829) (lf 7231952427191074488352) (lf 114912724082829) (lf 114912724082829)) (lf 1957999) (lf 13690830853)) (node (node (lf 8486322021408760414342) (lf 7010555459613533536270) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1761367) (lf 7674701319752812838968) (lf 1761367) (lf 1761367)) (lf 16577650871) (lf 639022))) (node (node (node (lf 79791760605869320014184452) (lf 131956428636256) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7010591510958326464662) (lf 8191327227616722354196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332690018385) (lf 3326265)) (node (node (lf 1204243) (lf 5682272791614206427148) (lf 1204243) (lf 1204243)) (node (lf 127008023060679) (lf 8117288053041151606810) (lf 127008023060679) (lf 127008023060679)) (lf 66527500738601) (lf 3416479)) (node (node (lf 4228128795) (lf 8560280119092047478796) (lf 4228128795) (lf 4228128795)) (node (lf 8707854107422429315212) (lf 7969885240535582031904) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507191877809) (lf 1008923973335646294)) (node (node (lf 12416524453) (lf 8117459183229922230286) (lf 12416524453) (lf 12416524453)) (node (lf 135804250415255) (lf 8191291221909447508030) (lf 135804250415255) (lf 135804250415255)) (lf 1121531563521802424) (lf 12214452278))) (node (node (node (lf 7379454317793767374980) (lf 1022439170734014478) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1515689) (lf 6125039690877872898070) (lf 1515689) (lf 1515689)) (lf 123710025179297) (lf 3359055)) (node (node (lf 5838921751) (lf 7674539165976971395084) (lf 5838921751) (lf 5838921751)) (node (lf 7047094345) (lf 8191183115727181119514) (lf 7047094345) (lf 7047094345)) (lf 9150666052579048063176) (lf 131950321729580)) (node (node (lf 6375858199) (lf 7305586271203111387150) (lf 6375858199) (lf 6375858199)) (node (lf 101553901350691461298487368) (lf 7969876235535350530084) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 2023669) (lf 16107217008)) (node (node (lf 34637904994319) (lf 7969669061156398088212) (lf 34637904994319) (lf 34637904994319)) (node (lf 103972048137830297584074776) (lf 8117540284307098763344) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3416479) (lf 14362001466)))) (node (node (node (node (lf 1204363) (lf 1117004866096398412) (lf 1204363) (lf 1204363)) (node (lf 1515699) (lf 7674566191972782178324) (lf 1515699) (lf 1515699)) (lf 14967005339) (lf 3178789)) (node (node (lf 5301985295) (lf 1044959922079203408) (lf 5301985295) (lf 5301985295)) (node (lf 1515697) (lf 7674674279463350894614) (lf 1515697) (lf 1515697)) (lf 107598678076773038304280644) (lf 3514795)) (node (node (lf 10268893333) (lf 6789194529629104635916) (lf 10268893333) (lf 10268893333)) (node (lf 51132458688581) (lf 7010501426313609642016) (lf 51132458688581) (lf 51132458688581)) (lf 7584194661) (lf 12214919222)) (node (node (lf 10773348921001831055364) (lf 6789122473134578204686) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5704933395) (lf 7674701315354766327856) (lf 5704933395) (lf 5704933395)) (lf 2007269) (lf 14362001452))) (node (node (node (lf 188423) (lf 15301640276) (lf 188423) (lf 188423)) (node (lf 34638307581975) (lf 7231979442191768993812) (lf 34638307581975) (lf 34638307581975)) (lf 15101305037) (lf 3522863)) (node (node (lf 5436219409) (lf 6051198665889813790732) (lf 5436219409) (lf 5436219409)) (node (lf 55531042086981) (lf 8191327228716233981974) (lf 55531042086981) (lf 55531042086981)) (lf 135805324288167) (lf 3482023)) (node (node (lf 2214813709) (lf 7305793435686459179020) (lf 2214813709) (lf 2214813709)) (node (lf 130306155323589) (lf 7231979448788838760480) (lf 130306155323589) (lf 130306155323589)) (lf 7449927759) (lf 117656804573262)) (node (node (lf 3825541159) (lf 8560081961807954444302) (lf 3825541159) (lf 3825541159)) (node (lf 103367511432038939215151174) (lf 7674728341350577111096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121032793) (lf 15033172014))) (node (node (node (lf 1384583) (lf 131956697071716) (lf 1384583) (lf 1384583)) (node (lf 9076653869361651826838) (lf 5903651740395191353366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510338081) (lf 3473723)) (node (node (lf 12013707411) (lf 7010438364923710062604) (lf 12013707411) (lf 12013707411)) (node (lf 8486466154191170060422) (lf 8117306067439661121562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136905372803303) (lf 3539325)) (node (node (lf 6375612439) (lf 6124985643284297842702) (lf 6375612439) (lf 6375612439)) (node (lf 44535523106831) (lf 8117504229121800667168) (lf 44535523106831) (lf 44535523106831)) (lf 132506789224625) (lf 15033491552)) (node (node (lf 15637881001) (lf 8191291195521168441358) (lf 15637881001) (lf 15637881001)) (node (lf 9076798002144061571270) (lf 8191345265104976052286) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1024123) (lf 123157516910646))) (node (node (node (lf 10403029131) (lf 1044959918186889238) (lf 10403029131) (lf 10403029131)) (node (lf 16711622809) (lf 7231844335302459260950) (lf 16711622809) (lf 16711622809)) (lf 123709890896033) (lf 3244369)) (node (node (lf 819738705199775878) (lf 8559982881516640485388) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 14564270279) (lf 7969849208440028119066) (lf 14564270279) (lf 14564270279)) (lf 9150666052579047833768) (lf 9060335662)) (node (node (lf 1318945) (lf 8191029986742780477454) (lf 1318945) (lf 1318945)) (node (lf 101553901350691461164236816) (lf 6789194543922755797030) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2023651) (lf 16644087928)) (node (node (lf 91277957943850287122169870) (lf 6125012668180596998164) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709622509721) (lf 8560280156475442823248) (lf 123709622509721) (lf 123709622509721)) (lf 3383707) (lf 16107044922)))) (node (node (node (node (lf 1597587) (lf 688206) (lf 1597587) (lf 1597587)) (node (lf 1515669) (lf 8560009907512451268628) (lf 1515669) (lf 1515669)) (lf 122060556288154) (lf 3309861)) (node (node (lf 9664848006) (lf 5460875833932270125068) (lf 9664848006) (lf 9664848006)) (node (lf 104465954111648) (lf 7305766419586253045782) (lf 104465954111648) (lf 104465954111648)) (lf 134705812644037) (lf 3506533)) (node (node (lf 10805780629) (lf 8117360102938608271372) (lf 10805780629) (lf 10805780629)) (node (lf 51132458639373) (lf 6789194540624220913696) (lf 51132458639373) (lf 51132458639373)) (lf 7315693645) (lf 126452763508794)) (node (node (lf 1368103) (lf 7674566188674247294990) (lf 1368103) (lf 1368103)) (node (lf 51133264076869) (lf 7674728336952530599984) (lf 51133264076869) (lf 51133264076869)) (lf 7986798679) (lf 16107044908))) (node (node (node (lf 1237127) (lf 16643981396) (lf 1237127) (lf 1237127)) (node (lf 101717107957911) (lf 8117423157731438084116) (lf 101717107957911) (lf 101717107957911)) (lf 6510338135) (lf 3309873)) (node (node (lf 14026940559) (lf 7010429357724455305228) (lf 14026940559) (lf 14026940559)) (node (lf 8412634141899923931268) (lf 6125039693076896153626) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9076843046387410583718) (lf 3473779)) (node (node (lf 6241345549) (lf 8117459182130410602508) (lf 6241345549) (lf 6241345549)) (node (lf 130306155323533) (lf 8117423164328507850784) (lf 130306155323533) (lf 130306155323533)) (lf 1974385) (lf 1105998)) (node (node (lf 3825606697) (lf 7305766415188206534670) (lf 3825606697) (lf 3825606697)) (node (lf 122610110882003) (lf 8191327247407931654200) (lf 122610110882003) (lf 122610110882003)) (lf 136905775456473) (lf 16643981358))) (node (node (node (lf 1384581) (lf 136354877866086) (lf 1384581) (lf 1384581)) (node (lf 11511308765289750265880) (lf 7010456384819777716246) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 6510288977) (lf 3547567)) (node (node (lf 14161207443) (lf 8191029985643268849676) (lf 14161207443) (lf 14161207443)) (node (lf 4899528773) (lf 7010555466210603302938) (lf 4899528773) (lf 4899528773)) (lf 136904835915945) (lf 3309953)) (node (node (lf 1812127759) (lf 8191020979543525720078) (lf 1812127759) (lf 1812127759)) (node (lf 100949364581849158054887438) (lf 8191327234213792120864) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 1085498367919390896) (lf 15301927012)) (node (node (lf 3959808043) (lf 8191345238716696985614) (lf 3959808043) (lf 3959808043)) (node (lf 9076798002144061472918) (lf 8117504248913009967172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8389599345) (lf 1116992771468492854))) (node (node (node (lf 11476787339) (lf 1044959919126413348) (lf 11476787339) (lf 11476787339)) (node (lf 11585104749883086422042) (lf 8117288050842128351254) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1013431976714764448) (lf 3473749)) (node (node (lf 963870385950048390) (lf 7010483400919983849484) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15638012101) (lf 8117459189826991996954) (lf 15638012101) (lf 15638012101)) (lf 614443) (lf 376837)) (node (node (lf 15100813465) (lf 6493947546356924235790) (lf 15100813465) (lf 15100813465)) (node (lf 123709085556881) (lf 7010591501604692099110) (lf 123709085556881) (lf 123709085556881)) (lf 1859763) (lf 1089660)) (node (node (lf 62125695688749) (lf 7305604288900155785236) (lf 62125695688749) (lf 62125695688749)) (lf 136904298930329) (lf 3293449) (lf 13690847308))))))
set_option maxRecDepth 524288 in
private def p19737 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x185634b86148c231a5c30846b18d6e1ac234dc6b70d6919f6362867c8d231b1434d465d8cba1a4233cc65d0cf11aae32e86e08d271a4c355463f8d2618fa30fc6930c3d198634986de8c431b2433045eb8d8e17aa2ffc6c70c4115b6360856c8bf31afc2b6404f8bfe013a2f6c5f9009d001e2f6800684f3176413c427b8bb209ea13fc5d904fd17762eb85dc8933121c24c449b890e126a605c04318152b6601e8ad88e87123c3a14c2b807e30aa632c59518c9310e01e8c4298d312346344c79838a308a63bc0c3011930d62458c349837010c60d4401807e1002608c1c518211ae60e586b898eb01dc04641ad808206b20d7c041035d06ce02081b285af010c16b42db80860b6a16ac04305a90b4e02182d285b3010c16c41b1808206c20cec031033902460168090855b123c15640eb805e03aa050c03d0141130624684c081f300fc07c40fb807e03ea07fc03f01fd03f601f80fc813f00f404f409d807a0272047c02d011d024e016809281ef00fc07b44a589161292253c48b094d12fe24684be897b123425e44bb891a12ea15fc033057d0af601982bc858700cc16142c180660b02162c033058912a624584a898c700f463144a38a52128a619c041186517ae2f5800686eb02dc17083748137026c03f80810a2931ae46889e50276295a631c0bf15b3020404e4a438b2613842e5499b80860f621b0c30906d20d822eacb4b092a2c622e9c5d30ade17523acc931147e050459f474385ee0bf4156471f87fa318a386c135028223ca383c11d0236173a37ec6fd0286051446546fd94a605044a646f991fe28440a38b3e8ddb271c5e7835717951abe4bd88a502762552353c99b14ee057c5634501959e29fc0af89a2860f290c57e813b127506ae219874a80a31dfc01984a300a2003402f859504e63194318820b0af606ac2e68ad90986140432883070e021a8614287148ca31b9c37282850dd114062eb83170a4a0c1c0ee82790ca2195c36c86b70d961a9c28086fd0b1a177421986f88a03140438687590d33122434c45018bae121c2c685dd0a021a6421987428d3314e42d08c748a0310cc38343078a4a175c01680330e3a1bd4382871f090e16340ed81a10a72168425786a10d461b6436786990d961abc1838496862f1bb437386e50dd2122429c85a10342077c63543078bba14042128307062e0d3c38c4c75834212ba639c10d183d1cae18f872a8bef17dc3284ad9891a2b62316c6b70c59282e5608a0d027623ea47ccabf11f204ec5054ad989ae16946344a2195b2288409a8b1a98e3135c637c53d0ab519ce35b8672925300bc0168033146e2cdc0a0892898cb00bc0188c648c6316543184c6d8bb2077c142827898d712bc62e82788d87143c2af4631805e00c410786c283f314e42d081a10c6207e2634c53d0979319e2d383f50b951a9613685a90b99128e24584a28ce31a9436286708947164c27084a298cb09cc115469d8d6e1a72361c26d045517ee36185fb009d0dd61ba8c5798ae013a306c6c70c19318e1ff806e8d771b3c35d856c8d170ecc39b460b8d161b24305463b8c9218ea630c3ff18bf0e1403746418d8a190235ec6c50d7a15b262ecc490cad316e14287e298b3167c1db86890959180e36486028bfb0fc402785fd0d19315e2fd86c30ced315614b855a8c13182430dc6c30c351d7e3ae875f00dd314e05f806e98a304a40374c4f840e08140374c4d8376064a343c6c50d0d19d634b86749897032c037465b8cbe196a624c6b70d4d311e2ec820d050e09e2622c38d0d9519be36c866e896312242584c43817a0272620c5110afa108261fc2c9095930f609c814313f930ee04482b7064d30e617f806e986f17f402746498d861922366c68f0c9b1a4c32645f78bee189a358c6b10a0117be2f786cc983b019c03581828d2b025c4d245f38be61a52202c04f183a098a200c0db01fd0f7e200806b08090f661ef857907b130d60e581c5094930ce246849103591ab62fb86ad0a0130c628086cb0db21ab2617c48f0922008a616c6d30cd71adc33546378a360dac192c30901120c922fac5f50c6d18c625786310d8a1a920f9c1db03fe07ca258c2c909611a2635386b70d110a060ef820d050130ae08e80f698530e6420d4bad8a8e15045d64c2787320f82319c6b70c65309605d80bd053d308e02081aa984316a413685d0983f09840278c1d8c9617f635985fc98370a9416a4c198732107206bc0d901ae160a60bc20f04a530562bd858107ad304e1df83c70b051ae625c82f90d7130460c4819c8557010c15582d2968f2ce41728b42968b2d1417082df168d2d165a682e716891ae602086b896b70c3428a46b9835e008416b466980860be403746638a86151c5ad408d805a023231cc6390c331b2430c4653838a01040c481ae8c571b1c33146138ca61b3c30941758512025c0ba45f184ea09dc03744fb860601ba27cc4f90bba1b2c2fb86510d7209e427e856c89f313e427d856d04f21af4362865489ff10c415b85910112121c24d869b0be218ac33481e909fe0c9a607c063080530361cc842318170c4416a438d8db219421c3c38700ce0e32278c4f1084507a629381e89813122c2514c07861a1082602c1dd04f9300e367865283d302240f44c01841a09fa5ffc089029113c61cd839d004513be277806d09e1) (ReplayFast.packedGroup 6 0x2cec03f80bf133206940cc433782da2d020d2c2ed167601fc06288ff017e26640658b2100ca0ba459b82e316720a941788b4305ba21ec18a832b066e0b5425584b30972145458e81a50c06061c58b82bf89420b020d2c1e3162e12840c5819c80ff0f4c53a82e9166e0b8c59c82a500860bb459d82f11686065c16e887b1872072c0e881d703aa2c7458b8b2d1642061c1198cd9062a0ce4195833711fe078c0d2899905aa12cc03f8514834b012402681ed00e217fc0d1419985e22d0c1748b3705c62ce415282dd057e128458b849305da2cec02682d5033212ac25c80c501962c7447f8b21030e07b40d243d387a62cfc1748b3705ba0b8c59c82a505da12f659d833505790f4e1718b3905d22cdc16e83d31835112e16e8cd887a7109416e82e316720ba459b82a507a60f8c23f844a834b078c0d284bd0329180e024804d03da01c40d285ff8116180c311444b85c62ce416e82e9166e0a941e98b4108960b8c59c82f116860b741768b3b05d22cdc25c8b1d0086065c2ff80bf0196266459081ed0f6d17fe61c84db071d0f4e1e982d2834f01dc047419985aa134c1c5419783322cf41748b3705c62ce415282f11686013416e82bd0582124c25082d5162e12ac25c8b1d030e17fc5088117024229d45968233034e188c30c81968bff066459e82e9166e0bb459d8335167e0ce40a388fe80ff01fc04e44bd8bfe185a078c04b008e011430685eb01e2061c11681af16390f7e19a86f8833312f40948b2d023a29d416e8ce31676066459b82eb05be2d0c59c82d9097212d458e82570466183c0918a1100c60f7c1c78473167e0e943e843df86fa0f7a307c12900c618e41c54199897a338c59d806305ba321c5a3860f071614fc2ab8ccd1642066458b460f897a338c59d81230c1d338e16e82e105ce2ce46438b36897b018c16e83f7097a0e2459d82e105ce2ce459b8cd9854a0af2307c33506721be225ecce3166e0ebc08e8a75024628440688129165a012c02682dd097a2cec17082ef16722d0c1528c1b058212e424984a1163a2c5c119818701e2065c30f860e897b338c59b83f702520474031806905ba0cac1c78639168e0f2c1528c1b19b214f425e8ce7031a01a41078c2299cf06341298c2299cb05b44cc4ce387ee04a403182dd05d60b9c5a18b3b071e18e62ab829e83330b7416282bd0926006c0cc81e3011e23fa0ccc049009a066431c8202881311cc1c78063017e032c4cc8b41081233861e68cdf82da29d2204c40919bb172414f4cdb85ce2cec1748b3d08e60b7c59c82dd078a336c607838e99b70b7c59c82dd05ce2cec1748b3d078a0b6423982eb16860f7e26b83de99b30b7443d838f071214ac28a854b0a7a0b545a34cd785ba21ec17082ed05de2ce459e8b4318360a9416984b3078a2d041ac89990142020403f851519ab12741604cd380ea02e404e4cd18afe15dc12a4ccf8b52094261cc0331871333625082c499970e641ed4cc98152029c5914373816a02ac4ca436f86de01241b94cc78af616041ed4cc58512077c0ba861304f9330e093840300ce060a660c0c1012532fe08c80fc997b02ec04f4cbb82be2662655c58f19550ee61c983b89973163c5874cb38b5232ca65bc0db01f107de0ed81f6996716546594cb580c603aa659c2670b9d32c62d585828cf7164c33d4caf8b4a329a656c5a7194d32ae29185dc877303bc1f383b899530f9c1d34ca78b2a09cc2e743bd81de0b241de4ca5822e03da651c5e110c5328614387f6993f218c2f0884e8d8f14ec3634c4783ba311a0fbc0970a7607da64ec14b029e2a8a41dc5870b1e20ea1b0c0970a760d8213dc20d04f5326e08e80fc993307240d84c9780ca01a40c14c95825e09ea55bcab702a62772649c11901ed32061c98c80992314b41604c5787260e9a1b8cc5706e1323e03f80a0991301e40464c35824a01ba602c30d180919ee2d28c348cbf1a7424b43b7856e147c2c88393074e19fc33d869d0cbe125c1db84c3058e12ea61ac4d5097612fc2818c35191132362ee86810da9322e21985dc9913308c0c484a4990f0a941694c85825e30a2641c1cb184532061f383b6857714b415d8c0898ff0c142e74c7d95920ecc5664bfd80fa028236cc51f0db12f0e2dd85b717852efe5fe8bbe98f7163c2ee4b0f8a4a1772575caeb0b722c3a630c07d1885316603e809c989b0f8c2e94bff82fa2ffa61fc497074e1a0434f4c2983be1774622827c981b02fc04f4bfd8b722ff2602c437083530060df8c1e8e1b075427946e181b603da31fc04f0c7e080a36fc44518511b6615b84968d9f14742ee46c9817a027a363c1db0d6119460888c1e862f194418b437580760dd227cc5d709f1026e01e809a8d8b122462c46c1870631820fcc48903f11afe2cf8c3e8d6f010c60644ff8a4e13fa35ac1430e191ace2ec8c048a6b00a462641f38a6a07ca140c28505011a5e03b813284fb176413e4497890e125a256c489095906560148194832f00a40cb41938052064a15cc02b0571022e012808a81e300dc07840e7804e039a04cc0350131069601c81a4834f00e40d341a38072068a0ccc02903311a0e2ec8c00859b00ec16642cb80760b2a257c489095d18a636786288cbf1b6434146258d66189230ec6b30c3918f6359863c8c87197c32146818d2e1a02336c6970cd9)) (q (ReplayFast.packedGroup 6 0x2a0219cc11b01f90cde1cc83d68667111460c432b888a301216cc4d30a7a156215ac5b7074d0ace17f82c4844714a427084a50446174a158c20f0b050aae22283d68543132c24b42598b52099c60b423b8d32068435486430475095e127811d01f230ac1e18245048d0146276805100dd093e06e80df048f170c2df8582834b035c0ca40e781be03742c140d181a2039a0ccc3510a0e0d220cbc345066614520cac11f01d503c62a8854b0a29033e29484f48133165c254408b867a0e4203fc0c5071d01ce17c82d880e3140c286834c808b01b4032838e801f083c6674007865e0cfc28a400584ae15ec127400185ba0004590800501962cec17082e716722cdc15282bd00022c8400280cb167602f44cc82e1167201fc59e800f008a119c003404585ba01fc59e8001164200140658b3b05ce2cdc1778b4305c22ce4152800f19aa030c1a682ab078a1202007c001164200140658b3b05c22ce403f8b3d032e0b7400783c50805003e0008b21000a032c59d80bd13320b8459c807f167a001e5a08ce119c500160008b2105ba001c59b82eb05ce2d0c59d8557071e00140cb8007166e0b7c59c82eb1686000459081d50cd2003c1738b3b00fe2cf416e846d05a60f046024005832e001c59b82df16720bac5a1800116420754334802f142200b447f82e71676155c03f8b3d05ba0e4423980050e562cfa003c0011642065c019800716760b841778b3916860754334400780660004590819705ba001c02281d500de010458e82dd00fe2cf401f8a75167e065c03884030816169c2e48257165a08cc3848041007e096411982570e16109c3884071807a266401f819914e90116003807f167a0b745a382a508960cac16983c50782106a003c07f167a0b7423983350711000616e800111fe001c0228b3905be2cdc1708b3b067203140fe8197057a00541508c38808b000447f807f167a01cc1e283cd168229d4038800111fe001c0cb802d008901ce00088ff000e07f403f8b3d032e0b7466e840680e302e467240458cd2075c0fe829e800f0b745a18b4705de0bac59d8b3706723362000c2dd010e001c0008b43168e0bbc1758b3b166e0a941ef82bc8003001c0008b17010e0b740228b37199a0afc1528b3905c20f7c59d404580022c5c0e8803103fa01fc59e819705be0b9c59c8b3b0cd202fc4cc8cdd05be2ce403f8b3d032e0b740228406809303842c14047817e0272022c07f167a0f141e68cdf1681001e0008003844e2c5a000c19700e228440d281e3009a000c0008071142202640e58b1d030e064c30f819501e22cdc1738b3b0092011c022807301160ac415a8007019e0f4a0d2c0eb01aa2b120cac00303c600040388a110132072c58e81870c0a186c29a40f18006078c0008071142202640e58b1d030e065c024804d05ba03ac00f80d5057a2b140c9831500e6186c0d24099805e065c16e806f002603aa038c0030002078c043819705ba039437c8195163a061c1238b37125203c44cc807103da0264334806f1672005417084bc813301fc59e81970092013416e82b31676335c0c98609013103c603f8b3d032e0b7401e8c3905662cec1708b39054a0b0427480f0856711cc19a840b09da0e42123c08701ca1be4001800103fa01fc59e819705ba0b7c1738cdb16722cec2398409048e19a4150c1d7053d091e00782d509ae102a0d2c605011506560cb82dd0082072c037800f12520b7c59c818589720b52002c07f167a0b9c1d28b3b08e62cfa001cb4716860bac59b82a505de2cec0c7807f167a065c16e82c1057a14b42528593080e0f341e28a75168205b460689988003063c03f8b3d032e0b740008b43168e0bbc1758b3b166e0a9416082bd0a5a0dfc2528593081500060008b3705ce2cec05f899900e201940f18049000a0ad404586050c02186c0c280030a6900160008b3705ce2cec05f899900e2078c0248047008a01340028195034a185c30d80cf0bd61814158808a800b000459b82df1672019400241a585ce0f4c59d418585be2ce40238045056617ac002c185030e2c7425c81ac8003078c0cb804d05ba0014000807100e6266456280bf16760b8459c82a50582124c0ca86190c8e0694121c0d501d5069603f8b3d010e012c02686f9054203c616e82a5057a01fc59e8197086e102a04ac243047e160a002c00503c601fc59e81970096012402682dd05820b1415283151672022c1708605167619241bf8336800b01940f18049009a124c24f8095062a022c30286070c3619e40ca8185000600140c38b1d01e211241bf8b3b19ae151c1b740f180fe2cf40cb82dd10f603c42018a75078617fa04ac2dd057a0a9459c809505c2266405f8b3a812b0b7424982bd0552008400f849f00ca021c0fe807f167a065c43d8095019a069453a83d3030e2c742ff8603080e0f3c2c182471845180e1fa85bf01f6091c2c145ff8806102c1e784d50b06091c0d743d383c6021c03f8b3d032e012c02682dd032a186432380eb0df211cc19bc40b054316cc2e482631659069624981e3009a06940ca8617032e011c02282dd057a007c15080eb0bd6034450841a583fa021c04a80cd00ca01fc59e8185000600140c38b1d01e20666236833681e301fc59e81970096013416e840308160ebc2d985c909aa03c459681af0c8a08b4130407f85da) (q (ReplayFast.packedGroup 6 0x134c2ad46ad8a760c243564d858fe2162c219812f0f6e0a2461485250f35360e2528cb898bf315c62f841a9863071c1044685861214ec61844fd812234ec03d8420894b311435943b9841a0ee41c984fd0d09066e252819a843308642c14c0380ce0af227ec5d9180613f26c0c5ad18d135fe0e281ac9afb0bf420546bb825e331227ec4fd0d7535ee4e28aa502a62cfa6bcc2fb0589129601980310951066e0cd84a49aef0df429584371aeb0c341a64d73968e024227cc20d0b1e13e235ec2f10d1915ae2c785d707261af227ec4fd0ad609e227cc39309f1332e1fa85a7199535c609d89089adf0adc1904d6d8b4a12ea6b5c15f13bd13e62d184f88d7b122435e464580c61912340cc4906dd15b61d18b5c874f0e9c340856c8d63122429b86b09ad30e642c14d67888a0cda654c39319510a8615b82a09acb005c07546bd8b3e1af26b1c2fd057935765b389a702da2a0a252c0991aba12926b0cc0304f9357e00d801f0265357617f82bc96b714ac5ad4d5b964e26cc0a98a8e83cf022429381e69ab3289456f813b1231355e1f3884a9aab2ca4560816314e1354e53e816d13412a6e4d18a7f02da2d8a4ddc9bb166a29cc0b68996937726ec54d815b12d135464f28a1d02da25526a7c90b114a05b44684d4d82b6259a1a1c3a514790cc619883430a29352e5768b33026e24926a4cb47011d351e1b5882c9a8b030c0494d438a0614341a342a7854e0b0a3accd431a8a050c3ac419b8336008a3accd45027a2b0237cc7590df2050c0a288be9a8b27e409c8a0c9a872c9c514813515c5350602182d1004534fe0628c749a7b047407c44c989922152604c2a518120be42b04c15982a30ac1f045618ac213dc604451b8a36079a69dc077012134e614387d09a6f07f41e94d358a3a163424c4c5f8626008a62bc39b0622106a195c39906552ffe1c18c5e8ccb0454332405189d601425e1c42b17fd16862c78c5684471654111423b8b4208ea1dcc5a307712efe5e18bbe99e30c44678436188820d82651c5e31945061617c81849a170be46854241822e0902366c46d0d99336e0e58cda8543145c150400f84ce003a1b7c53706dd0b6629482d89a6710cc65c4d31839a0672664c0ab19910dce05b83728503176414045ff823e090a179c2f30bfd34be17e861e990f0bcc6434c79831231e260dc2f3183530460188c109377054c0ab89ba9a13084c68442bb89c60aea696c189035934ae27085930d4934a619e855e898316b42604d27860a102a692c579084131460e98c50844b04841124d23818a024a112c22501ad12fe2d584be9a43164c2524d1f817e3162666c2ff199934760618c749a3703240c14d19818a0cf40d34d17824e060a68ac0150581002e091800b01d5344e0ce8021057d344615382bc9a1f169c1f044fb83aa13ea042c08501061452686c0cb03aa155c1044d0b89660b52684c2110045341e05f83889a0b02f404d4c57885e315a190c3090641340e2b985790b9d33fe17a82d499ef33dc67f88349a0327741d989d099ff33dc219885299fb135c2e94cf9823233e407c839d083533ee648834c99ef10a467b4cf9823221c465b842099ef10b44204cf584ca305a679c11f01d6090c06c842099e3006c00f839b02661082677c0c118e9200621a843310012fae4ee8bf106ae2faa676c08d033133ae29e84ba99d30b2426386c48d1b30dc34683ee99cf14a4252404981c60122672c02b05ce30da005c0130016048c180806e99c70bdc0374ce1802e027266fc475024e102a66ec1270595336e25c81ae99b30bd41694cd785fe0b02094c1290b920c142034cd58182023a667c0c101190a9615282f30579320e17e8402987f039c07c4c39848a09342c14c2f85ee0b4a03ac0750172023a120c0d301f108f6120823d0b051cae06a872a80130024008806e9817302c07540d781ae03aa607c06300ce102a605c59501ad2d1e03c807b0a292c861e486208d9b0c0408e83c9080519961f886cd04c50afe17f82be8c43047465b42cb805a030403742b985be0a8c16582b90c421992197c0c5065e01ec0474b1780c601ac1c7852b071124a617c84b91815224e08e83c901f1222601c8873809e193412d487187a2037c07c486b81b630aa395c12301d51c460338c0e89f7032c27d470b807e010466846698cd2225417388968b7b30dc2de864b04c51afe091840a8d270bf41604679822e034c075466985de0bac449464983da21c2323c6110cb10dc61aa83708c8b005c04746438c8616dc2dc88888c87222c2dd88988c47147c15b8c3e8c3f122c24782c08c371a4c0274607913604e4303408b818a022a30cc8970a8e221230bc0c50711183e27585588c1b071c0d6460986ae0dd2303c8791136050c0a2887310d6035403b8c2e8c0b122c246806b00d213ca301c0cb071d180617b84068bff0a9416041c9839206ba2b1c4c1190612ea2b0c4a903a23022150c589054114d605d8c58897b15542a78514893f0c3421b841e89270f4c14e85d2881317c403784ed0ba50f5e1fa85a708120e141c185f10b9e174c2b984d718160f5a204c50d0a0e120c2af855902fe1022225c5a904a510262758c4e87830f042e983fd07fe0f7e62783d38ac6140c2b043c1870a11b41c185f10ba50e46295837d0ab10dbe24486be86a3046407c434981de) (ReplayFast.packedGroup 6 0xb3a15ac5f70c8e131c0ec80cb056a0b3e2f0884c856b17dc32384cb098e076442e852b10720c340658573180a0cac21b8d91108a20941f38433059e07d604b87ba83b3191c06585f70996130c2b9856f03b212ec29e88270f7a20f415a81f51b1e3014195843717fa211c04b83e708660b3e4d1846f13b50ad62b784c303b212ec29e8573059e196415a430b8fba06443fb42cf8bee15bc26181d9097614f40658d8f0bee191c265856f0986076425d853d0ee21db441e87bd104e140c18683150196133c2668573180a0cac21b8d91108e025c1f382c7889210cc0bc817b13b617ec236867706ee27520fac6591b1d07662fb86470996076441e80cb0ae60b1c219851d0b0a07d42ee42b58bee363c06541f58da21a1c6c78c05065610ec423859b190107662cb82f3061a130c29581d90aba0d2a0ecc37d031b032c2fb86dd0bc220d2065c5f710820ad46c28429019504c63fd81310fc5032e41685f710820ad41f58d850b2e15bc323830b05e60b1c26588650986131c4308c690a7a1dfc3c18595031a0b3c065855907a614ac40d82b706d22f742dc8c0f18a22eda065c5f710820fac6c286470b2e16542b881d90882032a0ecc8410ab614ac58b87a31822206c30b840b056e24e45d081e316dd032e1b3819f03fa032c1c48b5b03b21f0429d809706c618d40fa418d8ade31a429e88410bee191c2b8884b087a0c9c6d9852b16b615640c6837b05a6006c0f0432787ce166c1db42b58bee191c26588650986131c4308841064e0f4c0fe853d0f460e443e085eb0996219426388610a7a130c1c8881b0a3e0ad434f866d06be30ea15ac1db0996219426388610a7a130c1c8881b056a19fc31681e686bf0c2441642b5856a20b40ed851f090e0c24356866718750ad62b482b4864f17dc32384cb10ca0df440d882d1082147c1b38327086235ba193c7c10a760c242b785f70c8e0c2c16386670cde025c1af430b898e132c43288610a7a0c2a162c6470bee131c261842506120adc28f83150b0a177436986d10cd619f419382c50b420aaa1cac6470a3e0e5434f866d061230ec2c286470a3e1e043d142c5885e191c28e85850c36191c15b85f70b0a0e542dc85b7075a0b141108bb8858b191c15b82c508ea050459742c58c8e0adc161c22117750aae2cb857305e60a9c16182c50e8615bc155884719d621126d9c8050fca191c40d8db18a3a1614674c7970f592cbe1108b2e87d70fac6c24ccb87ce0e4c67442ab8ae615bc15546db9a3a1b6a341c1dd0d0517de2ca87f90b2a1efc41f86470bee332a6d0c42308d6108266bcc7500ce018c0c084070909200e21984351005332e2ca886698db04bc13e461d8c3a192a2fbc2890a3a16142fb488981960e2a3cbc2890bed1e06217861b07291296699812f0949191e3238597106d1bf618684228db3154c28a46478b2e1fcc36c86470b2e161414485f70a4a1e7236ec5e11b091b6e66b83d28db3165c3dc4659886e301a323c59710b5180e18086028c6f32cc146461b8d221b442ee44d18c3613422fcc07d0265176600b80f886cb19cc1b2459d81fa03dc2d380e689ff171c1e1858289f323f40a38a0e877314ac27c4397888a332a1cac5910db10ca601488888617130c26384bb10c108e6295855a83d3131c42b4191826210cc2c5861502620ee4219858b0bf104c61dc81311b0a206c32387a282630ee42ce820d08921e043be881b086218dc29f85e70db61b7431e8287025e19d432b86590c5a18443d181dd011204c40f481e70292216c0dd81fd02f6134c100823910c104c60ee84310b16176418584ff06520e5c1ca81910cae04c231bc3b91036219421886750cae19ac3d1863710591b1637e8b63143a051c48542398b3a31b411c86570b72368211cc20d047231b230ac5230bba0a0614086ca8bf3311c3c743a788861b12185c58b090e0e9c15b851f0bf10a061c6867480e30df41a6819900e20c2c66b839082eb05f409784410502184c0ba43b9877236142f0812f02fa1f0414086590c2a20b4220817489f30df42af43b98772162c19584330f2e0a1c27c4797988e1e5a1dcc32b10960ee464ac44310590ee6143858b0b3a0ee2623c525188d201e2198431100d17ae2198431103501ae0358c94826309fc09885ea8abb123429e855d1b5f2d1c63b4dad8a4630a25e1c09708822692323c12f0cea191c5e14c9580c60e2a33ac20d050e325231ac6750c6936ae59e8153138536a607380f698db08346364da783be09e232fc2af093517e62fc85b70cbd367e21b8d9e9b4b141c286855a9b470df41e94da198921a626cfc37d09010e9e24382b7074d07de0ff81f6990b16ac1ed45f7886632120cdc5970335146e0ef808903fe09e42fb851a9963076c0ff81e48c83123432042b58b160ad2622cc4504f1311e6238c45988a1772269c53d09a519560318208824b04940c14641873232c211cc1a10caa190411c4d9d83c2366e00e81329b330a143db4d9781ce03fa6cac3990846365460c4c5d8502317434c4d95861a10e26c9c43309f136466698d1f0699134e29484d29b1f16cc2ef8c9e9b1b047c0c14d7f831235fa290c07719a90ca604482b70a421a74335862d0db20ca40f384c31a6f0d9c69b4d8b810a04ca15ac2b7056a1b626c4cc110009361e107826504a136166c2885289a7)))) (q (q (ReplayFast.packedGroup 6 0x9b416dc4870a16141414b855e852b0fc4128c70b01ea15dc2bf82db04a20a4c24b42518aee15fc25d829504a1125e12982510232142c2458505091a157c2ad83030192072c02884f485b7125c07a857f0ae208ac2628291095e19e416d44bb891a124425d44c5891a03d42bb857f09221312264c1cb03591316128829f097708140d644978916124469884bb01ea142c28284af03a2125a25dc48b092215c415386a4895f142c282855a87e303d412ec50b0a0a31520e3c839098e20fa07ac57101ea071c26183f0838f071c13282db0afe122c2488571054e12ba0e3c25d01ea1e8c25d82650aee15fc2b88291038e12bc12944bb910a07fc3e043f18d4a092212ec26507e20b6c12e8577091612342b885cf060a13cc0e885710afe12be33c822a87e309742b886a484bb0994385825d01ea08b4288857d0916123427782490772222c44c85df07e221f423a846f08350fc63bc87750eee122c12484910222181c69784730cd2225c30c80b5183e34c40de887e84bb099412e83e30afe122c248857119660fc433c861f045601b40ce43f1891a122c27784af01ea1244668860d0c861efc44281ff0f41097607a85df097609941f184af045a15c42628c21112a222c1dc82e9022a0974224864f0cba0fc421982b7113610dc40c44c587c6122c2468cb309dd12ee1f180f50916177c659885885b70b6c66844af81ea15c42618c210491123e2ef883e85b7072c6194249891a092426584c510bd0926245848d099221620e3c48b092234c20cfc5cf060a1c3207ac48d10ba15dc2bf848b0ae2067c277860504da1ef426685cf04aa0c142798065013e071c07a884705b6209a0e3c0f911260fd44278827012e1104437419f84ca067c2bb85710ba2190c431419f833e30cc2458857091a21742bb857f0ae2094414887bd0fee173443184c7110a12ec0978bfd10f1067e247848b10ae123442e85770afe15c403281c705221ef43fb85cd0a72077c4318599098e21f4442819f04aa12ec62c809d10f2005c0a888931139067e141819f049212bc43b86a3029635820e3c48f0aee15fc12881c7053d123e2458857091a21742bb857f0ae205dc247829304a213342e68863098e2244267c7bd05121fda266c577091612342b884ef039631fc279448f8916215c246885d04da13bc43184c7053221f216dc48d091e025c16482db10d912ee32488828963303c24cc301071d0ede1db8850892f157c243c303058910f621e846308c22fba21ecb5d08be2d5a1dcc43d0772214221ec3b71b1e179443243b99946219a1dbcd8510690e561808c52872318a4317437f89d613b4037437b97ea277c1ab8bec86ef0d5c4ba436989ae35b21b1c8470886209a1afc57b18290cfe2d782150b05034e0698ca4864f010c67141738c2605ca179c11b196d0b3e0a689c683cf167c0f3418d87360e74283818c858b123424584f4854f07440ce42a18cc2013a110c923026e2cb20f3c5370961066e1f5885107ca2122017c0cb006200bc115418d86260c340cd4149885a3112065c0cb108217dc2ef883d029220142f088350b2e15cc21b82a68293032c3f580cb1082191c28e8585086a177436a8611031a05dc097814901121e520c6c0cb0f2a032c42086470a3a161421a85dd0d960e34369862d03ba079c0fe8221053e0a0c63640cb8b0a191c065818d0c8e14742c282a1058a33a43f242c58bee06342f08d85058a165c2b982a78a5601c41be8cf10cb21b6c15342a18bee06342ef86470a3a161415042c5858a063416787e51b62191a167c5850c8e032e065818d058f14743c042c58bee06342f084371b090aae29e856285431fdc3cb87bc831b20b43e085f7031a3614220817d0d761fea03cc30d0a56157c1a5807918ed06360c688650bee191c2cb8573054214ac21b832b180a1964038843b0f8214ec155853d1a3a0ee2150c0cb103610c41ca418d8ff61f040c6865704fb04bc114c28903be09f20c6c6470a2e032c2c2869d092e0abc2fb82a11036126434d85e51b0a14fc299832b031a0f9c3d185730cb2301419584370c8e145c065859505860b141b3846d08e20cfc2a4822903c6231c4a38143120d0b1666b8198858710dc18681f5069e0dfc63a42b583160782155c82d10c2332c42542a78a560df40fac30d086e0d1a0ecc50f0a5601e463b8d28831b212c2ef8846819706342fb86470996161406581d9102a20f421782b70a3a16dc0fa82a7108d07d60c685f70c8e132c26184c7107a032c3de8595193e076440a842f056e0ebc1558827056a025c1998bfd1395063632380cb0bee131c0c682cf0c8e17dc263818d104a032c32385f7098e07640c68813107210bc15b87690eca147426185970b0a16e42db82b503ea1b7c42282a7991a16820fac5070a1a0a9c2ac855b17760e0c1388c4e831b06340fa80cb03b236cc2178647056e165c2b7853d098612ec17985f70b720b1415a82c2858b032c323851d0b0a1f9c3cb87ae856b17dc2db80cb0c8e132c16241f5903e07646d983090c8e032c28e85d7090e16143ca84350bba1b4c36387b283b3032c2fb8647099e131c26584cd0ae60c340ec885d107214ac15a8327180a0cac32c84371b22211441283e70ec61d9c18a81f5058d0c9e32385f7098e076416780ca856b191c2fb84c703b2032c2b982b50cb2) (q (ReplayFast.packedGroup 6 0x1bcc39e86ff0e5e14940ed83090d5a189c33381e51a6e0c8a15dc59309c2368c15d857f07fe172a2e8c3f50b4e359a24dc77d0e9214742c6849b0d221b4464545cb84ee174a24dc0290056163424d45a1804a00a4658459b80420b521cacbe9063624fa006c00d07290dfe006837e864f003419343df801a0f7a2ccc00d18bd165e0068d408b2300345ff458b801a342227dc00d09f51026006840887af00341eb43c1801a0f022c4c00d0e3d161600686c08aff003462744f1801a13c2011c00d004501be006806e8a3f15fc28f8ba506362e8a28fc31f0a3d15fe48f891d0632246a2bec57b0b9d15de2c686ce8ae306c464c81cb0ba515b62be85790ae6365a2b4c00d0602312a03cc50f00f113fe2d384fe81eb06dc07a435f8b020d7a248c58f0f2d0cfe248833e8acb162c65441218242048c2e9432983760ca2038c52b00e1158e0a689748abb178c3c1453382b205ac53d452986362d2a285c043007e0e642d383dc895b010c01f842f8732343a1f7caaf06ae2aca1d6c15902aa25da1d4c043007a0d765ac89a506ae2d4a122c2450b050c5e09186bf062e169c20143178246302c35f422b819608aa08dc3c91935025608d8871012a03dc07e83d501cd0b6e26d8c6e856f00342f8404f804a02c402741ab804a02942f6409980ce019427b4061895a19c41ae405f801a15e42e58d0303ae30d202ec123056d016e0f781ed171500ce4d989ad03d62712018c3ad0aca0ea2017cbcd12620c6c5e3402d89b21562006c2db085e1c94318877f001a163428e8c65041614cc38086a103563112006c0cb00b600b400680310066017c01786f50e3a0b6c04c850b094e14a461187050e321ba4104872103fe017439184d50fea02240d0891280bb00bc019871d0062026429487210bbe1dfa017c05d00b600c4019805f00c200bc04c875e805f1dfc01786eb0a521bbc18b85df0de10c5e16d86e7041a00c401980cb094e130c3bf85d709aa0c5a017c02f0efe1d741f78776805f1c04065863104e600bc3ae86a10a1614a4398851b0edd156e4678153114515264dc81ed16fd14ee0a0813511c914ce0ef81dd0dc9147e18e8b9e86d314f41b44517819609cc2e6450b806200cc29684a88a0714a425444f59432241c09d8acc89db059c0af8a80899b26940b1896289972b1465d8a74869310fc1a444c7943635c456744c5969615b450d44bb8baa2d921f7c52907dd122e0888a2e805f082c017442f8e2a1d2c3bb81910e490fc62c8862287df177c3b743eb8b5e032c1078d68870310bc6c142db841e099401740bd817a30c2161c0bf07150ade06580d684f31bf421c426188be214212ec119196d09460648d16849300fc02183dc839303040c141c79aca023207ac107046603d413086250c9506ce19e8d22834702ec0c1419f87da0fac1f7419384be18740c940f5836e08cc0d1405180a203d4143828b0f5103d607a87c501ea014414487a6829310cc3e840518292067c0e381c90aee15c42e785cd01ea12343ed87150e2e122c3ec850b0a0a1f8c28e858d0492157c27686c10fae06cc3e580510d4617bc3e884270bb906ce07a85770ae207242e6848b0fb21f8c2c6851d098606ca028c4c30e2e0e043e7805106de0fec3ea424981ea122c0a487d90b1a14740e385770ae207242e685cf098612343ed87dd0bc61f5c1fa87d10faa10cc2ee86d30d021f3a0f4c5e30fad071e07a814903d2071c3f141e981ea122c0a487d90fc2162424687db098e067c28585050abe1f8c28e85e10fae0df43e581b38f021f420cfc149039203d4148819f03661f820cfc14905360a4443d80f50e2a1c5c0e485770ae217342e7819f0aae0754103888d0e3e118c3eb41c781ea1f842ef87dc8367221c2dc8250833f15dc245848d0ae2067c2e6414983661f0424587b90a3a16343c281490f6e10b43d4820d03ba31120a4c14903661e143e0848b0f7214742c681c901ea14442bf857104561ea410681dd188a109436f828d01a61ed40778874829306cc3c287c109161ee428e858d0a0a063c3d4820d03ba311413c8149084a10d432b87b70f5a1a74620865f058506ce0e3848d092203d40d98249110203d414641c7838e0834246849101ea06cc12e8da70cae312434c886103d212342458855039215dc2b885cf03be083407a85110afa163428e8c45084a106c6208b21051a21d4119888684a3221c44885bb04a20c14447425d891a03d412e84bb03220fc212ec48d092203d40d981e9851a22020e3c48d092203d40d981c90aee142c2828571098617340f4855b038e0a4444041c78aee15c40e484c30b9a03d424684bb0322071a124c7f503421ea2098c1311081072616d825d039209cc0f441c9849234bc07a81c9051e0a6414b82db04ba15f42458883110a21f4448889503d61e9c3de87b90f6608dc30c82b710ee1eb4366889d08ae30143db44bb90be1f840d087be891f2104247883c84930b6c2b885770b9609240f480f50392220c14b828f110a22440f584af8f4e0a1c3d4424985b609720f4c2490916123443181e910b9072624684910391125e1d9868c838f122c24681c7106d121e38b876903421c0a163c591058d0fc641c81a10fa10b6e139848d091613bc0eb82da858b1f2c402881903221f9214ac009011909460ea82c481eb094414a81d701ea) (ReplayFast.packedGroup 6 0x50c09c8a008a031d9c31485630a011afe30986630d7e04d42a18a4a89bf05844e0405b89be01ba019c05b00661e245cc46bf95c2289c09a8b228cc7198c35f47bb9622052c55c47b994fe05ac4d147b5967629ec0b08aca8f5f24b40a08a3a8edb007436046778cee1db44bc47638332006c1878cfa8e5f2e44545823316f11c8e3978a550282253a282c7230a0a05140a188ba8ebb1d743d78a088a771d8c29d813711751ebe0a088f68f2f04d40a088ee8e4b1c944ae4505923e0504514434f8a0a14441a7478983e22dea3c0c13d15951dfe5418b6702c62b4a38ac2e10e2a33940a989c88d0300dc340477d85fa34423b6c15713c101b6036876c8eef08441154775807600dc53c476f80ce018c203476d80d2101a3b3c62914d11bfe37f815702962b923b2c6b5140a04dc46447638a7627e23afc8e7028227ea3aec135026e23323adc8dd028227c23a9ca7f167e0584567405b80b600ca3a5c8c5028a291a3a4c141028624fa391cb270e4628323a1cba7136205b4546440582221012374cced011d1b1e36386e88e7b287c486813b15a51cc609d89048e5f050c0a288cc8e4b05040a188ae801303340044723828e23ea390c147121915262a48b908e3f2d644cf835b16991c7601d8039006a26aa389c0270056009446046a18d421c4a38cc15502a62702340c03b0d011c5617082e715511ba637489e5020e283a350c0b30d411c4e35080b7015e2412014c0270052009445b470d8e1a052c0a88abc8e1b29b40ab8b148e1708dc5d78aa104662e1a11bc237152e08bc5434237846208dc5c0449595562aec24a8a848ca708c411b8b1a8997194c26546db8db6267a37ac0370de91c164c2815314c119260ad89608a6725c42998aa086e702cc1b944cb899619244bd816b14ad1c061178a6e815302a41b946ff94b6054454846fd829605540ab8afa8d8f042c36340a9816e02a237ac039006a2592377c0370ddd1bce4dc815512d11bc65918ae102962a32373c6e715be05ac52d46e782ca057c545446388ae118a34fc6e70d3d1bbe01a89628b7b070c2de448b8c86122a375ca6702aa2bda374c10d0216040c53945258a4a23ea373c6e7029a052c4a846e793ca057c4aa46538c92194c0ac815512c11b962a08a928dc726c42a089b68dbb24842a0891c8d431a8405680b512391a8647d80b1164502ae3508995014a23ea053c0a701561b72367c6cf133d02ae05880ab11491b7648280a5133d029e05680b5014e22b22d0c5a90b411b6e53d816d16b11b3e2998b3a8d9b054c0ab89b48d8f044408289e68d83067411540b9807a02e4037437399920dcc4d846bf9646150459546ad9456150451346a3932a29c40b68b288d4302b405388a88b2f1e0c2ef877a855b0844109858b0b2e0ab2087c10b021d1a7e4a989f502a6278a054c0a9133d1a6e4c4869182a62992340c03512dd19fe05480af114919de0ad8153157919c60ad815313e519be0a988de821f043c0818a7c8cdb041408989ee8b7b0bc42de466983d607bc4ab46678a8e2512330c53f0771197e2a38a4a8377197c5c981bb16d5197e0de81bf16d106e632f81b9038206d45c141b98cbe2ddc0dc8b948cbf06dc0e181bf16f919760de826287bb16ac1ee46598a8629b232ac5431321194e52f8ac502a6260a324c64902ca053c0b089628c93132c0a6814b12d509161e1824489db1334276814b02a225da266c64909da1332324c97b14ae05b4568439586ce19241ca8bda8c930c7418c89368c8f22b44ad813b1311175627782f9183615822c2c5d507060e142c282b7040a0a7a246c0cb091a16b4158421981960862006c03d0019190e0878113022a283a31cc0e706a113b60a684ec8c6b01a432a43f187260fc2318c97f1582054c52d45a393da285c0a9895a87e310c41f843bd8726168c1de462f93fa2b140a088e88c5b2cfc51f813515f1124e249878c8c5303b4280814b02a62632313c139026a294a312c13b026e2842311c1611501187e30f88c5016a22d230fc0b1015a285a30ec61d129a232c09e88f48c3b18745888147140d187609d813f14a5186e09784411989072e02081cb00dd1866220817d0d75118e231846117e1184e30985470a862c22309cae10a822b9a308c543174d18360158029004a243a303c7f11b321f5a302c28b05121f122fdc43f01de05ca2fbc441087e20822f8cb3d08be2cea2f7cb8908c22c722f6c141124d17ae5358153131d17965a08aa702962bea249c789050a1e121ebc399088a0f5c211400f8cf2003c6088530881306040bf840906fe0ff423c83de881306040bf840906fe0e0c24945d5870a0e0c15b86390ba5172e050809f0032019461145a18196099c2e64531841e099c115452591aa054c45441d783a2075c11542a985fe0aa4160419f82120b8c1d9819e8937048c64144898b4a13542c985cc85eb0bd468343a7822a21ca0d4c1a909b636021c8c57f0abd0c8e25b865283f302440498017196907ce035847c83cb1df43ba849b03ca1d8c0fc875b0a32164c35287130dfe0a2c0d086f30b420e440f941f983ca1d6c26187630a62164c39e874903f209b42d485cf07c60fd43a982c907260e9a0fcc7130e7a130c3b186ff012e0a2c0fc81ff0de50aee164844313a107963b184890bae0094014802b0eb61b8c3b684e10576))) (q (ReplayFast.packedGroup 6 0x1902004c0090cc100364b181ed14dd0026004843900fd002605f85c30b920fec2d3830500fe14fc05c800906760114279800d0822223404284b301ed003603f83f9017e0c141fd8009017214fc02284f30956003403f85a710ea0cd404585c9075e1a9c31883bf078a1a7c36384b10d5e31ac0af8ac911c22b0c16f82a3037e06ac31582cc808b002429f804481ef03dc21744cd8952267453c815f159112a6254898702a6298a254c14d029625ba1dfc4ed099a17ac0ab8648801302fc2e183fb0b4e0c141df800909510efe2d380bf10ea07441df84a90a6221aa254c3bf07920f0c13c807e877f02fc2d385c3077e223c669869a877f02fc03f85a70b8621d41df8411111a01f435185470b450efe2d388750e6102e605f85c30b920fec2d380b901ef03dc14f40b98a5a02fc2e185a700fe02e4208888d003602146858c26817302fc03f80b90a5a170c19a84a90b4e0efc6ca44b1826a1b32004c88d00ee002205cc0bf09d2170c1fd85a7060a21d425880b9111e1a6a258c0090e610efe1df821887f30f241e182788013223403e8008817f0fe429f80bf09610fe61fc824f017e303c63a866c87f30fe405f8679181e345c412451f8276184a1fcc3f900fe02fc6078d17082219b21fcc0bf098e0d3c6078d1702ae198a05fc3fb017e346c05f81a307f20f24263851f0dc60a4c0b88b9d0a822e5a28fc5430a8e21140b8829317a10fe61a7807f017e068c11f83f90dc610440af861287f301fc05f81a3047e150c2a3841110d908fe1a784c7047e1d0c2a0886e847f151c3bf41a387f6068a05fc0bf0b4e08fc06585cc817f01fc29f83f90a3e02fc331451f87f201fc29f851f017f104405f86768a3f0fe403f834f02ae104426343f98a7e0fe433186550a86147a32ac0bf0ec90fe629f866d0a3e0fe40a58153017e19521fcc53f0a3e19640a6854307f1147e05f863087f302fc4bc434f8dca1e0219fc1ff0f1901fe028807f0cc1093e0608d16848b0e64603407f80fe0f241e1803f0f5e170c1fd824f0b3a0cfc2cc407f848a1ebc2e4829f0b8601fc1fd85a707f233dc0c180c101760d3c445851f101a178c40d451f805e147c558816b13a91ebe03f8cf70e0919b633186130de205441e484c6848b0a4c03f85a700ba09142e18629111e122e3d7874a848b0a4c03f887081ef039c12280f68217042c24544ed825a13b232ec10d0cb906ae01a81aa81a3040c068453781c21a5a0e4c11f03910e6e085866c870f15e402e40618a6e01820c9c1bd03250d3e1cd8763111901fe1fc853f11020e1c03f834e912b26bc4b3816112fd22466698372910314fc44082730b8f0a7c27fc3eb051907a60f487e2847f171c1fd84ff047e1672447c0490d2d22360248132911733c46b1488780de162c0eb4885968e0232441c4990f6d0d3e697834e91030c04064838e8933178c3e040bf817e126243fc8d1028e279243ec8a5028e255243dc1ed12290b964e682e513911d5e56c841e8e930c142df84068c2300140e586a48abb15743ab44c7975a18445fc431986322fd44a6831b17cd0c7e3df87f9050a1f8218ec749098d0c6618e893d0632250a18ec31d063e2f8242bc85710f604e40a288f490f72b4409f890a8c4f21ec3138ad1027a2872313c6270286281a43dcb1114a604d45b14857929a2c4409b8b628a5314a448444c7918605145224373898e0dcc42b88e1028e27d242bc13f027a22d23a5c8570e9605040a1894090f3009c639487792ba22bc09d898c8f7721dc3dd815102ae29a243bcacf14fe058c5b1455b828a156a2b0c56109dd0b0e18082c28f2f1e5c5f448758246302a438c6630cbe050c382486f8a8e2eb4371816d15251dfe0b688448e47006c16047218e462d943908a1e8cef1a8c2a186771ab91c36386877e8cb3196452d486d93b22ad40af8b088d9b05042ad46a38d9a1a8a055c0b301551b363668d4d1521213e362884f1536055c3ad484f909e056c0ab814312a1213e6a781471aa11e5e1ad89d48ebf1d7c09b813511791cc636d85470a751b6e36d8a010f2e2b2a36dc6db0f2e04dc46246db8e62285a2d1c5a30db6050442746ff8dfe355242ecb2b1526054c4db484f91b2054c4564825904a198a3c0c7811519209633381410cbd1ebe2a385048d7f347414f46b58f5e2cea356c4cb05221a6a33fc6c90d5914ee29d8a0a8737301c0cc8d7507360bf464845458cc6184c35f81350a890dce35a84c70272051445940b3816619fa054c37301511d9e3b38691904a053434848259312052c4b8482189be29944c487db82d62bd226fc7db09be25c23edc16502be2a823b2c9a715a6057c54146298eb2151c2b1c5630c511bc6331861302961bc4372c5470dc91bc633186f10a861d923c4c6c909951b76331861302721c12333c6dd0a86199a3c0c54315691ab614884ca8cbf1ab42a1865e8a3f151c28f4705904a2082353c6a70e0a05340a5896c8d3718c442787890fb61a6a2b1c5630f02285a412c54710491d963b286128ac7158c314485796ae285c0a38904909f151c31848459362150c4ec48258a822eaa410cba50a862fda3edc14d0296151c4b847898a8e1d9a318c6310f1205340a589668f1326540af8a708ecf29ec4cf815f15951d960a58ab48a8b1ab42a2865e898f1d942634629960a291c09a8b568ac7) (q (ReplayFast.packedGroup 6 0x13d2422c137128d1e5e25c84c88ea705140a1889e8bdb0e641ec83db0b561ada22ac5ed146506d60df81b4889f115422784f487370f641ed85ab05a9043e1cd810e8c4705044f445118a22188a321c64311f11c7e2b7857307b51af65f78a4707462f7a178cac5027a2842175c79706aa0d644e741ab83561c7a087c10f0ea604244f2410d821a0bc45f982eb17b9198633088c7026e280a330c141026a23c2321c643117204dc4fb4643828204d447141b5836a2882086c2ed0d79042e08586430219044e089866085b70b6c3f3410d966204340888a188d7b0b9c1778be485e30ba41788be289bb070435e405b89ba016a380c70114e517b62f68b34907304ec5264837920e051c50c483397d20ecc558480b949a2d740a089469003245c58f814517251f6e6a587db028a04e447347db8fb62b0a27cc4f914622ccc0a0892489f313e40a1814511791f6e09f88fc8fa3069c2de876f09050b5e01082d6869b0df4295834c8f7334342e94687841e08aa2b5c4730e561be21ddc0cb056e173a16dc82b103e06443e7427b80de15fc16d4235871a09ea0f3c3930592167c36986d118921a1c2b5836f03ce08d42618c4d07751ed641385df1055003e007825880c30b24030477f97b224d40a28b428ebf16dc2dc8bb0866309e420e41978ebe1dfa03dc093011a001c0cb83310a5601ec1a347af863a2d423c0cb57160a04dc4a0462f8a3231ea312c62f0c4a23fc09a88be8eff283c47e813b1585199e4a18a4902822d6214ac0c30529198e3098663026e199a2acc5070a1a156217bc2f70805197e2b985790b990d1604983451109147e32f851f0ccd1d960f58d588c47141c286830d1a91179631185e48eb71b9c562816f14ad1d4e1cd810f14311b9606582b11b2d073e0e7800489571b943da416182c22714552815f15f10586255898d02c225d2366c6cd159a2cf40b08a7c8dd71d4c3758aa302be270a375c16102ca25ca231c4630eb51b8e371874302c225da231c4630dd51d6e2318b5f08a62d52272c7a30bc21e82271c4e509c601ba0c5c18b1a611b163628b3d0d8a2b340b289a08ea7262c57b816b14cd1b8e0b287428c471b8c3114743938e2bec0af8aa68e5f16a415847258b52173c2ba8254808f011c00d8cd88e1327740a68b0c859f1c240778740829f1c940a782ce8e4b2bec0ac898e8dc71b8c37e8a6b02ba297a385c5c50b82160a375c45f08a22d62373c16302d229d2372c6e5029e052c55046e595ea055453246e3829e052c55346cd993a1baa362c6c515ee05344e146c5829e05644c546ad8ce2257a337c90b0cde22c233bc9c7154e054c5a0466d9086110c4114427884e1ee46bd45938ba6173c2c982b28cd32004405843110650d0e1a18bc48cc304243304007818a001c6914661822a29ca32cc111020a2a62003cc89000d188e3118ad086170c2c43145bd818a069a230cca10fb90ac606582b088bb1fbc41887d50322212222dc1150b790fa60838a7c87cb09b42e9426b8a2a2d1c15a41318262219a134c26b04d201ba0cdc19b10620fa41f2883e887b116c21e444d889a1184228845716b9116e22d845d08b22d5232ac0d51b151136226865488c32fec2308b628cab116422e8b5e851713ac1454649934a05ac540430b861620f2022c0cb07320112323c7c118b61fea313c6c518ea189a315c75b14fd180e39289a28bd728fc57c813b126114b640680890f350aae2d582aa89e713cc50e890b02762b420f7c943149204ec58341eb8a5a17ac0f581ef114d17ae43d88aa8a5b14b409d85eb03d607bc4be45eb930607b456d452d8cd2288c0f6895889e713cc5038137119513ce0a0813511e913b641f85e110810b9617282eb05be274a26fcab91ad62c42255c16502d629a2217ca5d1302054c56143f987f21d4a213c42702aa054c4e24427954a05644ba43f987f205540a58af887f329a40a78aa48677048c6be42cd860a0c041e941dd80a20772156c29b052215fc01f803d0022004c09984ca85470284265424f8a0e14342af420b8a3a12420eec1dd0b4e33dc10580cb04e6173427084d70986093c41c88370aee1b4c62483eb0f661a643e8424f83ba082c2d38cf7019609cc2e682a30b1e13841f582ad049e0a24252879a855b1e1462387a6849f0a24097824e8547169c06582730b9a0fac151424f8b1e093c614851d0f390a8e26b84c30f1a1fd43e28d330da6312434c87a884ff00646cd420b90a61fec0be812f105a110466287c083bb0024432883d19ee169c3fb812f01961e7c0ee8cb90d960e3413f820b1ad10a2e2708d1506fd093e2138d82801301440044219823a132a0d5c35906aa2672045c243099500260048291052e022c05fcc25013d022e0d583c70792002414d808b00ba02fc35641ab801206ac6ca872b017f347400482910536198405f85a71106025c10c828b19ea07a210cc8ab12b205044cc41ab823a36541f586e0817f208c2f1882c811714fc301800880ff059c4cc400980a201fc00480bf024e349c04584110b4e170c43a85c905260e646b480491a36223400c82190a6216741af8cdb03d2220c385828b0a8e1cba0d1cae1123a04ec51340f795ea24b409d8a3a811702fc00481271a4e169c43a8d9503460f2468d824f0526022c2a380b98dce2252045c64709be1f6c5324045855a) (ReplayFast.packedGroup 6 0xfa40a644b58c8e13d21eac0390223120c208811083cf00e40f343bd85a213ca0f3c483088a079a088c5450222351439e41e78822174c136833903ce11841c0c28d046f189403a84ca83cf0a5c2a241118a8215146a286da807300e40f38483088a1034208867903f20144065821f044e086c306858302220e04246823706150e0604c809e846f123425b875d05b60b143f08131109220fc3fc836b046e364a088c0a709961d9c353814d05220b9c08886310d3606fc185877106db08b4439423990320dac41541e783ce00e2112c5e504721d6c37e8a5e841329ac46f81371501079e24184110cf20e5c0db8cb3051a0ef414f41b780a2170411240bd817a06dc097881f0ffe1e441c0882c836f0dac40d836b100a20243e5878f03ce204a01cc03902cb111424141518ff219d43f0414f8cee334c13140bd8fce0dac3f2407f82ba1d6a027c04f00fe05a40ae817112f501fe027814f15a205944d2404f809e02f403f8ac4817b05440ad8982809f053c5a04039809e120c208840d04120c2c3ae83d50e2613d436d82ed0a8e14ec14882970c4a042c0cb84b5017a190c01c81b7045e307c1b687cc896b014431286db05da029c26586e50b6212dc25a86430e3a06dc11783a687ab35141ea420984ca083c24681d70132024c27a86db032e16ec4318547041214ea1eec28d09950f5603a82df0d350f464338d5710810f162ef85190ff21efc248883e877b18d436480fd09950c8e02880cb18710b4603a82df077d013e168804f0905098e4458932809f112420887130b6613d436d82ed077a042c1c481971966329c11583230c8600e40db866504c6192c3268c37009e02d430f83a312010ef6136828f052e189429d854708c10e262ba857c85a3120c2088d4505a218dc14f42c78fe60b1c3f542d180ea0a3c16884ca85bf03f432280fe85a301442e2809483cf079c69941ab887606aa155c12d0dc5066e224819a84d710242c24261886618ba11cc1510dcd01360268714842709b4308405f8ae6017a108c443077907ae23a8d1683bb0fd40ee41e199a60efa0d8c0130361001e0288006836301540754085841e305c1358004800f021465e8007077106162d782b107a2305a003c447010a032c1f5800702320f52003c447010a0a4c14d829907d6001c64b81b1030a0fac0f08659082209820f0c0c91b1a196420881b303d506163d78084800f111c042829305360e641f580cb0b5614f46b482110426086c64981e107ba0b4400383d30d8606142a48658800f324c60e80c91a360e2458b80070472362c0c281eb83d6115a0f0c3c50555076625a84ee810b0784042821f05be076414f44a98a9a1b620ecc6790f11021622383b907d6032c0f0821b082e160c1e380d502661064208889b043e07642e38291010a1dfc42886070ebd1166146829e87d3009c43943c9911a0a7a0f0c1e107d20a4468e8d4519a609140d98447076e132c0be83c90c2e17c21f4c1e119a61164147821707d21044065888c87d30fa40658447048a34fc609888488b30b7c14f43e98126348c607888484d716b4696822a83c3078420882df1071078616f86170df10766287850901960fa46448d7300c6078444d81d90a26116421041d983b20ee20f0c3e90a12143c6d780cb03c209ac04a829e84d70fa425481e119a6132a0f0c50f0a122d1c289828f04d60782254c3e90a1e14245a38d9c885f143c2848654856b0ad40f0c77703c10fa62878509085e087c16f83e91a0a0a7a1f4c2df07d212a42174201837e080431d825a895319e420884ca85bf13fc22341158d4e0ba416f84a9169d04460888114885f0fa4208842f1073189430bc4570c2e0a24357c7fb0bc21fe2217c3e908220a442068c8f0a76032c14684570562092c61c86430d3e07b425886ae87d3032c1f483730cf2144c2878509084215e41c380d700c6026c1db842f0a010fa6287850907d11dd64a38839161511662bc80d6848b09142234221844208c411788d314b204dc5374221844208cc48a8b1d026e2b6a217c45911290456083811514f9088653a88d7026e297a09ac22115d100ee01d8037026a1dd20f5c1eb01710536217814d132e057c539414d829a052c4b445b98b7616e243ecb210ea51dfe14f84bd08791d7e3af877e8ea7180c37c815902d621fc21346038c061d4c43e4845965a08cc58e40858a9a154c042461788ae0a243f8454996b610e219ec895161621145ae431f867a185a067c3d3019e157a130c6eb08ae0c7c2a482611041220e0af88aa84c316ec13047af981e345a1f4cd8b010a0fa23d5c3570f55196667b8883076d0fa600e81e0863b1ebc18e8a15028e240a1eac3d51b510ae61d182b88227044c32c83e91661226e06a8696818f031c6c645b98b722bac4a5813716c1226604f84ca912f02e42a38820912b225447881451599225609c813f120d223e1498160911b0254265488181820492436c8810b7621b2193c32707b5222e52081411681221621e83b688af115c3db46478b6e1cf218fc607063e178432348838066115a440ca2f0b6e28d22aec55d0ee5114622884f28cc323b44ff8141159113d633084f4867f0cfc3d4487b88c606cc226486f827a25ea3aec5df02611cf63ae873c90db16e452846c38a121b0a22bc7bf0bc21f0209ac9eb026a298a228c45708a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1843df408190360a8440a406b810207e2030c7b30f5206443d3401f803e08e404d80610261007e04d806107a210dc40d801f08d204c4065820f0ff606cc3d1812f011223c44a489070826055c0ae81e511b609344974061813610dc40d801f06ce01ac1c2838302160adc416884b0ba633f42218309098621842cf806080d732b4659809b109610dc00f84690fc603bc416806b088603f41048a811a32090c07640f39abe008204dc01f0372026c1be810b07320e0c1c28469084a02440c280210bda108c079867918c6144427a82c5009e148c14785dd032e1b2c2dd838d02a1061600f81b901360df4085809108d20d9c2128d5f01e60b140c282da81e70e641c185af066e0f6c16a80f30351061609685230bba1b4c335832509261e34614878482170e0c1c282b719fa02f61eb85d11abe0b5204dc0bd0496007c0dc837d07060e142348269062e026c1408d23030a19e40854185981a0b4204dc303030a2efc09785510a961fbc3f5809b07ce082a18bcd1f0826105468c831705020b4406d813301060844191829e862f347c1818bbf0aae03c414f82ff064611542dd83d4860720fc40c85230ff212443df40ed91be05044f940bd8496007c0dc837d08d202f4076828105b6110c3ea883103221fba168c3d50b7626ea140c849088620aa076c281041203b460683be8503100468f83d5137616ec14088488497007c0dc838507060adc2e983bb0af632cc234838506fe13842a5855107060adc04d824b02560efc06a82a2837310dc0dc842505a106e6659801f062e0c0c0dc4317911209cc22c42d181220f143de87f7102a133c0978dac850320fc3fc803b0fc1098641888470faa1fbc140826084130b441de82410411061658685bb15dd0146028818481e30144078431180a212a217fc051085d0b7e028834480f7014403d42c780a21c2a158c05118710abe028872e854b014415842a380a2362a138c051187d09be028863884af014443a424780a20e1a11ec051062d08e602883ea80bb014402e423780a236ba11ac0511ad10126028804881af014406b422380a2302a108c0510979039e02880e6834b01440d2420380a2095a100c051048d026e028809a83f3014428a41e580a2160a0d4c1a90b21070e2ee8c290d9608d43d341158f9e1ffc30a87e6817b09bc138859081530844344836e812b050449540918b0e163c41f401f886e007a01dc2871b2500e603a82de803f007c24140218036008418884f0803f02f401c84250822103420784450876007c01d80910126006c601403b854a1b6c27a82ed019600ec116820f04ca123404a822b032e0f4c25a873d1afe1b240f281c3014e1c741d3403b851a1894018c605095d007e11180a908920a3424681f901520a34132801f05220f4c2af849d0565007e146822d0cf2039429f82af0a1e14bc08a803b07a61a8417f82bd0036007c05080eb0c62053408081bf0b7608042da825b0c96193c31e86ab0406179c58786d10d9619f41c6803104fa1faa111c1b904460aca0dbc0510791025602882ff199a0af4115801b012a08f4151411182be31f205ec483017a1114208811110ca1fec40d83d1105a04bc1b58b02822300e405e81b7088a104443287fb1036212c3f1882d022204bc077836b0cf2299205ec48300720abc2128445017a08dc15784250a32177c41f8239105620641908c2d04c108de431883b107a20544238523191a159205ec039017a111420881b70222118416385d306720a3c11b42c7836e0bfc15e801f01fe0e02088c039058e04420dbc26d0b52164a05ec445082219e40dc82ff056606dc15e84d50b26006c00f85a901d6018c04e876709960a0c05e883d0fee12943cf42c7994e09cc2bd8ccd04550a862ef881882b3056454a41659a760a8201cc16500710a8603a809101260efc00b806301f1082e3848b5e822b1efc41f882b10ce2064424885f1956025c18482c906ca1b4a01dc0510d9212a42dc814c80730c6c01c8449084a120c208803a821713d42dd8196817f04bc6c1403b819600ec054810b09ea02fc1e8410b80a201d46a283c8817f032c27a8625017e16ec2db819704ca08741628503058e34e414383e70fa902fe41f87f910321e84097808911660e8c47540a98cf2132c10f80be807714fc1058291051e042c15080750122024c054801b002e019c03182d301f200ec08a814d0d3e18c401381bf06da0a32105c1f904161fec40d87a307a204bc04488f084170a0c0658291044e0f4c28184c307d21b2c1c6820b058e04bc13e86b30f0913fe00b8c428543042c27a86db0e261a8429d81970b760bb40df8779054217a225bc20f04a90fa62bb83e90f3a149c40743e98bba15dc2c388588637120c222831a85bf0b7c265431b8072120c208831a8417203c3f2880504161eb218dccb30946329c139857b0ba6092c1468051053e132c2a685531a09092e02880cb0cf2167419c80ff00d21db20f3c8d114f60c6c53b410d8d5a354201cc039107a219440a85230fee12443de403983ce043401c824b09050f561ea8d5302b6055c4b943d5956e2d7a125c67908221bc412582390bbe351c40d424b8d921d9a0f3c039037309cc2e9410d83ce00e408683d510c6120c208840d0616014425a8075019608b413282b11a8a042c14f80a91872092c37a81b910da) (ReplayFast.packedGroup 6 0x1040098011007a00fc029846d08ce01540998501008631dc34d40558082014c233801500aa004c0758013002204cc1b94053850a0bac0618013002204cc00a803d007e08a200ac04108e211ac23784450eaa0a1406182eb0029010e019874708661daa00ac2850066014c0218011002a00fc02c81b1011e1ba4160867b039a1cec387876101de0a2a0e6c73f0a821da43a680a90e2d023e00a8059011e06646488d74811f005402c82bd0e6606c40f6808e8363010c01f883317dd023e0d88033008600f401f87470e761c3c35e80ef06ee0e52020c043007e023c1ec803300aa014c02c804103060e3c0e681f108c61d3a0f8c443087e1ce20e6c05300b200cc020838f00aa060c021803f011e0f6414e817d0e9e073439c4041807a00fc14082bb00b200cc029838b059e0b5c0e6808f008200f401f829305520c0c4bb8a8903e21bda181c08f008600f40b58d00839b023c0218013002200f401f8beb039a0ecc4e8815f02662c0216bc2cf00b200cc02982bb0716010c01f808f07b200f439687370ea20dac4eb80970df50a162cb8284859f010c01f808f07b20b3a047c08f00aa016420584ad0805023e04782bb80260044099849e850b00cc3b9408f8e66023c01f803d05030a041df41ed86d61cfa047c05300aa060c23c8475007a010c3c1873f086a0982019c0530086004400a803d00b207b415d803300ae023c175828508de11e423a8261057a1ca418c82bb006601c4167c73f08861d52150c16b14d50a1602182bb03da0a84019847701860da414682848543004c0088133002a016415d803300ae0af40d882a105d60044029808f007a00fc3ba8877060e0e8c502815f13e10a8615d803300e2030c175804306d200fc3a087350e8a0b3c145c2c9155900ce019829303d900ce16b803d007e1c0c3aa80330e7e025c2218977054203bc3b4828b0e2d00ce0f687030576010401e846b05d60a6c01942eb8f0610cc3a642d78576111415d81ed0f06010c01e803f00b20f643a68cdf08f21cfc219826085770154029818303d90a76021803f16a62a045af83a90d1507b60f6828180260044099426782ae26620f6c03d007e132c0f6828c8453140401f803d077e11140298011002a0164233843703620af4047869f0d4e13d425883a3059e31aa0f6c72704ce00f401f84cb077e1dec003812f05760a0414587830bae0a441478631029a16ec381876903be08a40f68657131625ec233846d0d22140439f85db05390aee020803d007e0aec52c815312f90aee020803d007e0aea168c41504210aee537899302be2afa154c043007e2f2c55383b317a9099e2d482668543010c01e82ba853b0d4c3584267808200fc13342958822109a142c043008200f439387030e2e121c39f828513522e141ab8b8684cf099c25b428b8086010429e84c08503010c01e803f099909a6070813284c30bac1bd42578b02099402e822a8497032c2c581e4812311ac04842498d9e1c64299423b95d22a540af89b8844b077465640e781ce0f3c64d420b8a620174653420981b6324a101c33b03ba126a0fdc4b300e507d617c879709720b5a0e9cd5f185d07361f78976836f06040bf806e817b155c242407187ea169c05e8c670ae609242e9807107a60e0c1c282b680e301c41fa80bd0ba6074c2d38c670ae6092413b801f0b2207ea038c3f5017a174c14e83f5017a0f4c2388070817b13ac0db84d7017906de1fa850a81430a340db40718142102202bc4370a560df40e681f500e21214060805702fe0a2a0e6c07100ae13841be852b061a07d421b82a9084214dc100407180ae138421b8070818709b401f80410e49015e06184091b460df42ac8437069a015402b80590529030e6d1837d0ab210dc1a6848507fe0ff406180570529030e6d1837d086e12141fe8559069a14ac1a380c30b12073469082c1003631da0fdc5d3053a1212073c0e71855070e00f847e83731c1c13841b3803e11f20d4c587086a2c3a050c03f133501ae647806b0141065e2c88390830b1aa411d85f502be07ea0a8c7c1029f1ef42ef87be822b032c2d38273194e17341fd837e814f0fcc1fb857e8123119c00f406181da01841e2814e80c3007c239846700c203b421b8091023a32dc07c8407003a005c182855909e102460798d63012201b43b7822d022a1f4462c8c2f014e0a4414b8084814f0f4c35181290d8e26ec0df8681014e1c4c439825b168a192c02685a2822b027c1df40918246017412182470e9201d62ac842280c3007c0768437058a10940308523012200c43f5812f038501862128467086e148c03a806109221fba03ac5230b1e1774368867d07c6326c1c983ab01ca0184018828d092201d407787c481db03b400f811508ce0ffc1fa814f0a32109421b810b050605443f588050f6604bc61485670a361e520a8c10b050616a40a880cb055e09c4209833f05221bfa0a8c519094a12443c2414f8fee20f43de84910a4610dc40a4075829e29d44f4815b028225ac03a88d6822b00c4076801f07ea326c233842504c20a3403f872b029e10dc221881f0b1e0452076c0ed09ae007c23983fd07fe0f7a085c5a9019609c412c407f8bca01fc11240ed803e0ffc1fe857f08e60f7c2e48459003e11cc1fe83ff0afe0f7c2e485bf053e095c101820f0a62026e6bf825480c3)) (q (ReplayFast.packedGroup 6 0x16e02d85d3079a12fa057c1490fc501ee644807a815b16042bd832706bd01560048160806f139c2e9400999a603dc0ca8008805716ec3324009801203dc33c8a6911e62b3c113821f15ae2bb401585cb045a303458281bd015a041401b802510e60bb4585805d037a02b40828037004a21cc17082ef15fe2c4c1e581f48057002407b821f15da089c56b88f30cf22b7402a8b0b00ba29a41198acf015a04146068b0500560b841738aff15fa0f2c643405594d22b7411988f3159e02b408280c905da00ae19486c915c5002609a828f034a0154003802b001216542e7405581fa03dc33c87ba805703f407b8579026a15bc05781a50f7608ec0034009834a03dc091805d00120c0402a400981ee03f402e8123034a002409b83cb05ed002607e80f7048e04d402e856f015e051c0d287db00120ebc1da844710ad00263c08203033e0b9c0cc802b020e00dc02e814b121214a4058880900120f1c42b817b06e1069607e80f7034a141c6068485048e108209bcb51026e24fa0d2c0fd181a121407b8247084214340354195817633840ca417b837a089c0bd419f969604dc49d413581fa04d407b417b963204dc488414791ba04dc53f41358cf20fe2092c41d0af20692081c4a7092a1e72080c305039503f607b80bb15b233ca07bccbd06e503266068b04818f2a145ba83b316e102e608f847500aa017205bc2fb057902be15880d2814707442508d1280d303c467340558806169c2054039806a00e402a8069113623fa034c03501a60154034815301aa226c099807d115501a644d88d680cb0194034815702b6235c669896a80d319dc669893280cb2d0453a88ff02da334c4cc40558072034c01a85b3004a015401b80650e56028c5a08001167a05b408483b1133201a4001821f1659028e012817b02f2055c33b8bd5043e2ed405780a3037e31845cd40af85da347c5e740a3806e0b3c32840698d1a028c62c4065806a034c01c8055006e00942d98411043e01940008b2d020e1cac59e806900061a3461b80ef0c96097a001c1bd000501a605280b11332347c59d4065804a05142138d1f179a1cac10f8bb302f616cc5e982ed044e10140de8b6c80ab29d40a28aa508220354553815b0bf225aa01cc5ff006b0edc2d98055006a00e452f803700ca07246c680c711d2028c06480bb15be009441080690dd6042417680af075e1a340df827315d102be0328447059501a660e823c80cb015401c8a5f006a307464b83b70b6627f40328cd3110206c457486eb055201a4579819f07661a3c3e9864d0466197456d8c7915a901a606082a9183a325c0d888810a22174c68181fb05be1082032c0550072297c4fe8103004e00dc01a8c1d076e16cc474814715f20a6414d8ae915be06fc05780650176345c57b85d300d22bcc05b8adb0466307c17682e915ea2bc419a82f4816f336c25c859a80d3040c0138037016d019602a88e9006a27f414d8adf015e0a6457481bf0072297c0818027006e0edc2d982a900ca01a409386eb0ba61ae457980b785c6125a034c0550072297c01a89fd05360a6457480650552260c56f81bf0206009c60e83b71a3603dc44b860915e61ae420185d280cb1d9456d82330f4900e605c803580aa0edc2d98ac502f605e4032867913fa189413d802719a6260c02780350552046c01c833901fa03fc362834100d2007400b8af118ee0e8c1748c2315be06d42fe4065958a05ec2d984cb14be334c4748625004a087c09a80b700ca0b74606823d09560bb436640b7837a089c56a4065806e101202ac0b700aa1894069889900aa02dc31283b700c6034c032812f044603ac2d2801d04e606bc09a82210f8502de02a83b7016e02e61548cbe816f16cc05c80bb1b1a060c0928d170202303407b815f006e0b5c45f8923125e009c176829b123206fc05b82cf10f10b5e01b8025027602c451e8a2d05360bb45128c01037e0b3e077868c82bf27a409d88d68173307415d80b9027e04ec0b0829902be0b3c4f4415f85320aec60e815f12b20b3e206823d0b2a0e240f2823b8b4e111a05cc88311ad015609782cf01820edc6698c97183a015408c82a90a22220411d810103620a6c2e98d03017210840df87ed0e361f0c18f82df01de208444b81fb12d6182454f42cf99a6132c15480fd01fe018c00b808c8597034c03f8d8d01760aee3a182b7856e059c0b1896a856f260c0b68a5e855308941db4023873a008a152c477003d0a7641585e1105909ee3168c3d05e1073e0e281ce832f16bc152402d805a14f413d8065032d00b629e838300590a2e0f683d3090a081c1028040850b0e642228c19084611cc127424b840e0632008c011049502460088090836700440d941c38022070a0dbc011036d04560088114814f004405340f3802203ca076c01101d9065e008819680c30044030401f8022007a010c01100410a0600883ba80b7004402d427b802209ea135c01109c5011600880448453004444341f1802209aa0f6c0110811017e008805e839b00442b441b1802233720c6c01106fd030e008818c811f00441ef406f8022166202cc0110b21015600882ca80a7004427d404380220f02020c0110b1100fe00884f080470044011403d802201ba019c011056d005600a8653108900563808a74802711341db4011802200cc2ae4011802a) (q (ReplayFast.packedGroup 6 0x34ec02e8445038604141cb832b0e5614fc00d808106d62ff42d1405d820a0e5c222832b0732306421180b50a0e043400f83f30efa017407d86f080bb14fc02e81e101f61cc202ec05d019616ac2b0410d888a0e6421185070a7e3064082839708ea321438f83d90baa02d414d84c7069e058c30941058a7e1114195839901a6065405a819108460c4c0cc8c9319aa0a6c06e851f021a016c16d853f0322034c05a836b0346123c0188105067e1294098405b823211141cc84230ba20b1c49482f90d6e060402d410d865611141cc819108460c4c04085a70219066629f8195073211140c884230626007c1e7810c832b11141958333041221ac0f986e08323082443581c2831f16bc11a418d85560aec150898e82b31bcc0a9815882cf058c0b389748187030c20f4105831a04143d0418d90c61e4c3c581910f0d062e1e18196830b091c13c407190f601c20bdc42b085220120b2c189038a35fc269819c8257362434341178b7e017205ec0bd12110436079801081d30d641aa89be81b70adc0b7817102d2258204bc17102de25d2046c98d02da29a2045cbd702da271203cc4711a35016655c8b8f04662f0200dc7b51059004e6a8867112a2055c086400b80160a6c009829100b2001c05386c90036048c120808a80370a6c02c801300361b24148807910fa0dca02cc6c9002601e410280590246091c15681cd060a156420d405980360a4403c82070536180c37c81710c4d006e1038d45011a0c3c03c8d1d083e081c6a2808d061e14ac1488d1d00f20a6c102801300b209ec00b801900360a5c005800708da224c1a3869305b206b4002803080b3048c0e34013840a0a6c0058013000e01e424280590aaa0df4691854f012e03a408b8c0d05220a8c265409785360dcc14b812b01b60a8a009c07900160a6c23f801280f3002c054817b00f21cac0b2809701aa0a6c23185550a9e0a8a04bc00b076d01e60bd800b01523474630816500f2002c14d8457030a2144406879b10a6208c296852703b6175c04b88690d0a06a20c2c17d17860a7203cc17b082a05940c28079042106160b2800b02f610546308d1d0536061203cc08300f10616295834b076e05f405484631afa04742d1845308ae1a5414e417b8536002c05486c90522013a0b2c2910536007c0538061001602a410281610c421cac14b808502610586364804e815302440034079852e0a440058007040a081c14d8133056a31dc06d808501b60edc04e803100f20b4437c4071800e1142021c00b053d00ce019884100ae03b2019c42500ae01c40f6805302c200cc02184c309ae02a4403403388fe00cc240416183da01c413b827502c201640948146815310cc21887c90ffa02a4408415f82ca0e7c0af4165953a26f40a98b3682c309dc02c828a82bf36ac55141559156235c0a988fe80670e14236800b07fe06346d2807507fa106c019865e81db10d4219880480eb11d4076807100ea052e64a884a8293206c420884b07e2216a03ac3ff08ce11cc02b807508ea03b4038881b0f46059404484f31216188446f814902aa098a0a4c053051901d602e8243048e16fc03a4147803e121209bc0610901048659e8a7507662ce207ec17f03020a6c13583d281f71b241df40bd91ba054c0a588af1a3e23ca05cc1770a0204e42ad40358c0e00d204dc2b31af20f4a029c05309ae1682029c22500a5003e13980cb0016003c1e986a50ba6002c146829f03e20942007c22504e6002c26184e109ae014c146829f03da00c405c80bd0cb61b5c04d800f10aa218407d884c81371f8c3eb80fb0fb1014e13980cb0b52083c02981b9013503ee2168576817b09f405cc00b017a00c414680b90fe21f1407d852b0fce31c404b87f50ae206842f78cbd135103ee05c87fb0fe210b405e828d00621f9407d84470b4e290c3f985770da619cc1b087e681f703ec21c8bd681f703ec3f840b9817a00c4146800b059a077464d87f10f8a1fec3f7817d085a10fc0778aa5154e29d420880b9192e06c40af8a5e817b002c69587f10fe61fec0be851d0b1a10b42ee86d30daa02f42f983d307ca0d9c1f1846501f711043f340bd89861fec69587f30d3a34d40c780538b52082a007c20d03be14e40d08699030a3172005c0fb0196014c14b852b0016003c2a78d0d066a0cb42e684a303f215ec0c5822a801f081414b800b01fa0a6c103800f017a111c0298121052e002c09b4121851a027c32f85d3193609e463a80790cda181c1314079851a00c412484530ced002e14b80fd0536081c10280bd088e014c090807900161ee2090c49b0ba6340c27084eb04f2357c16040798a56081c186807906960c4409081c6826f0c342ab84e109d60c4403c8723056904d60048876816b11cc152404d816a0132082c5b30eb903ee14d8207040a0a5c05e843900a7041414b80fd001e081409a8053023a0ab407d82fd003a037425186c080a704d414d805305221d4c0298135040e0a6c62c837280a70a44082829b052e1afc6a28cd3043214ac10282ad00a60bf46a1860e826b041410282970246092c029865f0ab21cac21041058536081c102800f052e02f42e982910a9a155c2a9843d0c0e08dc01c86f8817b010400f80bd0ba503f61038114801f0a44695800e81ef14ac1a340c983d21f72029c053039a174a058c5e30ff5) (ReplayFast.packedGroup 6 0x340c12983b70046334c606804701e607ba023c43f08b90026004808c808736540608063052633dc023824101f2037c13c8042808f02ec0318cf7008e03ac06c82790119011e06080bb00360a641498cf7008609e46818023076d010e09a861d02e217aa020c0df0661008e0cd86ea804309e46698439062a0e746ca802100fe090469e84f30c4a13d40b4815d13ea01040118441087e0cd40238ac705721982020c5790ae606e41db4021887209e46068cd3061a00842bc85810ae6010436d84f300860d2c147822b08a60afc2e683b6808710e429582791b2a0a0c2128035051e0ee468181850db613cc398845301f61fdc3cc80bf1079010606582790af2035c031809e806b0a6c14882970082010c02c8035051206243db40398196089404c8cb2806b0a6c148804100721b2402d8cf700ba032c11280991966100401a405d852a132a02dc29b05220a5c020804300b204bc01c817d158a104467b8b3e80b31fc405887f68083001c01cc00b00b20a4414d80390772058402d8cb6807300e402c829105360ee412c80c9008205f4540834901f6178c42340398016020402c8291053600e407c8cb709fe013a01cc291053601fc1dc8d1d0072038c032826300ba29d4630815881c7020414883b900b2042c3034039852e0a4410d844b00710206005805b077100e6303803880b70a5c14d8291008618d202cc00b044a0ee200dc02d003607743d740498c0e118406482870161010606480ef108e178c425402d9986006e016808100820d8c016801b009211d407185c30132060402d804107fa02042378299024e01643ee82930425038e020801b0102012423a802d08de145c2d4836308c20a345eb40418302006c02085b3009211d4016846f08f20a6c14c81270e0a016c3a485c303a209bc0718ba9151e058c0b68ae30a6a26ca071c54715622dcc5c68bbd020e08cc0c380f503fe064a00dc475009200b4040812708f2180423780e30a6a006a071c0090037098400d4081805a0a6c09381ed059a101a016c4750059012623a829b024e01240f682cd005a101a024c47508de02040ba829b08f206440c0812707c605dc0718199010e131c1fe804109861d2427485c3009204cc34b876301da05220ccc86508661fa440e86bb0f61038e1b1808707fa065460280e302661a5c3b1419581da206c21888408323060420e841f0eae15cc2bc851104de059e30e829301b502061fa832b010210c424740ab8d42347c055408b81162a9204ec5d90139023626f81670119063e6c3820f04ca094c33c8c110d0d0546004815106e505d60ba81810e2106163958184831312643de4175848e345c0f5846f0bfe10720acc16d04cd054633c850080471b6c22784f28023008c008402f81da00ba080c10102a22f1c1d08a3682a30e8c1cf8a3e82030d0c5e9405b824e0402016c02d0196016a09fca57027e23420a7c97b027e2292084c109028621ba09dc5350011043600485008213255409c8952820b20dc0a18145118d034608483ed0c16034207dc853087e212a079c45f161a293c09d894881d3085c1c440e18bee19b204cc11d0131037637680e913820d6c5e4400f8512037400784e5094a13b206ec5e301ba1f740ba882681bb0374651822501ba328c2d48ca70a2e083c065826d055e06e412b82551afe062424482a681bb014c2f08619105503362d480cb047206e412c40ad82b229cc4cb816b1659029e062876f0909026664d85a904e1016e199844500b6063a022c045098a2d241d08a12812b01d400f408f847200b2043c53f010e1fe424780870a7e219c28c8491029d021e2ef853f0ff60544144827d0cae18cc3d181f71059016e2c0821501c201ba022c4c5073e0e9450c402d805a0e64222805b03220f641cb80f3008a070c086829b016a0c2c1e982f90735016e0228445183202d41cc84230a1a141c016801f0536157c02d83970615016e0228399088a306421180b50a1a141c016801f0536157c14c8c9301ba0c2c02d85d2805b111407983f30732021c04a80a7050a06441f082d5088a025405382850322021c1fb83f3065600b428380cb0dbe34ec0248235016a11d4099808f00fa136c06680ac812b0fd4022830a810f021c14683f5008a0c2c053829f08f211d412786de810f00c410f8299051e0f2c1e783f5088a021c04c8094810f0a641478445010e019204cc62504c615ac35a835505b5025659c8095147101760ab8622808b01741958d3b01f6141c36f832b020a0e5c29f808100360dac02e8445032a1cac23a80b5008a209436485a2808b111429f8105072e017407d85070dbe02d40ca84750e560cac040836b0132066424e8044813301f42d1404581f6141c29f8105072e017422281950e560fdc1f98045013203cc1144199819613bc1348640832b017422280fb0a0e1b7c29f801f0bfe04141ec8cc70732321405a839703320be40eb84f681f7017408283970a7e1114195839901f60654642871f07b60f6408680b5181207640ccc535053608fa0cac19500ba0cac07d8521020a0e5c222847508f21b7c3be8535033214fc04041998a7e0c6400d836b156205b44ea4195820a0e5c29f848f065604141cb8431058904362228c57073232141ec8cff08f503ee02e81050a7e111419581c30e5603ec05a85bd0586213a07dc05d0656)))) (q (q (ReplayFast.packedGroup 6 0x305a002c00d0532006c149829b04fe32cc0288417000e09742468471000a021c26480ba801b09940138037004e00841328445012200342428001181a021c06180bf19e2348c1698373067a1f6c0a882410b7602e4424814f022204fa006c02108da0a440138265041e1114048822d010e03cc05d80f5080e01b43b7811d02461a1c08a80a304aa03dc2d68093019e1a841b9874b09f2141438981fb18b206fc0148179020e003402340298d02096c439864b00962d12013c0210122014c659846d019a0a441578417048e18a2010c035000e09b42d4829f0196083c653802103ca095402e8d7f09123042007c3b702fa003a012c225088d005604880088003347c23684710122111400084170832357c0658cd9007a00540278027004a34fc1488504804f112404380c3017e009c15e808d0c060c7431582e302a60ecc50d804501a10096014802b01060092027c2b1080100ae134828f045500a6224821d1a7e023418e84f905c6021c0df85bb018600ac4018431102d009669f8681021e1124046831d016600a41718087018603c407687210b6e070426e84d1059220a200ac03d088a357c66c80cb0832347c2368471012219e410f82ff1136089c340804f002a021c0618194802b11c405981fd08da044c2228cd90d0202f40dd8087004a030c0788069016e00543ce81030c7e12ec0a982e4809f106468f8061009e016c6ad40618a4a016e04380de809f106468f8025028a021c07880df10ba2c94055845b100100f6000846d0c6d005604481e3018e2022000c4451a3e11b42388091089234fc01e85b31966100421387530002087c14f85d3015a0754657827f035e02bc1178231002a0514469403d807a1d4c04382f3007f002c14f403d843e00de04a829e80631cac242402f84021212013c0a7034d005e00180170bfe004c237801f010d005e001801308de005c6598086802f060414d80270026000c2378471088a32fc043805f002d009e00980870047000c14d806708de11c42228cb3197e0a6468180179b422b6414688968027000c23880fd002e000c2378471010a11ac2228023001603d467c8013026203b409d888e804733cc14d80f4802f000c2378471010a11ac22285ff04ba148400580fd0136004c146803102022014017813080270994149812a8007000c0048535004e023c12e802308ee030c009828d002d008e0478003001214d40c0817f004e002c07580bb007a01cc009828d0062037416d401380060024047825d0bfe09940098022804f000c0478087001200b42ff801f84fe329c139857b0ba608ac0eb82a7006e06da00bc1950115004e1498003811e00245fe803f077e004c0e18017086e0184395814b016a000c1df82910d4634ec0934017838600fc1df80410d2e0e7460284fc802700fc001803f077e112414886a301c6013c0d98481017604dc03a872b0252052c3b780130d8e26ec0d38027037e074c00f85a30282005c1ba8b52809f038c01f83bf016a16f423f8041877e09fc427824701aa01ba01fc0090c42070a01ec0d7019200f200fcd4f0cde055c0ad88a0802f06ac1ae4003800604ba004c041003e002424f8cc1007e02d400b403f8012023c065801f030204943ab841d00ca059c2bc818f0ad9005e00f8009011e0a6c02780db197e0d44066801d002e021c07a803e809f32f400f40418526007e00481c3003e013c1df8021823a032c04b80e7049a09c200fc01f0cf2008403f8cd300120a440e180410dfe045c386809f0a8602d401987ba8083048c04380f3080d008600481c3003e19e403f8247032e0a3200fc01f011e002200fc8910196002400f8021023a02643b7809c8043002403f8cd3003e02d4148873100ea016a004c02100820024211839d073215e433c8d3d194e01c41db4021808200241df8021083d0106004850d0a0e010403583be8083010433c830d014a08e407c835100c6144404040a59b2a03fa040c43906e5000e08c808080031d4c10f80ad0226109c0aa8121004a0514643899900021bbc59e800302be02942fe4121815a044c340842702aa00943a98145000626640008b3d024202943464081810225ac0ad8a7481b7036c0c6412f825e19da084c14d19a61f6a072c0e5021104be1d68648812f032c0c580e6801f003c09787c08117022c04b89df02d62ae2097c82d10a6186c3fd41278a8e199a08cc08102ba05c44b14109804e050c09e81090c122b2204fc6630175016e3b7809e807700ec41a40598a7e0162024c53f0091002e005805a81ef03dc02d404d809a016a019c03300b50216042805a822b059402d407580ea016a04dc09b00b5014e029805a81fb03f402d410b9aee016a034c06900b5015e02b805a820b045402d40fb869a016a078c0f100b5033e067805a80f701ec02d40f5849e016a079c2cd00b503ae0f6805a81c7367c02d40df8422016a06cc4e100b5035e26d805a8193136402d40c386fa016a05fc38300b502ee1e9805a812b002c04a40b182f619a204ac08700b50236082880a810b07b40a3408182de0562032c0c3083901762bc8256809b07b404a404b8096013202dc83d10ca1fdc3cf84cf0949003e22b800f0d5d011e53d81e714f21eac4b140439096178c4214023810a073c343400999ee0a4c14c801b0086060c6c681191b2a002413c85810af2) (q (ReplayFast.packedGroup 4 0x91c07a8420803f11144048807086a20ba00ec00d0015005e09f8139028a233a006c017001a0084048801d010e007c011800501a6051c08b867f0db9005e0068021003e00740488017004717fc018401f810e003400280210046007c22284010122009c1488c611a3a1d4a013c00d0042021c011801f082e024400e8027005e14dc2454027801a0084048801d10e1007e222802d003d008e0068021012200740028017028e18a408d867e802f021c00680210122111401680170046060402f8c068043000c006401d801a00742388002803b0034002801d010e008406980268043070c00080b500420dca013c00d003a070c043821f1a060034000800d016a00142108c6307b9008600080b5065e348c06283791a4a0a0200ec00d08da000a006c087001a00460128008801b04b4002800d0506089400885e310861fc401d87d680230014429884b0f461fec3f1817d0bf61a0a006c035025a001413981e900b20124112829f0cea00340bb80e102e500360f480ef0085001600e800d000a003c004827f1abe16a465982af00720044209807d00ee010200ec005000500360028003003632cc0074005801a006c0028cb3000d0016006801b1966021c006844508e20244002829305320a6c05d80f501fa008412083510d0e007415340219a4a) (ReplayFast.packedGroup 3 0xa9c004822b012216046034017802a0034002800b0042334c011801d089202ec0a380170ac61d64240844502361a7c265810d051e053436381bf01ca07ec053807a804700840068d2301860072010c01506e6005e0548008802b005c00a801700120094054401f84e6003a00bc00d002e047c004829b00f203d46794017800a034c00b8cd307b900760038008802f005c00e800d021500761228008802f005c058800501a6007200bc00501a6003400b80330039005e00280d3002e0076002828d00a9005e0068013003a002400280d3002e008419e801f043e042200fc005003e03bc2dd87c7086a1f7a010c00d08da))) (q (ReplayFast.packedGroup 2 0x51c2228129001a0014146803e800f00240038015001a0044075804d06e50046008800680130034003800b0012005c66980050196028200bc00d1982030402b8105088d001e00b8007001e0034005817f001201e404880f5002703ec0094007802e00240038471001a002c05d8ccf0032330414c801501fa) (q (ReplayFast.packedGroup 1 0x9fc07485d301b20a9c2ff822a800b001c6778007083210440068013001d0006002828d0012000400f4009801a00fa000c00d0016001c00180010176) (ReplayFast.packedGroup 0 0x1000e0014001800e800f006c14c800d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19737 : (runProg 6 (evenMask 217) (s19737,get4 s19737 0) p19737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h63 h64 h78 h79 h87 h90 h94 h96 h103 h106 h109 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u90 Z1527 90) 94) 96)
  have u86 := (R u96 (R u94 (R u90 Z1537 90) 94) 96)
  have u126 := (R u96 (R u94 (R u90 Z1539 90) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19737 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5665 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1207 u32 32),Z7062,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R Z2289 u106 106),Z3372⟩,⟨⟨(R u65 Z214 65),Z6414,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1473,Z7199,Z1473,Z1473⟩,(R Z2504 u128 128),Z3713⟩,⟨⟨Z546,Z6785,Z546,Z546⟩,⟨(R u68 Z1862 68),Z7380,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2736 53),(R (R (R Z4250 u63 63) u87 87) u127 127)⟩,⟨⟨(R u96 Z804 96),Z6921,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2072,Z7582,Z2072,Z2072⟩,(R u121 Z2944 121),(R (R (R Z4731 u63 63) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5724 u63 63) u103 103) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z7096,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,(R (R u109 Z2346 109) u125 125),Z3498⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z6714,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1659,Z7259,Z1659,Z1659⟩,Z2602,Z3784⟩,⟨⟨(R u68 Z586 68),Z6827,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1945,Z7425,Z1945,Z1945⟩,(R u53 Z2760 53),(R Z4406 u93 93)⟩,⟨⟨Z935,Z6941,Z935,Z935⟩,⟨Z2149,Z7662,Z2149,Z2149⟩,(R u57 Z3014 57),(R (R (R Z5191 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R (R Z5788 u63 63) u106 106) u126 126) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1374,Z7142,Z1374,Z1374⟩,(R u15 Z2410 15),Z3575⟩,⟨⟨(R u68 Z371 68),Z6740,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1762 u106 106),Z7295,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2665,Z3840⟩,⟨⟨(R u14 Z663 14),Z6870,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1968,Z7458,Z1968,Z1968⟩,(R u64 Z2876 64),(R Z4556 u106 106)⟩,⟨⟨(R u4 Z989 4),Z7003,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2217,Z7727,Z2217,Z2217⟩,Z3087,(R (R (R (R Z5312 u63 63) u87 87) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5868 u63 63) u126 126) u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1419 u32 32),Z7180,(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u64 Z2473 64),Z3633⟩,⟨⟨(R u65 Z430 65),Z6764,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u4 Z1825 4),Z7337,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2703,Z3892⟩,⟨⟨(R u15 Z717 15),Z6901,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z2001,Z7481,Z2001,Z2001⟩,(R Z2910 u128 128),Z4696⟩,⟨⟨(R (R (R Z1070 u86 86) u87 87) u93 93),Z7034,(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨Z2241,Z7805,Z2241,Z2241⟩,(R u64 Z3276 64),(R (R Z5507 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5679 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1231 u86 86) u87 87),Z7066,(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,Z2293,Z3385⟩,⟨⟨(R u14 Z248 14),Z6514,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u15 Z1567 15),Z7224,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u57 (R u53 Z2518 53) 57),Z3721⟩,⟨⟨(R u4 Z555 4),Z6789,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u53 Z1874 53),Z7386,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2741 117),(R Z4332 u106 106)⟩,⟨⟨(R u65 Z840 65),Z6926,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2078 u103 103),Z7600,(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u57 Z2948 57),(R (R (R Z5101 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5750 u103 103) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z7114,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,(R u14 Z2361 14),Z3528⟩,⟨⟨(R u4 Z340 4),Z6719,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u65 Z1694 65),Z7265,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2611,Z3792⟩,⟨⟨(R u68 Z592 68),Z6848,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1950,Z7431,Z1950,Z1950⟩,(R u117 Z2780 117),(R Z4472 u103 103)⟩,⟨⟨Z952,Z6962,Z952,Z952⟩,⟨Z2158,Z7682,Z2158,Z2158⟩,(R u121 Z3029 121),(R (R (R (R Z5234 u63 63) u87 87) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5815 u63 63) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1384,Z7160,Z1384,Z1384⟩,Z2454,Z3583⟩,⟨⟨(R u68 Z378 68),Z6744,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1782,Z7300,Z1782,Z1782⟩,Z2671,Z3868⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z6875,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1972,Z7463,Z1972,Z1972⟩,Z2882,(R (R (R Z4585 u63 63) u106 106) u127 127)⟩,⟨⟨(R u68 Z1004 68),Z7009,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2222,Z7776,Z2222,Z2222⟩,Z3098,(R Z5452 u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5953,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1425 96),Z7184,(R u96 Z1425 96),(R u96 Z1425 96)⟩,Z2482,Z3674⟩,⟨⟨(R u90 Z469 90),Z6770,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u4 Z1833 4),Z7344,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2707,(R (R Z4134 u86 86) u93 93)⟩,⟨⟨(R u15 Z721 15),Z6906,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z2032,Z7508,Z2032,Z2032⟩,(R u57 Z2924 57),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨(R Z1101 u30 30),Z7044,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2248,Z7819,Z2248,Z2248⟩,(R u64 (R (R Z3289 u32 32) u63 63) 64),(R (R Z5547 u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5700 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z7073,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u109 Z2325 109),Z3456⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z6594,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z7235,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3732⟩,⟨⟨(R u4 Z563 4),Z6802,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z7392,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u117 Z2747 117),(R Z4364 u126 126)⟩,⟨⟨Z871,Z6930,Z871,Z871⟩,⟨Z2082,Z7634,Z2082,Z2082⟩,(R u57 Z2954 57),(R (R (R (R Z5147 u63 63) u86 86) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5760 u63 63) u106 106) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1347,Z7124,Z1347,Z1347⟩,(R u14 Z2366 14),Z3539⟩,⟨⟨(R u4 Z347 4),Z6728,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1713,Z7279,Z1713,Z1713⟩,Z2639,Z3806⟩,⟨⟨(R u14 Z607 14),Z6852,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1957,Z7439,Z1957,Z1957⟩,(R u53 Z2807 53),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R Z968 u87 87),Z6976,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2196,Z7700,Z2196,Z2196⟩,(R Z3050 u127 127),(R (R Z5273 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5851 u63 63) u127 127),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1389,Z7165,Z1389,Z1389⟩,(R u64 Z2460 64),Z3589⟩,⟨⟨(R u1 Z389 1),Z6749,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1805,Z7304,Z1805,Z1805⟩,Z2691,Z3876⟩,⟨⟨(R u15 Z709 15),Z6884,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1976,Z7470,Z1976,Z1976⟩,Z2897,Z4608⟩,⟨⟨(R u68 Z1012 68),Z7019,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2228,Z7785,Z2228,Z2228⟩,Z3102,(R (R (R Z5472 u63 63) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6094,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 (R u90 Z1432 90) 96),Z7190,(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,Z2489,Z3683⟩,⟨⟨Z517,Z6774,Z517,Z517⟩,⟨(R u4 Z1838 4),Z7362,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2714,(R Z4178 u86 86)⟩,⟨⟨(R u15 Z725 15),Z6911,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z2053,Z7548,Z2053,Z2053⟩,(R u121 Z2932 121),(R (R Z4719 u63 63) u127 127)⟩,⟨⟨Z1146,Z7049,Z1146,Z1146⟩,⟨Z2268,Z7834,Z2268,Z2268⟩,Z3333,(R (R (R Z5571 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5706 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z7077,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,(R u109 Z2336 109),Z3489⟩,⟨⟨Z304,Z6682,Z304,Z304⟩,⟨(R u96 (R u94 Z1644 94) 96),Z7243,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,Z2582,Z3775⟩,⟨⟨(R u68 Z577 68),Z6820,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1935,Z7407,Z1935,Z1935⟩,(R u53 Z2755 53),(R Z4374 u93 93)⟩,⟨⟨(R Z890 u26 26),Z6937,(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7656,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u57 Z3001 57),(R Z5174 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1363,Z7138,Z1363,Z1363⟩,(R (R (R Z2400 u78 78) u106 106) u126 126),Z3546⟩,⟨⟨(R u68 Z361 68),Z6735,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1734,Z7287,Z1734,Z1734⟩,Z2649,Z3833⟩,⟨⟨(R u14 Z656 14),Z6858,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1963,Z7454,Z1963,Z1963⟩,(R u53 Z2819 53),(R Z4528 u103 103)⟩,⟨⟨(R u4 Z980 4),Z6983,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2212,Z7707,Z2212,Z2212⟩,(R u64 Z3070 64),(R (R (R Z5302 u63 63) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5861 u63 63) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1394,Z7175,Z1394,Z1394⟩,(R u64 Z2466 64),Z3595⟩,⟨⟨(R u65 Z422 65),Z6758,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1816 u103 103),Z7321,(R Z1816 u103 103),(R Z1816 u103 103)⟩,Z2698,Z3881⟩,⟨⟨(R u15 Z713 15),Z6892,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1986,Z7476,Z1986,Z1986⟩,(R Z2906 u128 128),Z4674⟩,⟨⟨Z1023,Z7025,Z1023,Z1023⟩,⟨Z2237,Z7792,Z2237,Z2237⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z5498 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6286,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1469 u30 30),Z7195,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2498,Z3696⟩,⟨⟨(R Z541 u79 79),Z6780,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u68 Z1854 68),Z7366,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2722 53),(R (R Z4214 u87 87) u106 106)⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z6915,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨Z2067,Z7569,Z2067,Z2067⟩,(R u121 Z2937 121),(R (R Z4727 u63 63) u127 127)⟩,⟨⟨Z1154,Z7056,Z1154,Z1154⟩,⟨Z2276,Z7840,Z2276,Z2276⟩,Z3351,(R (R (R Z5585 u63 63) u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5669 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1208 u32 32),Z7063,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R Z2290 u106 106),Z3373⟩,⟨⟨(R u65 Z218 65),Z6442,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1553,Z7200,Z1553,Z1553⟩,(R Z2505 u128 128),Z3716⟩,⟨⟨(R u4 Z548 4),Z6786,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1863 68),Z7383,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2737 117),(R (R (R Z4252 u63 63) u87 87) u127 127)⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6923,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z2073,Z7586,Z2073,Z2073⟩,(R (R u121 Z2945 121) u125 125),(R (R (R Z4732 u63 63) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5737 u63 63) u103 103) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1328 90),Z7098,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R (R u109 Z2347 109) u125 125),Z3500⟩,⟨⟨Z334,Z6715,Z334,Z334⟩,⟨(R u1 Z1663 1),Z7260,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2607,Z3786⟩,⟨⟨(R u68 Z587 68),Z6830,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1947,Z7428,Z1947,Z1947⟩,(R u53 Z2761 53),(R Z4410 u93 93)⟩,⟨⟨Z938,Z6942,Z938,Z938⟩,⟨Z2151,Z7663,Z2151,Z2151⟩,(R u57 Z3015 57),(R (R (R (R Z5192 u63 63) u86 86) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5801 u63 63) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1377,Z7148,Z1377,Z1377⟩,(R u15 Z2419 15),Z3579⟩,⟨⟨(R u68 Z372 68),Z6741,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1763 u106 106),Z7296,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2666,Z3854⟩,⟨⟨(R u14 Z665 14),Z6871,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1969,Z7459,Z1969,Z1969⟩,(R u64 Z2877 64),(R Z4570 u106 106)⟩,⟨⟨(R u4 Z990 4),Z7004,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2219,Z7730,Z2219,Z2219⟩,Z3092,(R Z5424 u93 93)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5870 u63 63) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1420 u26 26) u32 32),Z7181,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,(R u64 Z2474 64),Z3642⟩,⟨⟨(R u65 Z431 65),Z6766,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u4 Z1827 4),Z7339,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2704,(R (R Z3970 u63 63) u127 127)⟩,⟨⟨(R u15 Z718 15),Z6902,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z2002,Z7483,Z2002,Z2002⟩,(R Z2911 u128 128),(R (R Z4705 u63 63) u127 127)⟩,⟨⟨Z1088,Z7037,Z1088,Z1088⟩,⟨Z2242,Z7806,Z2242,Z2242⟩,(R u64 Z3278 64),(R (R (R Z5508 u63 63) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5691 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,Z7069,Z1235,Z1235⟩,(R Z2294 u106 106),Z3413⟩,⟨⟨Z251,Z6526,Z251,Z251⟩,⟨(R u15 Z1570 15),Z7229,(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u121 (R u117 Z2538 117) 121),Z3726⟩,⟨⟨(R u4 Z557 4),Z6790,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u117 Z1903 117),Z7388,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2742 117),Z4344⟩,⟨⟨(R u65 Z843 65),Z6927,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2079 u103 103),Z7601,(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u57 Z2949 57),(R (R Z5111 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5751 u63 63) u103 103) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u90 Z1338 90),Z7116,(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u14 Z2363 14),Z3530⟩,⟨⟨(R u4 Z341 4),Z6722,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u65 Z1698 65),Z7268,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2613,Z3799⟩,⟨⟨Z595,Z6849,Z595,Z595⟩,⟨Z1951,Z7432,Z1951,Z1951⟩,(R u117 Z2782 117),(R Z4474 u106 106)⟩,⟨⟨(R Z964 u87 87),Z6964,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2159,Z7683,Z2159,Z2159⟩,(R u121 Z3039 121),(R (R Z5247 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5816 u63 63) u126 126) u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1385,Z7161,Z1385,Z1385⟩,Z2455,Z3585⟩,⟨⟨(R u68 Z379 68),Z6745,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1787,Z7301,Z1787,Z1787⟩,Z2677,Z3873⟩,⟨⟨(R u15 Z706 15),Z6876,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1973,Z7464,Z1973,Z1973⟩,Z2891,(R (R (R Z4586 u63 63) u106 106) u127 127)⟩,⟨⟨(R u68 Z1006 68),Z7012,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2223,Z7779,Z2223,Z2223⟩,(R Z3099 u128 128),(R (R Z5453 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6022,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1426 96),Z7185,(R u96 Z1426 96),(R u96 Z1426 96)⟩,Z2484,Z3675⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z6771,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u4 Z1834 4),Z7348,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2709,(R Z4166 u86 86)⟩,⟨⟨(R u15 Z722 15),Z6908,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z2033,Z7518,Z2033,Z2033⟩,(R u57 Z2927 57),(R Z4716 u126 126)⟩,⟨⟨Z1134,Z7046,Z1134,Z1134⟩,⟨Z2254,Z7824,Z2254,Z2254⟩,Z3317,(R (R (R (R Z5550 u63 63) u93 93) u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5701 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z7074,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u109 Z2328 109),Z3462⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z6606,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z7236,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,Z2560,Z3756⟩,⟨⟨(R u4 Z564 4),Z6806,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z7393,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u117 Z2751 117),(R (R Z4365 u63 63) u127 127)⟩,⟨⟨(R Z885 u26 26),Z6933,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u57 Z2086 57),Z7639,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2974 121),(R (R Z5153 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5772 u106 106) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1349,Z7125,Z1349,Z1349⟩,(R u14 Z2367 14),Z3540⟩,⟨⟨(R u4 Z351 4),Z6732,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1715,Z7280,Z1715,Z1715⟩,Z2645,Z3823⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z6853,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1959,Z7440,Z1959,Z1959⟩,(R u53 Z2809 53),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨(R Z969 u87 87),Z6978,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2198,Z7701,Z2198,Z2198⟩,Z3052,(R (R (R (R Z5276 u63 63) u87 87) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5852 u63 63) u126 126) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1390,Z7167,Z1390,Z1390⟩,(R u64 Z2462 64),Z3591⟩,⟨⟨(R u65 Z415 65),Z6751,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1813 u103 103),Z7305,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2693,Z3877⟩,⟨⟨(R u15 Z710 15),Z6885,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1978,Z7471,Z1978,Z1978⟩,Z2898,(R (R Z4617 u63 63) u127 127)⟩,⟨⟨(R u68 Z1013 68),Z7020,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2233,Z7787,Z2233,Z2233⟩,(R Z3103 u128 128),Z5474⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6162,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z7191,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,Z2491,Z3684⟩,⟨⟨Z529,Z6775,Z529,Z529⟩,⟨(R u68 Z1848 68),Z7363,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2715,(R (R (R Z4185 u63 63) u86 86) u127 127)⟩,⟨⟨(R u15 Z728 15),Z6912,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2054,Z7553,Z2054,Z2054⟩,(R u121 Z2933 121),(R (R Z4720 u63 63) u127 127)⟩,⟨⟨Z1151,Z7050,Z1151,Z1151⟩,⟨Z2273,Z7835,Z2273,Z2273⟩,Z3337,(R (R (R Z5576 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5707 u63 63) u126 126) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z7078,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R (R u109 Z2342 109) u125 125),Z3491⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z6694,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z7245,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,Z2585,Z3778⟩,⟨⟨(R u68 Z580 68),Z6821,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1937,Z7412,Z1937,Z1937⟩,(R u53 Z2757 53),(R Z4393 u93 93)⟩,⟨⟨(R u90 Z899 90),Z6938,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7657,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 Z3002 57),(R (R (R Z5177 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5783 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1367,Z7139,Z1367,Z1367⟩,Z2401,Z3547⟩,⟨⟨(R u68 Z365 68),Z6736,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1750,Z7288,Z1750,Z1750⟩,Z2660,Z3835⟩,⟨⟨(R u14 Z657 14),Z6859,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1964,Z7455,Z1964,Z1964⟩,(R u53 Z2822 53),(R Z4540 u103 103)⟩,⟨⟨(R u4 Z982 4),Z6989,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2213,Z7708,Z2213,Z2213⟩,(R u64 Z3071 64),(R (R (R Z5306 u63 63) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5862 u63 63) u126 126) u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1415 u26 26) u32 32),Z7176,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,(R u64 Z2468 64),Z3596⟩,⟨⟨(R u65 Z424 65),Z6759,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1817 u103 103),Z7323,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2699,Z3887⟩,⟨⟨(R u15 Z714 15),Z6895,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1995,Z7477,Z1995,Z1995⟩,(R Z2907 u128 128),(R (R Z4689 u63 63) u127 127)⟩,⟨⟨(R u53 Z1027 53),Z7027,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2238,Z7799,Z2238,Z2238⟩,(R u64 Z3172 64),(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6314,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1470 u30 30),Z7196,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2501 u128 128),Z3707⟩,⟨⟨Z543,Z6781,Z543,Z543⟩,⟨(R u68 Z1857 68),Z7367,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2725 53),(R Z4220 u87 87)⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z6917,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨Z2068,Z7574,Z2068,Z2068⟩,(R u121 Z2938 121),(R (R Z4728 u63 63) u127 127)⟩,⟨⟨Z1155,Z7057,Z1155,Z1155⟩,⟨Z2278,Z7843,Z2278,Z2278⟩,Z3353,(R (R (R (R Z5586 u63 63) u93 93) u126 126) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z1226 96),Z7064,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R Z2291 u106 106),Z3375⟩,⟨⟨(R u65 Z219 65),Z6486,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1564,Z7211,Z1564,Z1564⟩,(R Z2506 u128 128),Z3718⟩,⟨⟨(R u4 Z551 4),Z6787,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1864 68),Z7384,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2738 117),(R Z4314 u93 93)⟩,⟨⟨Z811,Z6924,Z811,Z811⟩,⟨Z2076,Z7598,Z2076,Z2076⟩,Z2946,(R (R (R (R Z5072 u63 63) u86 86) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5746 u63 63) u103 103) u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u90 Z1330 90),Z7109,(R u90 Z1330 90),(R u90 Z1330 90)⟩,Z2348,Z3503⟩,⟨⟨(R u4 Z335 4),Z6716,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u65 Z1689 65),Z7261,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2608,Z3787⟩,⟨⟨(R u68 Z589 68),Z6835,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1948,Z7429,Z1948,Z1948⟩,(R u53 Z2762 53),(R (R (R Z4418 u63 63) u93 93) u127 127)⟩,⟨⟨Z940,Z6943,Z940,Z940⟩,⟨Z2154,Z7674,Z2154,Z2154⟩,(R u121 Z3027 121),(R Z5215 u87 87)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5810 u63 63) u127 127),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1379,Z7154,Z1379,Z1379⟩,(R u109 Z2428 109),Z3581⟩,⟨⟨(R u68 Z373 68),Z6742,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1764 u106 106),Z7298,(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2667,Z3861⟩,⟨⟨(R u14 Z667 14),Z6872,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1970,Z7461,Z1970,Z1970⟩,Z2878,(R Z4572 u106 106)⟩,⟨⟨(R u68 Z999 68),Z7005,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2220,Z7771,Z2220,Z2220⟩,Z3093,(R (R (R Z5430 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5871 u63 63) u126 126) u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z7182,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,Z2476,Z3644⟩,⟨⟨Z440,Z6767,Z440,Z440⟩,⟨(R u4 Z1828 4),Z7340,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2705,(R (R Z4122 u86 86) u87 87)⟩,⟨⟨(R u15 Z719 15),Z6904,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z2003,Z7484,Z2003,Z2003⟩,(R u57 Z2917 57),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z1099,Z7038,Z1099,Z1099⟩,⟨Z2243,Z7810,Z2243,Z2243⟩,(R u64 Z3281 64),(R (R (R Z5531 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5692 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1248 57),Z7070,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u109 Z2322 109),Z3422⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z6578,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z7232,(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,(R u121 (R u117 Z2544 117) 121),Z3729⟩,⟨⟨(R u4 Z560 4),Z6791,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z7389,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u117 Z2744 117),Z4346⟩,⟨⟨(R u65 Z849 65),Z6928,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2080 u103 103),Z7619,(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R u57 Z2951 57),(R (R (R (R Z5114 u63 63) u86 86) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R (R Z5752 u63 63) u103 103) u126 126) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1341,Z7119,Z1341,Z1341⟩,(R u14 Z2364 14),Z3531⟩,⟨⟨(R u4 Z345 4),Z6725,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1706,Z7274,Z1706,Z1706⟩,Z2634,Z3801⟩,⟨⟨Z599,Z6850,Z599,Z599⟩,⟨Z1952,Z7435,Z1952,Z1952⟩,(R u117 Z2785 117),Z4480⟩,⟨⟨(R Z966 u87 87),Z6967,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2162,Z7685,Z2162,Z2162⟩,(R u121 Z3040 121),(R (R (R Z5257 u63 63) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5846 u63 63) u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1386,Z7163,Z1386,Z1386⟩,(R u64 Z2457 64),Z3586⟩,⟨⟨Z384,Z6746,Z384,Z384⟩,⟨Z1789,Z7302,Z1789,Z1789⟩,Z2680,Z3874⟩,⟨⟨(R u15 Z707 15),Z6878,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1974,Z7468,Z1974,Z1974⟩,Z2892,(R (R (R Z4588 u63 63) u106 106) u127 127)⟩,⟨⟨(R u68 Z1008 68),Z7014,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2224,Z7783,Z2224,Z2224⟩,(R Z3100 u128 128),(R Z5461 u103 103)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6074,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1427 96),Z7186,(R u96 Z1427 96),(R u96 Z1427 96)⟩,Z2485,Z3677⟩,⟨⟨Z493,Z6772,Z493,Z493⟩,⟨(R u4 Z1836 4),Z7349,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2710,(R Z4170 u86 86)⟩,⟨⟨(R u15 Z723 15),Z6909,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z2040,Z7535,Z2040,Z2040⟩,(R u57 Z2929 57),(R (R Z4717 u63 63) u127 127)⟩,⟨⟨Z1135,Z7047,Z1135,Z1135⟩,⟨Z2264,Z7827,Z2264,Z2264⟩,Z3325,(R Z5552 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5704 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1276 121),Z7075,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u109 Z2330 109),Z3465⟩,⟨⟨Z281,Z6622,Z281,Z281⟩,⟨(R u96 Z1640 96),Z7239,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2576,Z3762⟩,⟨⟨(R u4 Z566 4),Z6809,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1924,Z7395,Z1924,Z1924⟩,(R (R u117 Z2752 117) u125 125),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z887,Z6934,Z887,Z887⟩,⟨(R u57 Z2091 57),Z7641,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 (R u90 Z2976 90) 121),(R (R (R (R Z5156 u63 63) u86 86) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1355,Z7126,Z1355,Z1355⟩,(R u14 Z2368 14),Z3542⟩,⟨⟨(R u4 Z352 4),Z6733,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1724,Z7281,Z1724,Z1724⟩,Z2647,Z3829⟩,⟨⟨(R u14 Z653 14),Z6854,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1961,Z7441,Z1961,Z1961⟩,(R u53 Z2810 53),(R (R Z4516 u103 103) u106 106)⟩,⟨⟨(R u4 Z976 4),Z6979,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2207,Z7702,Z2207,Z2207⟩,(R u64 Z3065 64),(R (R (R Z5284 u63 63) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5856 u63 63) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1391,Z7168,Z1391,Z1391⟩,Z2463,Z3593⟩,⟨⟨(R u65 Z418 65),Z6752,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1814 u103 103),Z7311,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2694,Z3878⟩,⟨⟨(R u15 Z711 15),Z6886,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1982,Z7474,Z1982,Z1982⟩,Z2901,(R (R Z4620 u63 63) u127 127)⟩,⟨⟨(R u68 Z1015 68),Z7023,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2234,Z7788,Z2234,Z2234⟩,(R Z3104 u128 128),(R (R Z5480 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6198,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1438 96),Z7193,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2493,Z3686⟩,⟨⟨Z535,Z6776,Z535,Z535⟩,⟨(R u68 Z1851 68),Z7364,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2716,(R (R Z4198 u87 87) u93 93)⟩,⟨⟨(R u15 Z729 15),Z6913,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z2055,Z7557,Z2055,Z2055⟩,(R u121 Z2934 121),(R (R Z4725 u63 63) u127 127)⟩,⟨⟨Z1152,Z7053,Z1152,Z1152⟩,⟨Z2274,Z7837,Z2274,Z2274⟩,Z3339,(R (R (R Z5580 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5713 u103 103) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z7079,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,(R (R u109 Z2344 109) u125 125),Z3493⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z6702,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1649 96),Z7257,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2598,Z3780⟩,⟨⟨(R u68 Z581 68),Z6823,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1939,Z7414,Z1939,Z1939⟩,(R u53 Z2758 53),(R Z4398 u93 93)⟩,⟨⟨(R Z913 u86 86),Z6939,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7658,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 Z3003 57),(R (R (R Z5182 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5785 u63 63) u106 106) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1368,Z7140,Z1368,Z1368⟩,Z2406,Z3548⟩,⟨⟨(R u68 Z366 68),Z6737,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1760 u106 106),Z7290,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2661,Z3837⟩,⟨⟨(R u14 Z659 14),Z6860,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1965,Z7456,Z1965,Z1965⟩,(R u117 Z2833 117),(R (R (R Z4549 u63 63) u103 103) u127 127)⟩,⟨⟨(R u4 Z984 4),Z7001,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2215,Z7719,Z2215,Z2215⟩,Z3072,(R (R (R Z5309 u63 63) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5865 u63 63) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1417 u26 26) u32 32),Z7177,(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,(R u64 Z2470 64),Z3613⟩,⟨⟨(R u65 Z427 65),Z6760,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1818,Z7328,Z1818,Z1818⟩,Z2700,Z3890⟩,⟨⟨(R u15 Z715 15),Z6897,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1998,Z7479,Z1998,Z1998⟩,Z2908,(R (R Z4690 u63 63) u127 127)⟩,⟨⟨(R u53 Z1032 53),Z7028,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2239,Z7803,Z2239,Z2239⟩,(R Z3183 u30 30),(R (R Z5505 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6342,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1471 u30 30),Z7197,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2502,Z3710⟩,⟨⟨(R Z544 u79 79),Z6782,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u68 Z1859 68),Z7373,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2732 53),(R Z4230 u87 87)⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z6919,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z2070,Z7576,Z2070,Z2070⟩,(R u121 Z2942 121),(R (R (R Z4729 u63 63) u126 126) u127 127)⟩,⟨⟨Z1182,Z7059,Z1182,Z1182⟩,⟨Z2285,Z7846,Z2285,Z2285⟩,Z3355,(R (R Z5661 u103 103) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5678 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z1228 96),Z7065,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R Z2292 u106 106),Z3380⟩,⟨⟨Z228,Z6498,Z228,Z228⟩,⟨(R u15 Z1565 15),Z7221,(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u57 (R u53 Z2512 53) 57),Z3719⟩,⟨⟨(R u4 Z554 4),Z6788,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1871,Z7385,Z1871,Z1871⟩,(R u117 Z2740 117),(R Z4330 u106 106)⟩,⟨⟨(R u1 Z814 1),Z6925,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2077 u103 103),Z7599,(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u57 Z2947 57),(R Z5098 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5749 u63 63) u103 103) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z7112,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,Z2360,Z3527⟩,⟨⟨(R u4 Z339 4),Z6718,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u65 Z1692 65),Z7262,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2610,Z3789⟩,⟨⟨(R u68 Z590 68),Z6836,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1949,Z7430,Z1949,Z1949⟩,(R u53 Z2763 53),(R (R (R Z4420 u63 63) u93 93) u127 127)⟩,⟨⟨Z941,Z6944,Z941,Z941⟩,⟨Z2157,Z7675,Z2157,Z2157⟩,(R u121 Z3028 121),(R (R (R Z5221 u63 63) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z5813 u63 63) u127 127),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1381,Z7159,Z1381,Z1381⟩,(R (R (R Z2452 u79 79) u103 103) u127 127),Z3582⟩,⟨⟨(R u68 Z377 68),Z6743,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1765,Z7299,Z1765,Z1765⟩,Z2668,Z3866⟩,⟨⟨(R u14 Z670 14),Z6874,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1971,Z7462,Z1971,Z1971⟩,(R u64 Z2879 64),(R Z4576 u106 106)⟩,⟨⟨(R u68 Z1002 68),Z7006,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2221,Z7772,Z2221,Z2221⟩,Z3094,Z5451⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5872 u63 63) u126 126) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u90 Z1424 90),Z7183,(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2481,Z3671⟩,⟨⟨(R Z464 u26 26),Z6768,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u4 Z1831 4),Z7341,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2706,(R Z4130 u86 86)⟩,⟨⟨(R u15 Z720 15),Z6905,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z2030,Z7486,Z2030,Z2030⟩,(R u57 Z2918 57),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R Z1100 u30 30),Z7042,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2245,Z7812,Z2245,Z2245⟩,(R u64 (R (R Z3288 u32 32) u63 63) 64),(R (R (R (R Z5541 u63 63) u93 93) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5697 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z7071,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u109 Z2323 109),Z3428⟩,⟨⟨(R Z277 u86 86),Z6582,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z7234,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3730⟩,⟨⟨(R u4 Z561 4),Z6798,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u117 Z1907 117),Z7390,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2745 117),Z4356⟩,⟨⟨Z864,Z6929,Z864,Z864⟩,⟨(R Z2081 u103 103),Z7627,(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u57 Z2952 57),(R (R (R Z5137 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5759 u106 106) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1346,Z7123,Z1346,Z1346⟩,Z2365,Z3538⟩,⟨⟨(R u4 Z346 4),Z6727,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1712,Z7275,Z1712,Z1712⟩,Z2635,Z3803⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z6851,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1954,Z7436,Z1954,Z1954⟩,Z2806,(R (R Z4509 u63 63) u127 127)⟩,⟨⟨Z967,Z6973,Z967,Z967⟩,⟨Z2189,Z7699,Z2189,Z2189⟩,(R u121 Z3041 121),(R (R (R (R Z5267 u63 63) u87 87) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5849 u63 63) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1388,Z7164,Z1388,Z1388⟩,Z2459,Z3587⟩,⟨⟨Z387,Z6748,Z387,Z387⟩,⟨Z1799,Z7303,Z1799,Z1799⟩,Z2681,Z3875⟩,⟨⟨(R u15 Z708 15),Z6879,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1975,Z7469,Z1975,Z1975⟩,Z2895,Z4596⟩,⟨⟨(R u68 Z1010 68),Z7018,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2225,Z7784,Z2225,Z2225⟩,(R Z3101 u128 128),(R (R (R Z5463 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6090,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 (R u90 Z1431 90) 96),Z7189,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,Z2487,Z3680⟩,⟨⟨(R u15 Z512 15),Z6773,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u4 Z1837 4),Z7350,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2713,(R Z4174 u86 86)⟩,⟨⟨(R u15 Z724 15),Z6910,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z2051,Z7541,Z2051,Z2051⟩,(R u121 Z2930 121),(R (R Z4718 u63 63) u127 127)⟩,⟨⟨Z1137,Z7048,Z1137,Z1137⟩,⟨Z2267,Z7833,Z2267,Z2267⟩,Z3331,(R (R (R Z5558 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5705 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z7076,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,(R u109 Z2334 109),Z3488⟩,⟨⟨(R u15 Z301 15),Z6666,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z7242,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,Z2581,Z3763⟩,⟨⟨(R u68 Z574 68),Z6818,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1929,Z7402,Z1929,Z1929⟩,(R u53 Z2754 53),(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R Z888 u26 26),Z6935,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u57 Z2093 57),Z7654,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 (R u90 Z2981 90) 121),(R (R (R Z5164 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1358,Z7137,Z1358,Z1358⟩,(R u109 Z2376 109),Z3543⟩,⟨⟨(R u4 Z353 4),Z6734,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1729,Z7284,Z1729,Z1729⟩,Z2648,Z3830⟩,⟨⟨(R u14 Z654 14),Z6856,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1962,Z7453,Z1962,Z1962⟩,(R u53 Z2818 53),(R Z4520 u103 103)⟩,⟨⟨(R u4 Z978 4),Z6980,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2210,Z7706,Z2210,Z2210⟩,(R u64 Z3069 64),(R (R (R Z5297 u63 63) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5859 u63 63) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1392,Z7173,Z1392,Z1392⟩,(R u64 Z2464 64),Z3594⟩,⟨⟨(R u65 Z421 65),Z6755,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1815,Z7316,Z1815,Z1815⟩,Z2697,Z3879⟩,⟨⟨(R u15 Z712 15),Z6888,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1984,Z7475,Z1984,Z1984⟩,Z2904,(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R u68 Z1016 68),Z7024,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2236,Z7791,Z2236,Z2236⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6226,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1439 96),Z7194,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2495,Z3691⟩,⟨⟨(R Z540 u79 79),Z6777,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u68 Z1853 68),Z7365,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2717,(R (R Z4212 u87 87) u103 103)⟩,⟨⟨Z758,Z6914,Z758,Z758⟩,⟨Z2056,Z7567,Z2056,Z2056⟩,(R u121 Z2936 121),(R (R Z4726 u63 63) u127 127)⟩,⟨⟨Z1153,Z7055,Z1153,Z1153⟩,⟨Z2275,Z7838,Z2275,Z2275⟩,Z3341,(R (R (R Z5583 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5716 u63 63) u103 103) u106 106) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z7080,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,(R (R u109 Z2345 109) u125 125),Z3495⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z6713,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R (R u96 Z1657 96) u128 128),Z7258,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2600,Z3782⟩,⟨⟨(R u68 Z583 68),Z6825,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1942,Z7423,Z1942,Z1942⟩,(R u53 Z2759 53),(R Z4402 u93 93)⟩,⟨⟨Z917,Z6940,Z917,Z917⟩,⟨Z2147,Z7661,Z2147,Z2147⟩,(R u57 Z3013 57),(R (R (R Z5189 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1370,Z7141,Z1370,Z1370⟩,(R u15 Z2408 15),Z3550⟩,⟨⟨(R u68 Z367 68),Z6739,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1761,Z7294,Z1761,Z1761⟩,Z2663,Z3839⟩,⟨⟨(R u14 Z661 14),Z6865,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1966,Z7457,Z1966,Z1966⟩,Z2859,(R (R (R Z4552 u63 63) u103 103) u127 127)⟩,⟨⟨(R u4 Z987 4),Z7002,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2216,Z7724,Z2216,Z2216⟩,Z3086,(R (R (R Z5311 u63 63) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5867 u63 63) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1418 u26 26),Z7179,(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u64 Z2471 64),Z3620⟩,⟨⟨(R u65 Z428 65),Z6761,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u4 Z1822 4),Z7334,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2701,Z3891⟩,⟨⟨(R u15 Z716 15),Z6898,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z2000,Z7480,Z2000,Z2000⟩,(R Z2909 u128 128),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R u53 Z1038 53),Z7031,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2240,Z7804,Z2240,Z2240⟩,(R u64 Z3275 64),(R Z5506 u126 126)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6394,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1472 u30 30),Z7198,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R Z2503 u128 128),Z3712⟩,⟨⟨(R Z545 u79 79),Z6784,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u68 Z1860 68),Z7379,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2735 53),(R (R (R Z4249 u63 63) u87 87) u127 127)⟩,⟨⟨(R u96 Z803 96),Z6920,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2071,Z7579,Z2071,Z2071⟩,(R u121 Z2943 121),(R (R (R Z4730 u63 63) u126 126) u127 127)⟩,⟨⟨Z1186,Z7061,Z1186,Z1186⟩,Z2287,Z3357,(R (R (R Z5662 u63 63) u103 103) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19737 ok19737)
