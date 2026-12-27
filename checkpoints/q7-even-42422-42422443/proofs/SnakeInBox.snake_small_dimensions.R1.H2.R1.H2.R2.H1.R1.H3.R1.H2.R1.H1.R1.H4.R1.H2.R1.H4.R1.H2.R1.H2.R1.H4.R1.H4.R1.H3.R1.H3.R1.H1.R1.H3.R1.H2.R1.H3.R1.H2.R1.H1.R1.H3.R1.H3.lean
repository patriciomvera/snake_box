import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s34261 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 90117) (lf 90117)) (node (lf 15503581351) (lf 117653516222492) (lf 15503581351) (lf 15503581351)) (node (lf 15638012101) (lf 9298194954321929224270) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 1153049057351761932) (lf 8523735119) (lf 8523735119))) (node (node (lf 7379454317793767374980) (lf 102263641554972) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 981902372551442476) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192781) (lf 1144052852273938528) (lf 62128917192781) (lf 62128917192781)) (node (lf 1024117) (lf 1044938477575929876) (lf 1024117) (lf 1024117))) (node (node (lf 12013707411) (lf 1080962875541815348) (lf 12013707411) (lf 12013707411)) (node (lf 12416606375) (lf 1026916379263762478) (lf 12416606375) (lf 12416606375)) (node (lf 14832853195) (lf 1022431474957811738) (lf 14832853195) (lf 14832853195)) (node (lf 17249067199) (lf 990882088712699936) (lf 17249067199) (lf 17249067199))) (node (node (lf 981886983751221386) (lf 119855693693018) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17114325167) (lf 9371909862027747311674) (lf 17114325167) (lf 17114325167)) (node (lf 7047274537) (lf 1044959921408114758) (lf 7047274537) (lf 7047274537)) (node (lf 3309861) (lf 1044938479454978096) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 1035947767908483100) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 125351037239380) (lf 13893198019) (lf 13893198019)) (node (lf 13577312605488510992464) (lf 7674584203072756809742) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 24740957921293) (lf 126452763508764) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703057) (lf 1080990361923141676) (lf 7583703057) (lf 7583703057)) (node (lf 1080978823225868432) (lf 1022418279878557708) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974951) (lf 846764700942467094) (lf 974951) (lf 974951))) (node (node (lf 99516071190675) (lf 112155823800325) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974287171734) (lf 7896134304032744914996) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1794255) (lf 1022418281489170468) (lf 1794255) (lf 1794255)) (node (lf 3416479) (lf 120958896832544) (lf 3416479) (lf 3416479))) (node (node (lf 10403111055) (lf 139647037456480) (lf 10403111055) (lf 10403111055)) (node (lf 14161633475) (lf 7896134317226884448332) (lf 14161633475) (lf 14161633475)) (node (lf 893003) (lf 846754804666581004) (lf 893003) (lf 893003)) (node (lf 3375413) (lf 140750106329144) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1351813) (lf 3506547) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 810743593928343596) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301381) (lf 8486484176279750525014) (lf 121510062301381) (lf 121510062301381)) (node (lf 9445818464107210014928) (lf 140752253468686) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 96216999387275) (lf 119855693643820) (lf 96216999387275) (lf 96216999387275)) (node (lf 12148170899) (lf 7600977388355065577518) (lf 12148170899) (lf 12148170899)) (node (lf 7852433429) (lf 936826794463068174) (lf 7852433429) (lf 7852433429)) (node (lf 1007707) (lf 1153029266813255702) (lf 1007707) (lf 1007707))) (node (node (lf 14429642899) (lf 1026933973664432206) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957843482) (lf 1080962874132398132) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876069) (lf 124807187660848) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 140752253616160) (lf 3326221) (lf 3326221))) (node (node (lf 10805772432) (lf 1144052852743716988) (lf 10805772432) (lf 10805772432)) (node (lf 1026932878448541828) (lf 9371909871923351961676) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958091) (lf 1153006176397639692) (lf 1958091) (lf 1958091)) (node (lf 3522881) (lf 127558114312296) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605869320014184452) (lf 3539325) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994347) (lf 1144016568389681196) (lf 34637904994347) (lf 34637904994347)) (node (lf 12322920481182758551622) (lf 1035947767908532314) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 111830139851395718072385586) (lf 990882087907393556) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715087) (lf 981880385204600878) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447589) (lf 95663954755630) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510272585) (lf 1022405086409916438) (lf 6510272585) (lf 6510272585)) (node (lf 139104664527037) (lf 855787293628678170) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10805780629) (lf 138547391594580) (lf 10805780629) (lf 10805780629)) (node (lf 16912982196) (lf 8486430117691059191866) (lf 16912982196) (lf 16912982196)) (node (lf 108203214782563847118798918) (lf 1044959920468590648) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326231) (lf 990888686185218086) (lf 3326231) (lf 3326231))) (node (node (lf 125905424130211) (lf 98962489376796) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466157489704943750) (lf 981897974504915022) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389500973) (lf 990893082486964236) (lf 8389500973) (lf 8389500973)) (lf 3408207)))) (node (node (node (node (lf 155659) (lf 3375457) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 126450682986524) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 117654187327572) (lf 5302231115) (lf 5302231115)) (node (lf 17114734831) (lf 990873291411587086) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812062219) (lf 8926167068) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651726) (lf 1144031961552699436) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901283135817486237712) (lf 9298240003512342544486) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566565) (lf 1153025968144105492) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 102263507550266) (lf 14161207443) (lf 14161207443)) (node (lf 16577454265) (lf 1144009971320225838) (lf 16577454265) (lf 16577454265)) (node (lf 14698504347) (lf 1022407286104293408) (lf 14698504347) (lf 14698504347)) (node (lf 9445881521099734106302) (lf 846773497706709024) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18143888187405) (lf 1135026961791287386) (lf 18143888187405) (lf 18143888187405)) (node (lf 3825606689) (lf 9298140900131284402234) (lf 3825606689) (lf 3825606689)) (node (lf 132506789404901) (lf 120960238706768) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227943) (lf 990899681972748336) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3539307) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 131948912312348) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 139646433230932) (lf 14698504331) (lf 14698504331)) (node (lf 141303419363561) (lf 7674638246268285353998) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 81000834017446539126980612) (lf 138547391594524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131953275027624) (lf 810743596075876398) (lf 131953275027624) (lf 131953275027624)) (node (lf 6107619411) (lf 1022431474018287628) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 990882088041611286) (lf 7986798679) (lf 7986798679))) (node (node (lf 98966046916740) (lf 112159112298572) (lf 98966046916740) (lf 98966046916740)) (node (lf 3825639449) (lf 98962489638964) (lf 3825639449) (lf 3825639449)) (node (lf 2089175) (lf 936838889090973732) (lf 2089175) (lf 2089175)) (node (lf 3383707) (lf 7674701306558673305632) (lf 3383707) (lf 3383707))) (node (node (lf 1564827) (lf 1144039658134208517) (lf 1564827) (lf 1564827)) (node (lf 55530505183301) (lf 981896874993287244) (lf 55530505183301) (lf 55530505183301)) (node (lf 909355) (lf 1152999579327774732) (lf 909355) (lf 909355)) (node (lf 3359035) (lf 1153029269094957112) (lf 3359035) (lf 3359035)))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 837765199679471754) (lf 95663954444332) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121509793800333) (lf 1026938369496318038) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445818464106941382832) (lf 1153003977911222292) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1187857) (lf 131950321729580) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 918829987938271278) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419007622332438) (lf 140752723230734) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056411) (lf 6493974574551758274586) (lf 2056411) (lf 2056411))) (node (node (lf 2214797335) (lf 1144027563976278094) (lf 2214797335) (lf 2214797335)) (node (lf 103916399583387) (lf 8855473082258443518004) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076771388835266596) (lf 936845486160740400) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260687) (lf 1153018272636338212) (lf 3260687) (lf 3260687))) (node (node (lf 12013838499) (lf 117653515894812) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 1026932871938179148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056363) (lf 990879888347234316) (lf 2056363) (lf 2056363)) (node (lf 3260741) (lf 1153030369009254462) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384583) (lf 3441023) (lf 1384583) (lf 1384583)) (node (lf 34637904994319) (lf 1144026463994478636) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858267791) (lf 8486529214475047567450) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007251) (lf 846773496901402644) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 1080959577006932014) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025317) (lf 1135002771931168814) (lf 134702591025317) (lf 134702591025317)) (node (lf 696393) (lf 1022425977131155478) (lf 696393) (lf 696393)) (node (lf 9445872513900345131196) (lf 1044938477978583066) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 32437539397651) (lf 981902375437156438) (lf 32437539397651) (lf 32437539397651)) (node (lf 8523341871) (lf 102261024522298) (lf 8523341871) (lf 8523341871)) (node (lf 135805324288199) (lf 124807724630084) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375389) (lf 990896382766727206) (lf 3375389) (lf 3375389))) (node (node (lf 1026913085091496068) (lf 112155823800348) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 598087) (lf 1144027563506171982) (lf 598087) (lf 598087)) (node (lf 16175177933) (lf 120958896668684) (lf 16175177933) (lf 16175177933)) (lf 3244369)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 3825541157) (lf 981902372551442460) (lf 3825541157) (lf 3825541157)) (node (lf 5302214723) (lf 1135024762163740756) (lf 5302214723) (lf 5302214723)) (node (lf 16040911055) (lf 846761401870663694) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 119855693643804) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365801) (lf 1144034160575987756) (lf 26941189365801) (lf 26941189365801)) (node (lf 132505178595473) (lf 1022395190134030348) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852564533) (lf 990906277163565076) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220629) (lf 102263641866298) (lf 1220629) (lf 1220629)) (node (lf 12819259559) (lf 837768492375031860) (lf 12819259559) (lf 12819259559)) (node (lf 14832845004) (lf 124807187529760) (lf 14832845004) (lf 14832845004)) (node (lf 141304291885296) (lf 1153018272367902752) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 10805797015) (lf 131948912312325) (lf 10805797015) (lf 10805797015)) (node (lf 175925618933792) (lf 1135009369001033786) (lf 175925618933792) (lf 175925618933792)) (node (lf 1080992019110461608) (lf 140751448006736) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440941) (lf 990906279042613296) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 1080989262411497500) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 1144039658134208596) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419347177) (lf 1153022669206519822) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 112159649513604) (lf 95666571690028) (lf 112159649513604) (lf 112159649513604)) (node (lf 131953274978448) (lf 7527109347266800336942) (lf 131953274978448) (lf 131953274978448)) (node (lf 14430134467) (lf 1022398488803180558) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 1153018271696814102) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777027746147745798) (lf 1080976069681348684) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 466969) (lf 963869282746941492) (lf 466969) (lf 466969)) (node (lf 193520556703776) (lf 1044959919126413348) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260681) (lf 990899680899006496) (lf 3260681) (lf 3260681))) (node (node (lf 1564815) (lf 1080990361923141637) (lf 1564815) (lf 1564815)) (node (lf 97926681115941660810297348) (lf 1080976068271833164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 614443) (lf 990873291277369356) (lf 614443) (lf 614443)) (node (lf 3506491) (lf 1153049060304551992) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 98962489376812) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 1144031961552781398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958515) (lf 1153006176934510612) (lf 958515) (lf 958515))) (node (node (lf 5435957263) (lf 139646903238700) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 927837186387722286) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650887) (lf 1022418280415428628) (lf 16577650887) (lf 16577650887)) (node (lf 1711436586065756268) (lf 846766900234190874) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410069) (lf 6443139077) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150619963546) (lf 918836584202731578) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134705543946405) (lf 1044959919931719728) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227925) (lf 120958896865316) (lf 3227925) (lf 3227925))) (node (node (lf 1351717) (lf 138546786959388) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 1144026463994642508) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584194661) (lf 7231862344203410636812) (lf 7584194661) (lf 7584194661)) (node (lf 3227975) (lf 1153049060707205182) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1384581) (lf 95666437472263) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 113256140750892) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040714439) (lf 9372081016405773746266) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 990888684977258516) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 837768495663366196) (lf 14027202705) (lf 14027202705)) (node (lf 134702322458773) (lf 8855401021365870575662) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691792315561036808216) (lf 140752723296278) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 2089087) (lf 990899680496353306) (lf 2089087) (lf 2089087))) (node (node (lf 50031738707979) (lf 117656804655190) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564859) (lf 1135009369000935482) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266394310) (lf 127558584074344) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178785) (lf 990893084902883376) (lf 3178785) (lf 3178785))) (node (node (lf 1368103) (lf 1144026463994478620) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 9298122896727891165262) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 990896381021896716) (lf 1957999) (lf 1957999)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 1080981565829988380) (lf 7046897705) (lf 7046897705)) (node (lf 13893214411) (lf 1035947767908483156) (lf 13893214411) (lf 13893214411)) (node (lf 16040714415) (lf 846764700405596174) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 6442680327) (lf 11476885643) (lf 11476885643)) (node (lf 7583703087) (lf 138546787385388) (lf 7583703087) (lf 7583703087)) (node (lf 941365585509941392) (lf 1022405085738827788) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443547829) (lf 846761402407534614) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801187861) (lf 1135009369605242938) (lf 46732801187861) (lf 46732801187861)) (node (lf 855785096216887446) (lf 7896125296833490157620) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16913244364) (lf 1044959918857977888) (lf 16913244364) (lf 16913244364)) (node (lf 3195139) (lf 855787294031331360) (lf 3195139) (lf 3195139))) (node (node (lf 12819112087) (lf 138546787385349) (lf 12819112087) (lf 12819112087)) (node (lf 13356277955) (lf 9371981919621785370682) (lf 13356277955) (lf 13356277955)) (node (lf 1080992018976014504) (lf 140753059471464) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3359023) (lf 1153049059767681072) (lf 3359023) (lf 3359023)))) (node (node (node (lf 303109) (lf 3539313) (lf 303109) (lf 303109)) (node (lf 3959808043) (lf 1144040757645852700) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301387) (lf 1135039055815114836) (lf 121510062301387) (lf 121510062301387)) (node (lf 141303419314385) (lf 990896381156114446) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9961593089371192508422) (lf 113258623778860) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959840803) (lf 8043618181331607306286) (lf 3959840803) (lf 3959840803)) (node (lf 981902380672499858) (lf 1022408384407977998) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 860217) (lf 120958896750614) (lf 860217) (lf 860217))) (node (node (lf 118207768879251) (lf 113258623828046) (lf 118207768879251) (lf 118207768879251)) (node (lf 1531963) (lf 9371909858729212428340) (lf 1531963) (lf 1531963)) (node (lf 1876195) (lf 1044959919260631078) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 1153030366995988512) (lf 3195149) (lf 3195149))) (node (node (lf 6509830173) (lf 1135033558861054054) (lf 6509830173) (lf 6509830173)) (node (lf 125907840344261) (lf 963882476886474828) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941707) (lf 990874390789013516) (lf 1941707) (lf 1941707)) (node (lf 3375425) (lf 140750643232836) (lf 3375425) (lf 3375425)))) (node (node (node (lf 335889) (lf 3416479) (lf 335889) (lf 335889)) (node (lf 11068532859376786292748) (lf 981886979388424236) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707854109071898083468) (lf 9371981935014948159574) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 990879888884105236) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 918829990555516974) (lf 3288604689) (lf 3288604689)) (node (lf 11363716797751741415444) (lf 8855364992568851546158) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1108003719927611542) (lf 124809334915092) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224719069) (lf 1153018271965249562) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 466969) (lf 125353251864660) (lf 466969) (lf 466969)) (node (lf 12685099188) (lf 8855355991966666555450) (lf 12685099188) (lf 12685099188)) (node (lf 9003056068993060733092) (lf 124807187726392) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211543) (lf 7674728330355460833316) (lf 3211543) (lf 3211543))) (node (node (lf 88253503491431971867082756) (lf 981880382318559260) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7896134315035445444742) (lf 9298194953222417596492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501029) (lf 846773496364531724) (lf 8389501029) (lf 8389501029)) (node (lf 3391821) (lf 140752253927494) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1646737) (lf 95666571690012) (lf 1646737) (lf 1646737)) (node (lf 105015240155303) (lf 125351037141036) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750412365) (lf 1080990361923141728) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859763) (lf 1153022669609173012) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 981883683739484212) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 8486484154289517969454) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558312547386998810) (lf 1022418280818081818) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1720444884832075838) (lf 140752253567002) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12550627475) (lf 1144031961552699397) (lf 12550627475) (lf 12550627475)) (node (lf 17114325179) (lf 8412679170193105797178) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243941) (lf 124809335308356) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178789) (lf 882808892869345328) (lf 3178789) (lf 3178789))) (node (node (lf 10847144907794660253702) (lf 1026933971449659420) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13490512069) (lf 1080977167783559246) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 990900779068473356) (lf 7584210991) (lf 7584210991)) (lf 3342681))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 119852807913500) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 9298239990318203011150) (lf 15638077641) (lf 15638077641)) (node (lf 8523735087) (lf 6124985643284297842702) (lf 8523735087) (lf 8523735087))) (node (node (lf 1006739467) (lf 112159112134684) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 117654187327532) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418129) (lf 9371981942711529554020) (lf 62127843418129) (lf 62127843418129)) (node (lf 958565) (lf 140750106034196) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 1135006071070359604) (lf 14161191059) (lf 14161191059)) (node (lf 12416606359) (lf 1035923578652721198) (lf 12416606359) (lf 12416606359)) (node (lf 14832853147) (lf 124809334964250) (lf 14832853147) (lf 14832853147)) (node (lf 17114783983) (lf 1153011675298037792) (lf 17114783983) (lf 17114783983))) (node (node (lf 18143888236565) (lf 119853210615815) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228325425) (lf 981886979791339578) (lf 4228325425) (lf 4228325425)) (node (lf 7584161893) (lf 140752723689542) (lf 7584161893) (lf 7584161893)) (node (lf 3326245) (lf 140750106263600) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335431) (lf 3359083) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 1144034160575987740) (lf 11879653541) (lf 11879653541)) (node (lf 14698537163) (lf 126450683084884) (lf 14698537163) (lf 14698537163)) (node (lf 13577312605488510992432) (lf 990883187016384526) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 42334217805837) (lf 126450682527751) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494582086001678942224) (lf 1144040757645852716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 124807187365900) (lf 1728595) (lf 1728595)) (node (lf 974935) (lf 7010483406417541988374) (lf 974935) (lf 974935))) (node (node (lf 810731505810817156) (lf 112159112200268) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989973884518550) (lf 927840485727911988) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 2089179) (lf 124807187562532) (lf 2089179) (lf 2089179)) (node (lf 3449251) (lf 1044938478381236256) (lf 3449251) (lf 3449251))) (node (node (lf 1269911) (lf 1035953267547095140) (lf 1269911) (lf 1269911)) (node (lf 8338874188302428700867) (lf 927853679867445324) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 892971) (lf 7010402336126691033100) (lf 892971) (lf 892971)) (node (lf 3391797) (lf 990896383974686776) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1613957) (lf 3539315) (lf 1613957) (lf 1613957)) (node (lf 11745452171) (lf 95663149137964) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 8855419057754612645974) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445818464107210014896) (lf 5903633724897170210836) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11745222795) (lf 8926265388) (lf 11745222795) (lf 11745222795)) (node (lf 1532083) (lf 918829987132964910) (lf 1532083) (lf 1532083)) (node (lf 12544308434414017740820) (lf 1022431474152505358) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007675) (lf 1153030366324899862) (lf 1007675) (lf 1007675))) (node (node (lf 1761431) (lf 1035941172919189582) (lf 1761431) (lf 1761431)) (node (lf 11585104749883086422042) (lf 1135006070466150452) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 57731139018789) (lf 103365905178672) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162383) (lf 6789194542823244169252) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 112155286667292) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878649892996) (lf 981896875395989580) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1958059) (lf 6493974566855176880140) (lf 1958059) (lf 1958059)) (node (lf 3547567) (lf 17181671612) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 26941189349391) (lf 112155823800364) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920481182758551566) (lf 1080983764853325914) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2023669) (lf 1153011674492731412) (lf 2023669) (lf 2023669))) (node (node (lf 11879456911) (lf 981880385338818606) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447573) (lf 1026916379263664174) (lf 103916265447573) (lf 103916265447573)) (node (lf 794711) (lf 1022407285433204758) (lf 794711) (lf 794711)) (node (lf 139104664395965) (lf 891816090647707674) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12416393365) (lf 139646903238740) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 8855364999165921312826) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 140752723574840) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162395) (lf 1153018272770555942) (lf 3162395) (lf 3162395))) (node (node (lf 125906229436579) (lf 102260219002908) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 113256140800078) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 1153022669072302092) (lf 7315497005) (lf 7315497005)) (lf 3457359)))) (node (node (node (node (lf 286731) (lf 3408225) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 131948912214044) (lf 3825541159) (lf 3825541159)) (node (lf 5167996995) (lf 1026938369496236116) (lf 5167996995) (lf 5167996995)) (node (lf 16175194319) (lf 6124994650483552600078) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033287691) (lf 5637373959) (lf 5033287691) (lf 5033287691)) (node (lf 8781505959783715618958) (lf 119853210615852) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901350691461164236816) (lf 9372026979807314968678) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389566549) (lf 990899680093700116) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013756563) (lf 963872583899070522) (lf 12013756563) (lf 12013756563)) (node (lf 12416508055) (lf 8855473078959908634670) (lf 12416508055) (lf 12416508055)) (node (lf 9224362949183415074970) (lf 1022408385615937568) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304359002353) (lf 7674638256163890004000) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1279039888305635348) (lf 1144034161046044762) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926021652528) (lf 1026922976333529146) (lf 175926021652528) (lf 175926021652528)) (node (lf 132506789404841) (lf 1044959922079203408) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260711) (lf 1153029268558086192) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 138546787385372) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 1035953265466703956) (lf 1679437) (lf 1679437)) (node (lf 141303419363537) (lf 990888684574605326) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 81000834017453136398098436) (lf 139646903238684) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1080961229026295952) (lf 7896017207143898185774) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107586627) (lf 124809334849548) (lf 6107586627) (lf 6107586627)) (node (lf 17114783975) (lf 1153011674626949142) (lf 17114783975) (lf 17114783975))) (node (node (lf 98966248267908) (lf 112159246516300) (lf 98966248267908) (lf 98966248267908)) (node (lf 466997) (lf 1135006070466052148) (lf 466997) (lf 466997)) (node (lf 2089167) (lf 1022431475628900388) (lf 2089167) (lf 2089167)) (node (lf 3178761) (lf 990896382364074016) (lf 3178761) (lf 3178761))) (node (node (lf 12819030159) (lf 1144039658604183652) (lf 12819030159) (lf 12819030159)) (node (lf 55531042086981) (lf 112156629172300) (lf 55531042086981) (lf 55531042086981)) (node (lf 811083) (lf 6051198665889813790732) (lf 811083) (lf 811083)) (node (lf 3391803) (lf 990906279579484216) (lf 3391803) (lf 3391803)))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 1135002771930857516) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 1035945568885276758) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445818463007429755056) (lf 5903651739295679725588) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1140973581) (lf 131950455947308) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 8855355985369596788782) (lf 12550824083) (lf 12550824083)) (node (lf 14430134471) (lf 1022401787740766228) (lf 14430134471) (lf 14430134471)) (node (lf 2056379) (lf 846764701210902554) (lf 2056379) (lf 2056379))) (node (node (lf 3825410071) (lf 117656670355540) (lf 3825410071) (lf 3825410071)) (node (lf 102816351084699) (lf 9371981916323250487348) (lf 102816351084699) (lf 102816351084699)) (node (lf 134705812644037) (lf 1022431476434206768) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326223) (lf 846777896021721124) (lf 3326223) (lf 3326223))) (node (node (lf 11476983971) (lf 119852807585820) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 1035940071327137868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1663147) (lf 1153009474932572172) (lf 1663147) (lf 1663147)) (node (lf 3342661) (lf 990906279982137406) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646727) (lf 3473791) (lf 1646727) (lf 1646727)) (node (lf 34637770743823) (lf 113255335444524) (lf 34637770743823) (lf 34637770743823)) (node (lf 16040730831) (lf 8855473103149164445786) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 7010555462912068419604) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 1080959577141149742) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025301) (lf 1144009971320127534) (lf 134702591025301) (lf 134702591025301)) (node (lf 696345) (lf 1022431474689376278) (lf 696345) (lf 696345)) (node (lf 9445872513900345000124) (lf 140750106083354) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 50029725442067) (lf 981902372551442439) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823216705583) (lf 1026922976333430842) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805324288167) (lf 124808529936464) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391773) (lf 1153025969352065062) (lf 3391773) (lf 3391773))) (node (node (lf 8412526037914533249156) (lf 981896874993221660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 8043744299713359953998) (lf 7047028807) (lf 7047028807)) (node (lf 16980484325) (lf 1044938477039058956) (lf 16980484325) (lf 16980484325)) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3375461) (lf 548899) (lf 548899)) (node (lf 7046766629) (lf 117654187327516) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 1144031961552699476) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 990876589946519566) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 119855827861532) (lf 13624254603) (lf 13624254603)) (node (lf 3288719405) (lf 125351037239340) (lf 3288719405) (lf 3288719405)) (node (lf 132505178579145) (lf 1022398488668962828) (lf 132505178579145) (lf 132505178579145)) (node (lf 7852433461) (lf 1153035863748902932) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004465171) (lf 1026922978548154426) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819161239) (lf 7896044232040197341236) (lf 12819161239) (lf 12819161239)) (node (lf 16913244378) (lf 1022425977802244128) (lf 16913244378) (lf 16913244378)) (node (lf 17249059056) (lf 846777895753285664) (lf 17249059056) (lf 17249059056))) (node (node (lf 10805797007) (lf 131950321729632) (lf 10805797007) (lf 10805797007)) (node (lf 1597507) (lf 1144016568389992506) (lf 1597507) (lf 1597507)) (node (lf 8855486620552901755048) (lf 127558584336488) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457325) (lf 1153035865627951152) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 3020251171) (lf 1144039658134208540) (lf 3020251171) (lf 3020251171)) (node (lf 12249124497688531386436) (lf 1080990361923141716) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057856721) (lf 936852086116188174) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 112159850864772) (lf 98964972404780) (lf 112159850864772) (lf 112159850864772)) (node (lf 1466419) (lf 7600896323561772761134) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1022399588314824718) (lf 14430134419) (lf 14430134419)) (node (lf 2023655) (lf 990893083158052886) (lf 2023655) (lf 2023655))) (node (node (lf 1252047977019793414) (lf 1135019265209892940) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12416622761) (lf 8486466143189543338036) (lf 12416622761) (lf 12416622761)) (node (lf 1859683) (lf 140752723410980) (lf 1859683) (lf 1859683)) (node (lf 3293449) (lf 1153029267484344352) (lf 3293449) (lf 3293449))) (node (node (lf 855771900466610318) (lf 1080990363332509798) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 97926681115943860034904068) (lf 1135019264605585484) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 109412288176133264657432618) (lf 1153002877862707212) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3522875) (lf 120959031279678) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 59926403915789) (lf 927843783054671916) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 9371972927815693402198) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007735) (lf 6493974571253223391252) (lf 1007735) (lf 1007735))) (node (node (lf 2214731789) (lf 810743599364210734) (lf 2214731789) (lf 2214731789)) (node (lf 11363716797751741530148) (lf 7896134300734210031662) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430036119) (lf 124807187431444) (lf 14430036119) (lf 14430036119)) (node (lf 208915598884980) (lf 990882088310046746) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 204821) (lf 8926265428) (lf 204821) (lf 204821)) (node (lf 9224218816401005428890) (lf 7896125300132025040954) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229124) (lf 140749300326448) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277077) (lf 140750106165284) (lf 3277077) (lf 3277077))) (node (node (lf 29140078338083) (lf 139646432804892) (lf 29140078338083) (lf 29140078338083)) (node (lf 127007486173379) (lf 8486529206778466173004) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389533805) (lf 990882087370522636) (lf 8389533805) (lf 8389533805)) (node (lf 3260743) (lf 1153030369411907652) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646725) (lf 8925839388) (lf 1646725) (lf 1646725)) (node (lf 97318524510375) (lf 117653516222508) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893165199) (lf 1035953265466703968) (lf 13893165199) (lf 13893165199)) (node (lf 2056419) (lf 1153018271562596372) (lf 2056419) (lf 2056419))) (node (node (lf 7674638256168252850316) (lf 918833288956182580) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 6936804533563976614036) (lf 9298122879135705120814) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1794139) (lf 1022405086678351898) (lf 1794139) (lf 1794139)) (node (lf 1720444884832141422) (lf 990900780007997466) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10404224881745549475850) (lf 1026938371710943318) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 17114325179) (lf 1144016568389894202) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 17181728956) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211553) (lf 8560118009296671146032) (lf 3211553) (lf 3211553))) (node (node (lf 10846892702916925472774) (lf 113255335444508) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 663625) (lf 9371909873022863589454) (lf 663625) (lf 663625)) (node (lf 7584211047) (lf 1153025967607234572) (lf 7584211047) (lf 7584211047)) (lf 3178841)))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 1135024762163740700) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 1080983764853276756) (lf 13758980291) (lf 13758980291)) (node (lf 1974385) (lf 7674566188674247294990) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 9060483100) (lf 13624369291) (lf 13624369291)) (node (lf 3288703017) (lf 139646433230892) (lf 3288703017) (lf 3288703017)) (node (lf 8855378520966094717072) (lf 1022407284762116108) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 138554908639412) (lf 7010456384819777716246) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 83417800140907063963435012) (lf 1135009369000722439) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989974287270054) (lf 918833286473154612) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14698602703) (lf 140752723378208) (lf 14698602703) (lf 14698602703)) (node (lf 3227907) (lf 882808891795603488) (lf 3227907) (lf 3227907))) (node (node (lf 1319063) (lf 138547391594592) (lf 1319063) (lf 1319063)) (node (lf 14161584323) (lf 9298239979323086733370) (lf 14161584323) (lf 14161584323)) (node (lf 909421) (lf 5903597691702104670220) (lf 909421) (lf 909421)) (node (lf 3457327) (lf 855787295641944120) (lf 3457327) (lf 3457327)))) (node (node (node (lf 565253) (lf 3391859) (lf 565253) (lf 565253)) (node (lf 3959775267) (lf 1135039055815114780) (lf 3959775267) (lf 3959775267)) (node (lf 114912724082829) (lf 1144046255204073556) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419314353) (lf 1153025967741452302) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 81605370723237347941498886) (lf 8926167084) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959840787) (lf 837765194645454894) (lf 3959840787) (lf 3959840787)) (node (lf 5704933445) (lf 1022413881966198798) (lf 5704933445) (lf 5704933445)) (node (lf 1693418338862825528) (lf 140750106050582) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1253527) (lf 113255335444487) (lf 1253527) (lf 1253527)) (node (lf 32439015923739) (lf 981883681256456244) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892579) (lf 140752723427366) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 990906277968871456) (lf 3244301) (lf 3244301))) (node (node (lf 6509830169) (lf 1144040758115811430) (lf 6509830169) (lf 6509830169)) (node (lf 918844288368394372) (lf 8412679180088710447180) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941675) (lf 1153003977374351372) (lf 1941675) (lf 1941675)) (node (lf 3408193) (lf 140750777450566) (lf 3408193) (lf 3408193)))) (node (node (node (lf 598033) (lf 3441021) (lf 598033) (lf 598033)) (node (lf 11068532857727317475340) (lf 102261024309292) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 9298239994716249522262) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 1153009475469443092) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 927837189676056622) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447603) (lf 9298086850338686091310) (lf 103916265447603) (lf 103916265447603)) (node (lf 6510272597) (lf 1044959918052671508) (lf 6510272597) (lf 6510272597)) (node (lf 141304224719037) (lf 846777895350632474) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10268893333) (lf 126452763508820) (lf 10268893333) (lf 10268893333)) (node (lf 138551150198964) (lf 927843783457488954) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074083391570215076) (lf 1022425979412856888) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227927) (lf 990906278237306916) (lf 3227927) (lf 3227927))) (node (node (lf 88255274378863047984037892) (lf 95663954444316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 9371981929517390020684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693645) (lf 990888684440387596) (lf 7315693645) (lf 7315693645)) (node (lf 3440973) (lf 1044956073788506192) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384601) (lf 98964972404764) (lf 1384601) (lf 1384601)) (node (lf 97318524477583) (lf 131948912214060) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434573) (lf 1144040757645852768) (lf 62127843434573) (lf 62127843434573)) (node (lf 1728691) (lf 855787293226024980) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 98964972765236) (lf 1812127763) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 8855419035764380090414) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765696388194831515674) (lf 103364428587034) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529086) (lf 1153049058291286042) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12550627467) (lf 1144031962022789206) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 8486466146488078221370) (lf 1564847) (lf 1564847)) (node (lf 7047274597) (lf 140752723673156) (lf 7047274597) (lf 7047274597)) (node (lf 3195173) (lf 891816092124102704) (lf 3195173) (lf 3195173))) (node (node (lf 15503532199) (lf 1035941170838618140) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 1135020364117311566) (lf 14027399367) (lf 14027399367)) (node (lf 8523735143) (lf 990906276626694156) (lf 8523735143) (lf 8523735143)) (lf 3359067))))) (node (node (node (node (node (lf 548869) (lf 3539291) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 6443139100) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747652) (lf 9372026966613175435342) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449731119) (lf 846758103335731214) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812045835) (lf 113258623778844) (lf 1812045835) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 1080981565829988396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192721) (lf 9372026978707803340900) (lf 62128917192721) (lf 62128917192721)) (node (lf 958549) (lf 7674701299961603538964) (lf 958549) (lf 958549))) (node (node (lf 10403111059) (lf 1144013270325116980) (lf 10403111059) (lf 10403111059)) (node (lf 12819308711) (lf 1080959575597514798) (lf 12819308711) (lf 12819308711)) (node (lf 14698569931) (lf 1044959918455324698) (lf 14698569931) (lf 14698569931)) (node (lf 17114783935) (lf 846768000148488224) (lf 17114783935) (lf 17114783935))) (node (node (lf 18143888236557) (lf 119855827910746) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228325409) (lf 8486484160886587736122) (lf 4228325409) (lf 4228325409)) (node (lf 7047258185) (lf 120960238510160) (lf 7047258185) (lf 7047258185)) (node (lf 3162407) (lf 990896383437815856) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3391851) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 125351037239324) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 131948912312404) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510795824) (lf 1153012773601722382) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 80999653353768227677749252) (lf 126452897726492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030849681) (lf 1135039055815114796) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839167571) (lf 1022424876948422668) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 990879889018322966) (lf 8523800679) (lf 8523800679))) (node (node (lf 83572884127876) (lf 112155823800327) (lf 83572884127876) (lf 83572884127876)) (node (lf 1515577) (lf 963869282075836468) (lf 1515577) (lf 1515577)) (node (lf 17114521807) (lf 1022424878559035428) (lf 17114521807) (lf 17114521807)) (node (lf 3514795) (lf 140750106132512) (lf 3514795) (lf 3514795))) (node (node (lf 12819062927) (lf 1080989263820882020) (lf 12819062927) (lf 12819062927)) (node (lf 1613893) (lf 9371873843126332932172) (lf 1613893) (lf 1613893)) (node (lf 909411) (lf 7674485122781442850828) (lf 909411) (lf 909411)) (node (lf 3424565) (lf 1153025970560024632) (lf 3424565) (lf 3424565)))) (node (node (node (lf 122887) (lf 3252619) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 963865983540641836) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 9298140915524447191126) (lf 121510062301325) (lf 121510062301325)) (node (lf 8892402629997261095088) (lf 846759203250028564) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13892968591) (lf 125353251864620) (lf 13892968591) (lf 13892968591)) (node (lf 1466531) (lf 7896125293534955274286) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 124809334865934) (lf 1761367) (lf 1761367)) (node (lf 2072827) (lf 1153035863883120662) (lf 2072827) (lf 2072827))) (node (node (lf 1253401) (lf 1080977169192976462) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 1144013269855109172) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076773038304280644) (lf 138001327194160) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211535) (lf 846773497975144484) (lf 3211535) (lf 3211535))) (node (node (lf 11208532131) (lf 113254932512796) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 8486484170782192386124) (lf 1630279) (lf 1630279)) (node (lf 1859787) (lf 846764700271378444) (lf 1859787) (lf 1859787)) (node (lf 3178821) (lf 140753059151976) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1187975) (lf 3383707) (lf 1187975) (lf 1187975)) (node (lf 34637904994343) (lf 963882476215304236) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448523) (lf 1135026961187078234) (lf 14027448523) (lf 14027448523)) (node (lf 2056437) (lf 846767999343181844) (lf 2056437) (lf 2056437))) (node (node (lf 14026940559) (lf 1026916381478387758) (lf 14026940559) (lf 14026940559)) (node (lf 134702859493557) (lf 1035923578652622894) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510256201) (lf 1022408384944848918) (lf 6510256201) (lf 6510256201)) (node (lf 139104127525053) (lf 936852086921494554) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12416458905) (lf 139647037456468) (lf 12416458905) (lf 12416458905)) (node (lf 4228341807) (lf 963872580610719802) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563297027211302) (lf 124807321976894) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195163) (lf 936852087726800934) (lf 3195163) (lf 3195163))) (node (node (lf 125906229469349) (lf 102261024309276) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528773) (lf 1026933971449708622) (lf 4899528773) (lf 4899528773)) (node (lf 16175177957) (lf 855787292689154060) (lf 16175177957) (lf 16175177957)) (lf 3490127)))) (node (node (node (node (lf 548875) (lf 3473761) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 138546787287068) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 1035945568885194836) (lf 6107537483) (lf 6107537483)) (node (lf 16175194287) (lf 7305586271203111387150) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722763) (lf 9060384796) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 1035947767908483116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178595533) (lf 9372081023002843512934) (lf 132505178595533) (lf 132505178595533)) (node (lf 8389566517) (lf 1153029266679037972) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 102263507648570) (lf 14161240211) (lf 14161240211)) (node (lf 16577405095) (lf 9298239972726016966702) (lf 16577405095) (lf 16577405095)) (node (lf 139103053766861) (lf 1022413883174158368) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304291885296) (lf 990888685782564896) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1279039888305635340) (lf 125353251864672) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926021652512) (lf 1035930175722487866) (lf 175926021652512) (lf 175926021652512)) (node (lf 132506789388489) (lf 140751447810128) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309863) (lf 990900781484392496) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 139646433230876) (lf 15637881001) (lf 15637881001)) (node (lf 44535388921869) (lf 1080989262411497556) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303419363505) (lf 1153018271159943182) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 79174300680324) (lf 139647037456412) (lf 79174300680324) (lf 79174300680324)) (node (lf 131953275027600) (lf 810743596881182766) (lf 131953275027600) (lf 131953275027600)) (node (lf 6107586579) (lf 1044959917515800588) (lf 6107586579) (lf 6107586579)) (node (lf 17114783959) (lf 846773497035620374) (lf 17114783959) (lf 17114783959))) (node (node (lf 1237015) (lf 1026932874152804428) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 1144013269855010868) (lf 3825639465) (lf 3825639465)) (node (lf 139652608213198) (lf 936838890701586468) (lf 139652608213198) (lf 139652608213198)) (node (lf 3211529) (lf 8560145022098342395936) (lf 3211529) (lf 3211529))) (node (node (lf 1237135) (lf 1144039658134208519) (lf 1237135) (lf 1237135)) (node (lf 97926090784102505085681668) (lf 1026932871938080844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811051) (lf 6493920523659648335884) (lf 811051) (lf 811051)) (node (lf 3440955) (lf 1153035866164822072) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1171591) (lf 3449251) (lf 1171591) (lf 1171591)) (node (lf 26941055131661) (lf 1144009971319816236) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960629901) (lf 1080981565830070358) (lf 130306960629901) (lf 130306960629901)) (node (lf 974965) (lf 846761402273316884) (lf 974965) (lf 974965))) (node (node (lf 2214731791) (lf 138547391594540) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 9298077843139431333934) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 1022405086275698708) (lf 14430134423) (lf 14430134423)) (node (lf 2072701) (lf 990879889286758426) (lf 2072701) (lf 2072701))) (node (node (lf 204823) (lf 117653516222471) (lf 204823) (lf 204823)) (node (lf 9224227824150620029098) (lf 9372080995515052818484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134705812644005) (lf 120958091026480) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178773) (lf 990893084097576996) (lf 3178773) (lf 3178773))) (node (node (lf 12013854883) (lf 6442811420) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 1080976068271931468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444023323630321834) (lf 6493992581253686394892) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3162439) (lf 1153035866567475262) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1187973) (lf 3506559) (lf 1187973) (lf 1187973)) (node (lf 34637770711055) (lf 963883575726948396) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448463) (lf 9298239996915272777818) (lf 14027448463) (lf 14027448463)) (node (lf 2023651) (lf 7231916391796985692180) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 1135002772535476270) (lf 11879587985) (lf 11879587985)) (node (lf 103915996881045) (lf 8043744282121173909550) (lf 103915996881045) (lf 103915996881045)) (node (lf 794697) (lf 124809334931478) (lf 794697) (lf 794697)) (node (lf 9445872513899808129212) (lf 990896381961420826) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 50029725442059) (lf 981902375571374166) (lf 50029725442059) (lf 50029725442059)) (node (lf 1432213954964701230) (lf 1035930175722389562) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 128108608413863) (lf 14765490275) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490077) (lf 846777896827027504) (lf 3490077) (lf 3490077))) (node (node (lf 1026919682161262724) (lf 112156629106716) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436416069) (lf 963883576398102606) (lf 5436416069) (lf 5436416069)) (node (lf 15906676941) (lf 140750105968652) (lf 15906676941) (lf 15906676941)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 1026938369496236060) (lf 3825606697) (lf 3825606697)) (node (lf 5302214667) (lf 119853210615892) (lf 5302214667) (lf 5302214667)) (node (lf 17114718415) (lf 6125039686479826386958) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403045515) (lf 6442680325) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688749) (lf 126450683084844) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579089) (lf 1022399588180606988) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980549861) (lf 140752253517844) (lf 16980549861) (lf 16980549861))) (node (node (lf 46732801122323) (lf 1080966174076698682) (lf 46732801122323) (lf 46732801122323)) (node (lf 16577454247) (lf 837768493180338228) (lf 16577454247) (lf 16577454247)) (node (lf 138553297944780) (lf 1022431475360464928) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249042672) (lf 990893083829141536) (lf 17249042672) (lf 17249042672))) (node (node (lf 1319067) (lf 131948912312327) (lf 1319067) (lf 1319067)) (node (lf 4765294659) (lf 9371972912422530613306) (lf 4765294659) (lf 4765294659)) (node (lf 1049465172316979368) (lf 17181671523) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3506477) (lf 1044956071641022512) (lf 3506477) (lf 3506477)))) (node (node (node (lf 106501) (lf 3482023) (lf 106501) (lf 106501)) (node (lf 3959791659) (lf 1080990361923141660) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386380) (lf 1135033558256894036) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303419347153) (lf 140750105985038) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1171471) (lf 102263507337260) (lf 1171471) (lf 1171471)) (node (lf 3959857203) (lf 837765193840148526) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 1022405085873045518) (lf 14698569923) (lf 14698569923)) (node (lf 2023639) (lf 1153022669743390742) (lf 2023639) (lf 2023639))) (node (node (lf 1252047976952643590) (lf 1135019265344110668) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12416622745) (lf 8855401024664405458996) (lf 12416622745) (lf 12416622745)) (node (lf 827491) (lf 1022425978204897318) (lf 827491) (lf 827491)) (node (lf 3326217) (lf 7674737335355692335136) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 1080990361923141639) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 1144026463994544204) (lf 125907571876035) (lf 125907571876035)) (node (lf 1958125) (lf 846759202713157644) (lf 1958125) (lf 1958125)) (node (lf 3277119) (lf 140750240579646) (lf 3277119) (lf 3277119)))) (node (node (node (lf 139271) (lf 3375485) (lf 139271) (lf 139271)) (node (lf 11068262641749675245580) (lf 102260219002924) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132620) (lf 8855473100950141190230) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 6789122476433113088020) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 837765197128482862) (lf 3288473613) (lf 3288473613)) (node (lf 11363716797751741530132) (lf 8043708253324154880046) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16577650839) (lf 1022425976996937748) (lf 16577650839) (lf 16577650839)) (node (lf 208915598884972) (lf 846773497304055834) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 3825475609) (lf 6443139079) (lf 3825475609) (lf 3825475609)) (node (lf 9224227823600260169882) (lf 8043699252721969889338) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041039229092) (lf 140752723509296) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326229) (lf 7674701308757696561188) (lf 3326229) (lf 3326229))) (node (node (lf 55528894308389) (lf 95663149137948) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 8855464088253328293964) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194637) (lf 846767998806310924) (lf 7584194637) (lf 7584194637)) (node (lf 3342663) (lf 8560226106682844512324) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253521) (lf 9060057116) (lf 1253521) (lf 1253521)) (node (lf 105015240155307) (lf 119852807913516) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781587041621250719886) (lf 1080989262411497568) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056371) (lf 846777894947979284) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 98964972666932) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 9371909855430677545006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558312547387064394) (lf 1022407285701640218) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 14093884496544902529086) (lf 990906277566218266) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10404368996933625331722) (lf 1035945570965700694) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12819325103) (lf 8043744288718243676218) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 17181925564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244321) (lf 1153022671488221232) (lf 3244321) (lf 3244321))) (node (node (lf 88859811084653856798556166) (lf 963883575726948380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 981897974907617358) (lf 7047094345) (lf 7047094345)) (node (lf 8523751535) (lf 990899679556829196) (lf 8523751535) (lf 8523751535)) (lf 3227993)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 1144031961552699420) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 1135026961187029076) (lf 14698520779) (lf 14698520779)) (node (lf 62129856913489) (lf 990879888481452046) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7453250302387237781643) (lf 125353251864604) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 1080989262411497516) (lf 7583703085) (lf 7583703085)) (node (lf 1080978823360118928) (lf 1022408384273760268) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023543) (lf 990876590483390486) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 1144016568860000314) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107989974287270038) (lf 8412634130898297126964) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 17114554583) (lf 1022408385884373028) (lf 17114554583) (lf 17114554583)) (node (lf 3252619) (lf 891816091050360864) (lf 3252619) (lf 3252619))) (node (node (lf 1319055) (lf 138546787385351) (lf 1319055) (lf 1319055)) (node (lf 13624729795) (lf 9372026955618059157562) (lf 13624729795) (lf 13624729795)) (node (lf 893027) (lf 6124958620587021942796) (lf 893027) (lf 893027)) (node (lf 3244337) (lf 936852088934760504) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155205) (lf 3424627) (lf 1155205) (lf 1155205)) (node (lf 3959775243) (lf 1144046255204073500) (lf 3959775243) (lf 3959775243)) (node (lf 112713566560397) (lf 1144052852273938516) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789224625) (lf 1153029266276384782) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9961593105863934074886) (lf 5637505031) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1482931) (lf 8855274920576303972398) (lf 1482931) (lf 1482931)) (node (lf 5704933397) (lf 1022418280012775438) (lf 5704933397) (lf 5704933397)) (node (lf 1024123) (lf 990896381692985366) (lf 1024123) (lf 1024123))) (node (node (lf 14429659287) (lf 963883578881130574) (lf 14429659287) (lf 14429659287)) (node (lf 11585104751532957909034) (lf 1026919677798645812) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859779) (lf 1022418282294476848) (lf 1859779) (lf 1859779)) (node (lf 3260685) (lf 1153035864554209312) (lf 3260685) (lf 3260685))) (node (node (lf 6509830161) (lf 1135039056419192944) (lf 6509830161) (lf 6509830161)) (node (lf 8412634141899923931268) (lf 8486466156383682871372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958115) (lf 846761401736445964) (lf 1958115) (lf 1958115)) (node (lf 3440961) (lf 120960239239248) (lf 3440961) (lf 3440961)))) (node (node (node (lf 335897) (lf 3473789) (lf 335897) (lf 335897)) (node (lf 11068532859376786243596) (lf 1080966172666970156) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535523106831) (lf 9372026971011221946454) (lf 44535523106831) (lf 44535523106831)) (node (lf 811059) (lf 6493992585651732906004) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 95666437783598) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 963865983540953134) (lf 101716973740197) (lf 101716973740197)) (node (lf 712789) (lf 140752723279892) (lf 712789) (lf 712789)) (node (lf 141304224653501) (lf 990893083426488346) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805780631) (lf 126450682986503) (lf 10805780631) (lf 10805780631)) (node (lf 138551150198964) (lf 7896134307331279798330) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892455) (lf 1022431476971077688) (lf 1892455) (lf 1892455)) (node (lf 3277079) (lf 140752253648932) (lf 3277079) (lf 3277079))) (node (node (lf 88255274414891845003001860) (lf 1144009971319816220) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 9372026965513663807564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693613) (lf 1153018271025725452) (lf 7315693613) (lf 7315693613)) (node (lf 3457357) (lf 140752254009424) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646745) (lf 98965106622492) (lf 1646745) (lf 1646745)) (node (lf 105015240155279) (lf 138546787287084) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412361) (lf 1135039055815114848) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056518695862450) (lf 936852086518841364) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 1026919680013271092) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 9298140893534214635566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765696388194831515674) (lf 124807187480602) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249067255) (lf 846766900636844064) (lf 17249067255) (lf 17249067255))) (node (node (lf 14698373275) (lf 1144031962157006934) (lf 14698373275) (lf 14698373275)) (node (lf 17114325167) (lf 8855401027962940342330) (lf 17114325167) (lf 17114325167)) (node (lf 7584161895) (lf 1022431477910601798) (lf 7584161895) (lf 7584161895)) (node (lf 3227941) (lf 936852088397889584) (lf 3227941) (lf 3227941))) (node (node (lf 11745419427) (lf 1080977167783411740) (lf 11745419427) (lf 11745419427)) (node (lf 15638012103) (lf 1144027563506270286) (lf 15638012103) (lf 15638012103)) (node (lf 7449927759) (lf 1153035863212032012) (lf 7449927759) (lf 7449927759)) (lf 3391835))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 2751782949) (lf 125351037141020) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 981902372551442516) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 7010429358823966933006) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 113258757996572) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959783715651750) (lf 1135024762163740716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553310987325458780586000) (lf 9372081021903331885156) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958517) (lf 990896381558767636) (lf 958517) (lf 958517))) (node (node (lf 12013723795) (lf 918836587491065914) (lf 12013723795) (lf 12013723795)) (node (lf 12819308695) (lf 1135002771931267118) (lf 12819308695) (lf 12819308695)) (node (lf 14698569883) (lf 140752723329050) (lf 14698569883) (lf 14698569883)) (node (lf 17114718399) (lf 7010510433512864399392) (lf 17114718399) (lf 17114718399))) (node (node (lf 15944730714125) (lf 1035947769988956250) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228259873) (lf 8855419042361449857082) (lf 4228259873) (lf 4228259873)) (node (lf 7047258153) (lf 124809335406672) (lf 7047258153) (lf 7047258153)) (node (lf 3211559) (lf 1153025970023153712) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3457387) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 126450683084828) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 138546787385428) (lf 14698504387) (lf 14698504387)) (node (lf 13577312604388730732592) (lf 846773496498749454) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 81000833945388945089052676) (lf 131950321729564) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318457376912) (lf 1144046255204073516) (lf 97318457376912) (lf 97318457376912)) (node (lf 6107603027) (lf 1022425976460066828) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 1153009475603660822) (lf 8523800663) (lf 8523800663))) (node (node (lf 810731505810817156) (lf 963882479503720524) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639465) (lf 981883680853753908) (lf 3825639465) (lf 3825639465)) (node (lf 1761487) (lf 1022425978070679588) (lf 1761487) (lf 1761487)) (node (lf 3547567) (lf 7305766425083811184672) (lf 3547567) (lf 3547567))) (node (node (lf 1269903) (lf 1135032459349426276) (lf 1269903) (lf 1269903)) (node (lf 55531042021443) (lf 963882476215369804) (lf 55531042021443) (lf 55531042021443)) (node (lf 909387) (lf 990869992742436876) (lf 909387) (lf 909387)) (node (lf 3473717) (lf 990899682509619256) (lf 3473717) (lf 3473717)))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 981880382318559276) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 9371927891819419615318) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818464107209818288) (lf 990874391325884436) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7600842263877932630150) (lf 126452763508780) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466515) (lf 8043699246124900122670) (lf 1466515) (lf 1466515)) (node (lf 5839052823) (lf 1044959917650018318) (lf 5839052823) (lf 5839052823)) (node (lf 2089211) (lf 140752253534230) (lf 2089211) (lf 2089211))) (node (node (lf 1677910037) (lf 1135020364721520718) (lf 1677910037) (lf 1677910037)) (node (lf 103916399648923) (lf 9371972909123995729972) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076773038304280612) (lf 1022424879364341808) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244303) (lf 990888686051000356) (lf 3244303) (lf 3244303))) (node (node (lf 11476967587) (lf 5637505052) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 9371927886321861476428) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859755) (lf 7674566187574735667212) (lf 1859755) (lf 1859755)) (node (lf 3195205) (lf 990900782423916606) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1253511) (lf 3408255) (lf 1253511) (lf 1253511)) (node (lf 26941189316623) (lf 112156629106732) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448519) (lf 1144034160576036954) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 7010510426915794632724) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 1035923580733145134) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 1080959575597416494) (lf 101716973625493) (lf 101716973625493)) (node (lf 794709) (lf 1022413882503069718) (lf 794709) (lf 794709)) (node (lf 9445872513900345131228) (lf 120958896783386) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269787) (lf 981902372551442437) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 981886979388637242) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777063) (lf 138001461510206) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244315) (lf 140750106181670) (lf 3244315) (lf 3244315))) (node (node (lf 810740302977712260) (lf 927853678659469340) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416071) (lf 1135020364117213262) (lf 5436416071) (lf 5436416071)) (node (lf 16980517101) (lf 936852085981970444) (lf 16980517101) (lf 16980517101)) (lf 3178833)))) (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 139646433132572) (lf 3288670245) (lf 3288670245)) (node (lf 5167996939) (lf 1080981565829988436) (lf 5167996939) (lf 5167996939)) (node (lf 17114718439) (lf 1153003977508569102) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403029131) (lf 117656804573212) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 1080983764853276716) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 9372081028500401651824) (lf 132505178595529) (lf 132505178595529)) (node (lf 7852564565) (lf 990900779605344276) (lf 7852564565) (lf 7852564565))) (node (node (lf 7748434236364146507923) (lf 102261024309255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577405079) (lf 9372026949020989390894) (lf 16577405079) (lf 16577405079)) (node (lf 138553297944780) (lf 1022418281220735008) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249059068) (lf 8560081971703559094304) (lf 17249059068) (lf 17249059068))) (node (node (lf 1279038238836817932) (lf 126452763508832) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926021586976) (lf 1080966172667281466) (lf 175926021586976) (lf 175926021586976)) (node (lf 1080992019110461640) (lf 140752723771472) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375405) (lf 1153030368069730352) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597603) (lf 3408241) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1035953265466703900) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1135032458745249876) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507191877809) (lf 990893082621181966) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 918813498284261508) (lf 95666437472300) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1080961229026295952) (lf 9371756733043346669614) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698602707) (lf 140752723214348) (lf 14698602707) (lf 14698602707)) (node (lf 2089207) (lf 990888685111476246) (lf 2089207) (lf 2089207))) (node (node (lf 1252013892092182534) (lf 1035940073407561804) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 466985) (lf 8043744285419708792884) (lf 466985) (lf 466985)) (node (lf 6510223393) (lf 124809335046180) (lf 6510223393) (lf 6510223393)) (node (lf 3227913) (lf 1153025968949411872) (lf 3227913) (lf 3227913))) (node (node (lf 1564823) (lf 1144039658738401380) (lf 1564823) (lf 1564823)) (node (lf 97926681079912863791333380) (lf 1035940071327039564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1007659) (lf 846758103201513484) (lf 1007659) (lf 1007659)) (node (lf 3473723) (lf 140752253812792) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 98961684070444) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 1135024762163822678) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958547) (lf 990876590349172756) (lf 958547) (lf 958547))) (node (node (lf 3288473615) (lf 138547525812268) (lf 3288473615) (lf 3288473615)) (node (lf 29140480991253) (lf 9371864819434403758126) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 1022407285298987028) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065756268) (lf 1153009475872096282) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214797333) (lf 119855693643860) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029082) (lf 7600977394952135344186) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108474179749) (lf 124809335144496) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195157) (lf 1153022670682914852) (lf 3195157) (lf 3195157))) (node (node (lf 8338730055520019054755) (lf 131948911886364) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 1135019264605683788) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 846766899294666764) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 140752253861950) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1253509) (lf 3539327) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 981897974504865836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893198023) (lf 9372026973210245202010) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 7674638249566820237332) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 1144009971790233646) (lf 14027071633) (lf 14027071633)) (node (lf 134702859460773) (lf 963865984212058158) (lf 134702859460773) (lf 134702859460773)) (node (lf 794649) (lf 1044959918186889238) (lf 794649) (lf 794649)) (node (lf 9335178535360133824700) (lf 1153025968546758682) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 50031738724379) (lf 117656670437462) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 1080966172667183162) (lf 12819325103) (lf 12819325103)) (node (lf 135805189808295) (lf 15235514556) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522845) (lf 7674674293757002055728) (lf 3522845) (lf 3522845))) (node (node (lf 1026919682362613892) (lf 1080976068271767580) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 598085) (lf 8855401038958056620110) (lf 598085) (lf 598085)) (node (lf 16980484301) (lf 7674701295563557027852) (lf 16980484301) (lf 16980484301)) (lf 3490133)))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 1035945568885194780) (lf 7046832169) (lf 7046832169)) (node (lf 6107521091) (lf 1026940568519524436) (lf 6107521091) (lf 6107521091)) (node (lf 17114718383) (lf 6493974567954688507918) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476787339) (lf 8926265372) (lf 11476787339) (lf 11476787339)) (node (lf 3288719377) (lf 131948912312364) (lf 3288719377) (lf 3288719377)) (node (lf 1080978823360118984) (lf 1022401787203895308) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16980549813) (lf 1153049057888632852) (lf 16980549813) (lf 16980549813))) (node (node (lf 46731190542357) (lf 1135009369000722437) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577257623) (lf 918833285667848244) (lf 16577257623) (lf 16577257623)) (node (lf 138553297944780) (lf 124809335013408) (lf 138553297944780) (lf 138553297944780)) (node (lf 3162371) (lf 1153022670414479392) (lf 3162371) (lf 3162371))) (node (node (lf 10805764239) (lf 131950455947360) (lf 10805764239) (lf 10805764239)) (node (lf 5033730115) (lf 8855473085556978401338) (lf 5033730115) (lf 5033730115)) (node (lf 1080992019110232232) (lf 17181728988) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3522861) (lf 140752253747248) (lf 3522861) (lf 3522861)))) (node (node (node (lf 172037) (lf 3506545) (lf 172037) (lf 172037)) (node (lf 3020251147) (lf 1135033558256893980) (lf 3020251147) (lf 3020251147)) (node (lf 12249124496039062568972) (lf 1144040757645852756) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419347121) (lf 7674701296663068655630) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9961448974183116652550) (lf 112159112134700) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3557187619) (lf 7896044228741662457902) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 1022407284896333838) (lf 14698569875) (lf 14698569875)) (node (lf 974905) (lf 936852086653059094) (lf 974905) (lf 974905))) (node (node (lf 10268893331) (lf 1144026464464650316) (lf 10268893331) (lf 10268893331)) (node (lf 101716906541208) (lf 9298122882434240004148) (lf 101716906541208) (lf 101716906541208)) (node (lf 843875) (lf 124809335062566) (lf 843875) (lf 843875)) (node (lf 3178765) (lf 990900780410650656) (lf 3178765) (lf 3178765))) (node (node (lf 53328528777233) (lf 1080990363466727526) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840311491) (lf 8043744298613848326220) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941731) (lf 7010438364923710062604) (lf 1941731) (lf 1941731)) (node (lf 3350935) (lf 120959433932868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 204817) (lf 3391869) (lf 204817) (lf 204817)) (node (lf 11068532859376786292772) (lf 963872580610506796) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854107422429315212) (lf 9298194958719975735382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 846764700808249364) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 918829990421299246) (lf 5435957261) (lf 5435957261)) (node (lf 11363716796102272647188) (lf 927837187193028654) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804116066455) (lf 1022431474555158548) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065756268) (lf 990888685379911706) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 270361) (lf 9060483156) (lf 270361) (lf 270361)) (node (lf 139100906021045) (lf 918836585008037946) (lf 139100906021045) (lf 139100906021045)) (node (lf 8707908163813707907236) (lf 140754334122032) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162391) (lf 1153025969217847332) (lf 3162391) (lf 3162391))) (node (node (lf 55528894341157) (lf 963865983540641820) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 9371972922318135263308) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194605) (lf 7010510422517748121612) (lf 7584194605) (lf 7584194605)) (node (lf 3375437) (lf 140752253911108) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1384593) (lf 95666437472284) (lf 1384593) (lf 1384593)) (node (lf 97318524510351) (lf 6443139116) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 1144039658134208608) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 990893083023835156) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 963869285229969460) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 981880382721572910) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558312547387064346) (lf 1022413882771505178) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1720444884832141374) (lf 1153035864151556122) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10404369013426299748362) (lf 1135024762768031830) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 140200551866543) (lf 963872581281824826) (lf 140200551866543) (lf 140200551866543)) (node (lf 1908841) (lf 1044959920871243838) (lf 1908841) (lf 1908841)) (node (lf 3277089) (lf 855787295105073200) (lf 3277089) (lf 3277089))) (node (node (lf 10847144904496058220550) (lf 113256140750876) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 860233) (lf 1035941170838765646) (lf 860233) (lf 860233)) (node (lf 7584211023) (lf 1153029266142167052) (lf 7584211023) (lf 7584211023)) (lf 3277145)))) (node (node (node (node (lf 1138823) (lf 3424615) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 119853210615836) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 1144034160575987796) (lf 13758980235) (lf 13758980235)) (node (lf 62129454063665) (lf 1153009475066789902) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 125353386082332) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 1144039658134208556) (lf 7583703081) (lf 7583703081)) (node (lf 1080978823360086160) (lf 1022413881831981068) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1040503) (lf 6789122477532624715798) (lf 1040503) (lf 1040503))) (node (node (lf 83418980840614172431630340) (lf 927853682350473292) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107986675349635222) (lf 927840484922605620) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1794263) (lf 1022413883442593828) (lf 1794263) (lf 1794263)) (node (lf 3293443) (lf 936852087324147744) (lf 3293443) (lf 3293443))) (node (node (lf 1564833) (lf 139646903238752) (lf 1564833) (lf 1564833)) (node (lf 14161600707) (lf 927853679062138956) (lf 14161600707) (lf 14161600707)) (node (lf 1007725) (lf 6493893502061884063756) (lf 1007725) (lf 1007725)) (node (lf 3309873) (lf 120958897029176) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1220741) (lf 3473779) (lf 1220741) (lf 1220741)) (node (lf 11745452195) (lf 1144052852273938460) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849485) (lf 981902372954128470) (lf 121509793849485) (lf 121509793849485)) (node (lf 141303419117745) (lf 990906276760911886) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9961593105863866925062) (lf 117656670355500) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12550840499) (lf 9297996778346138517550) (lf 12550840499) (lf 12550840499)) (node (lf 5704818709) (lf 1022424877082640398) (lf 5704818709) (lf 5704818709)) (node (lf 1040507) (lf 1153025968278323222) (lf 1040507) (lf 1040507))) (node (node (lf 1237139) (lf 113258623926350) (lf 1237139) (lf 1237139)) (node (lf 11585104751532957909018) (lf 1035926877187604532) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859747) (lf 103365904982064) (lf 1859747) (lf 1859747)) (node (lf 3293453) (lf 1044956070567280672) (lf 3293453) (lf 3293453))) (node (node (lf 10625756950164750401552) (lf 1144046255673950320) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1026930679425286276) (lf 8855401037858544992332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056431) (lf 990876589812301836) (lf 2056431) (lf 2056431)) (node (lf 3473729) (lf 140751448539216) (lf 3473729) (lf 3473729)))) (node (node (node (lf 598057) (lf 3506557) (lf 598057) (lf 598057)) (node (lf 1433647) (lf 1135009369000722476) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 1026940568519573594) (lf 61028197523471) (lf 61028197523471)) (node (lf 679987) (lf 846766899831537684) (lf 679987) (lf 679987))) (node (node (lf 9731956877) (lf 963865986695086126) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995733) (lf 981880382318870574) (lf 103915996995733) (lf 103915996995733)) (node (lf 5839167513) (lf 1022401787874983958) (lf 5839167513) (lf 5839167513)) (node (lf 141304224522429) (lf 1153022670011826202) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12416393367) (lf 131950321729620) (lf 12416393367) (lf 12416393367)) (node (lf 16912982202) (lf 927843784262795322) (lf 16912982202) (lf 16912982202)) (node (lf 57731273252903) (lf 124809335210040) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293463) (lf 846773498109362214) (lf 3293463) (lf 3293463))) (node (node (lf 88255274414894044227608580) (lf 98961684070428) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466157489772093574) (lf 963883575726997582) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389501005) (lf 846777894411108364) (lf 8389501005) (lf 8389501005)) (node (lf 3490125) (lf 140753059414120) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1646761) (lf 102263507337244) (lf 1646761) (lf 1646761)) (node (lf 131404458762415) (lf 139646433132588) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192783) (lf 1144046255204073568) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 120958896734228) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 1035926879268028468) (lf 10403094675) (lf 10403094675)) (node (lf 12819308723) (lf 9371927869829187059758) (lf 12819308723) (lf 12819308723)) (node (lf 14832853203) (lf 1022425977399590938) (lf 14832853203) (lf 14832853203)) (node (lf 17249067247) (lf 7231862355198526914592) (lf 17249067247) (lf 17249067247))) (node (node (lf 120409073868939) (lf 119853210615813) (lf 120409073868939) (lf 120409073868939)) (node (lf 2089151) (lf 9298122885732774887482) (lf 2089151) (lf 2089151)) (node (lf 7047274569) (lf 124809335324742) (lf 7047274569) (lf 7047274569)) (node (lf 3260709) (lf 120958896963632) (lf 3260709) (lf 3260709))) (node (node (lf 15503515811) (lf 1144027563506122780) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 9371972923417646891086) (lf 14027399365) (lf 14027399365)) (node (lf 7449927727) (lf 140752253452300) (lf 7449927727) (lf 7449927727)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p34261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcda874c0a3075610da873c4d30645439643287b8a1c70a4c1c75099880202027f6c6cb1fd20d4c7f682c905964262870c5e70e251d8e4288762a1bf1cc40304fe98d96172c12282471fd143762b68594a1b717a432050d98e521bca86bc18504b143562fa86f2a1a718343234827904e16ca390c72110ad417e23d86248ffb0b0c83647298d82218c43387290e4221543fe905f0b421b52851c241214543460b390b8a19f09042e650cda12e1732865c80f10be200c84550c990ca1fea845c6c109f213dc2d3908aa18f1afc37c417f8d96091c0bf8352a18b202c29850c387ae3f92860c6010df142fe1c78c6b90ae21643dd480f8d7a218c43387290e4221543fe8c6a8e4b1c9440750138d96404a85ec24702f642ee1b89086a1731b2c1618371069d401e3659006a16f0da480450b18bc242c437942ad84560a9a154c2ad00ee0aa285ac6b502860c8a212c6b506451086212842100611b3e35f86cf20d642ce35f86a50bf61bd22b2c5370ac942c683586d4a15f1c2c38450ad86ee1c22855c37d0e1142a6110821b0aa9429e29d853f0405208e39488230b6542962d9885510ca208a401c7251005428e161908f82ce1b2c84750a18bbe1afc84e86cf213f215439487fb10c640b284ec4130c021afc326864f0de6127427a509b90b21ff284cc429084e00c2830c6cb0586418284bc41f083600c284ac6f3093b12743fe509381360e840868030a1230a74311508f86ea0d52846c81f10d1422e32b86f2a11314f429f8030a10f1b2c1618354a10b1a9c37947dd906a1f72841c5d708f610240518434a103188c83fc85710b220ba83ecffb105941ee2fa90798d7e1bd283bc29d0c4941d629c86950bd61552839cf2f1d1206246f95071818a41be1208375051141b635a8143063941ae82a8862a0a71afc829481f909a207a834c23904dd419e118829504dd209641285b2a0cb0f1c2b2505384620da414986fb20a609ba831c5b3100220d4413506186e20d327f8cff10df5417e36084f50c9e1b4a82ec5bd0b6a4172379c6bf0de5417634a8554a0b713d421a87d78fae1fea82cc8630faf21943eb50578ff6415643288548f3720d43cd50538f3620d4435473190561cc2828c2c70cfa042418e504f87320f6a17ec041043607140f542f385e619ac17e504d81da0702825c74f2093214c3b950478206040433e5045857e0d32056c60d016602b42f480932087090c2e65041857a0c72091c03f057a0b1c0914fe58d663f9279ac3e907e63cd281fc03f02c6020281ec1c503d2079c34c82f6a07707140f4446f88de0e741ec4fe39fc640e41ef83dd08ce0e64227503987f20fec2274fe388de3f8a811c6110832173280dc051043e020280cc0ff0245405e28485cca02303fc0b181229ff310742e644d189a2132c33e4ff787f6119c24f4ff580a60ff40404c89807a02b23bdc8530ef5001e0068007000201841e4872b0f9b21443e646d78e52215436b4c6b89ee13e43278c558b421b5a391c1d70e452e5e36285eb0d2a1ba23edc403010116762ce85a30cc20cf441e884d0f591e4607e81288e470eac34780a30a6a152440b87230f221f6c3ce85b1086d2d2643287a896172194404449d8e42219a24bc49700f212724dac479081210d238ec71d18d6147c4da8c54936f11e429849b589b630ca38eca35191626dc39487b90e3a059c0b78b970d962d24161835504822c2c1b489b496930d8c1ba8b0b136b2a844d8c2931fed1c766458a35136e1ca440487b90ed22d2438e8b968f3b178c80c471d8d7e26c44da81b906ce14c40c5818d071e0e341f9815301ae0854030872f0e3a1e743f48c890546180c11c86f91fe340741a04c8981ae1afc80d80a309f2104c2444b49991628d44db872910aa2d248118c889693322c51a89b70e521da40dc82c31fe20d5c0c5901716913fce29a86910bba40427f8c6bf1fea3fc443387210ffa3fe24dbc8630ff61afc4db8c33094e13d427b85a702ce05bc37986f9172e1a7435383630d960b0c62a835502860c8c12282411fe540de15f82faa03708d440187250f621ff4390886706ce406a2a9c5390aa540d63ad88450e8d40ce35a867ca0630a3c12c502f8d921074285502d8d7e180420986f30cae13d280dc6bf20360cf2815c6c50bde107437786690a151f06437838f0e4f1c9c3e05029858619f2807cffb10113fc635f8ff1201d409e36a85a3067940961db8030a0471afc369868b1865408634685e10da1407e36582c30699407643387ab90b21eaa80dc6590ded4066051825aa02f04646195015856a0cf2809c2c304820d32808c1d70a91403e1b78b0aa01b10042cb500b8d7e1fec3fe87290e42215443386cf0b361bca804c6bf0dee219c39087fd081a178c802865b09e93fd63658ff50699401e161834ea00b1afc30182310dea16cc433882590b22092801c6810bbe1b42800c6c1094e13d27ffc2930c060da41c586f51ffb1ee47fdc86510c53fd6365834f02ce1b047fa8ff989ee129c6194ff584822c2c12287fd0e42219c7f88ff519153fde0dc838e9feb26dc35781a306463fce18e821f04053fc630183690df13fbe0518dc49fdb142c33d83529fd7028c0c64fe98a163f9e25a84b700613f9629d8613040215d27f1c39d07c13f8620483c708c1164603a807b0561163e2c7807f0b21) (ReplayFast.packedGroup 6 0x42aa422c6cb2245210e36190149083011c824483f8a6e44a213cc05104f120d6114911090671afc82a482b8d7a4402414c5f920cd207636390ae902b03a415843418d860d022a2c5350a89046e01b811a8ac314dc2b041db8072076a0eec03903b9076601c81d8875f00ec1d743ad80760eb21d8c03b076102a601a80a8814b00d405240a7806a029a098c047026104d602381348267011c099412f808e04ba08fc037023d02de02280b68177011405d40b9808a02e205fc045017d02f602280bc83eb01240fa41f7809207da0f9c04903e50ece01d83b283bf00e40ef41f9809207e208ec03702390f2e02583ca8793012c1e443cd80960f3237bc6bf0ded158e29b85628ed721643b547d990b21f62408c85910291f4e432881c8f9320ac3e4478b90561e2a3bfc82b0efd1cf6415873c8e9320ac3a447d190561f4a38dc8450e351e2642287888eb721143ad4751908a1d423e1c8450fa11e5e3e187968edf1f0c3b747ef90221fba3efc8110fbd1db6408876c904f20d44134817906a20ca403c84d10951e9642687a48fdb21343f647cb909a205a3dbc7b70f951fe63db87f88fd71edc3f547d58f6e1f523cfc8070f3d1e36403878c8f03201c3c0471990a61c623e3c8530f8d1d9642987648e2f214438b478590a21e12330c8430cc11cd642086608e6720fc33045b3905216ca030c73500c11cb639980608e571cb4030471f8e56018200ac71f00291c6e38d80148e331c6400a4ff186d6180c35f816f04723fc23d9c7b30f8645de4379078a1831afc860433d8d860cf219fc6c3067d0d0e36183428dab1af436a50038d7a400a27cc6c109f113d636084f489ef1b0427b44fb8d8213ea2a3c5350a8d152629a85488e47178c391516180a6458289ac6c7226944c629d9130a2a717a48a9517581d23222854c5392151413e029904ea0e3186483850f18c024212822c6cb208911be029846ea077086c81d5011807e404280cc03f2031080e028820287bb014c1ee43e180a60f821edc05307b50f6602983d887bf014c1ef47098d8e1c220f4c04103d10d5636583548a171b24285502b8a1a40aa375c6c50dd502c601e80b0839f14fc0e743a38a7a0e8a094c03f0251049601f8124818f013406345758a7615d23c8c03f0f2102be01e80ae816700f40594127807e049a095c03f0255155629c85548ab314e42ac45738a7615ca2b8c53b0ae1079e02081e683df01040f741eb808207aa0f6c04103d90ef602183bc8777010c1dd43c180860f021dfc043077d0f0e02183c2869b1b2c1a6434f8d960d3a1a8c6cb06a10d4e3658352a0431af481045578a72155a2adc5390ab51bbe36286ee8ddb1b1437646e98d8a1ba2373c6c50dcd31c635e8c70a14f1b248784b0d80a2429a38bc71700292a967cc86b91ee9292e5528299053a292a552cb0d05262a928b9c3dd0a7a0e7c33e51718cfa043c8b4516f8b8e091c122867d22db12c42598030a2d73c942978fbea2d3171c2e2809d2111445688a831aa2cf3c947d083891f0545962328498a2c717ec2b15161873a0f6a8afc27504e60c6a8aecf45070e3bf28adc5dd03ae095a8acc2c306e242d2638c6c10d7e31c237dc5ff0d4a1bea8abc40908f2118a62bc6a50d4e315a7b5ce3b04ce3daa8aaced9030a3772778cf310a863c02745cdf11d0e06247954dbf830606246df4df587563a2c77881871be9454e305848d0c8d1b5e35e86d6a2a33fec40950f586d6454242bd0f510ad454630188638d7a218a8a7c6890bb21b4635e86d08f4f1e9c3c9c8350f2545367a98e8305a23e828a5c413200143960c38cf28f3343943cc4ec99d92394c0c38dc2a2933ff41c646d38d7a1b4a80ac2392029451e72d8dcb030e3b3a8a2c6070c85415625484f690c71b4482a88628fc720d43f14dbd86d20d9c46a47a98f5237140c38eca8f53060c0c48dbc8daf1b5c3d4514390c21c9c1c55141856a0b4a40cc2d3103220d43d3513f86be0bea896c293225944f62e18646a277081c69c512384ee09f41aa40ab80c2448c055513984820dbc146513780da01c415351358c121c22899c03f008204641b08e5ea263181c2b9512f96921ee2896c23104dd44ae41a8818a25317ec2b0472f908a1cbc030510ba2160182893c817109a216a892c15f010109e613c82028fe71fcc3abc8510ead44460b291109077216441d8660a23706fc88d875a8e9f214c3a75123a2321cb2824c0f702611ce68248738a243013c0288322a23f1a4441ec84d107a19823d1c8590f4544763b8874390a21d0a3fac1bf0fea446e4228774a233214c39c5117836211d288ac1af063d444e0a1831ea22303b4040510f809e014418f510d81de0202398c0610e621fda885c72f108a1fa2884c6cb06bd441e026828c8efb21143be49af935626bc04051058c1a0a2262ad0010d16315227ec34121fa13f2881c1b91e4144062f086d4a1ff0b2c1649096a15b1b1c30b90aca1fb1ecc3e1880496171b1c355860f0e111fee2988b0b0ff51be636086f88fe321343f847e590221f9287dc7c30f65208641a882084e30a4c13846f986ce1be2431c8630f521bd635f86f50cb20cf287ccb4910a943de07884a100fe0ac283bc5d720ed43d642c880aa0cb14dc83250f38d4a17ec37950f18b8a19dc28550ef878e1582845c80f211543b62c890eb8452)) (q (ReplayFast.packedGroup 6 0x1d1a935c0fb02ea04c43ad87668deb3fec5a486f4a4d31eec3dc87ab1ff61bd2933c6790cda0c7a932c6c324c2498e41387af10d61bd2930c6550cba497e83c925da03a0cf292dc0eb015d420684086d0a4b308940f452578292493c07d87470eb604c292ac1c303ba07dc2a0855d0b29426602190988023437c030875d0faa04c400883c8a487153c1e15241900e1aea91fc60315ed32fe25484a5183932e635d84898cb20cf21e8c1b1091a182c20c8475091a182c2f4923f0c8a12241e88309060a44c21e8c2290e02106438786c50b9a09d465c8cbf07a132e603c82a687a31064380870f07a2490c65c43d18832216422783d1077d48fe20c85e9091a182c11681b108ea0ff4920848d0832182c0d884750e020f5c1e985690b12148491f525381f604ba785c0cf019a3c2a928c16305c60cda927c0890171493606d80d11c2d48fe20c860b0bd2122438786c50b9a123423a83fd247e0efc229809106e20bfc1bd867d097200ac12452398eb604ba88bc6b30ae9122620c848d0c1614ec29c8489045a16541fe9116891306c424447e78c0608e443144898c1612342f487e70c8a14ec18282290cf2199c20c847524721c040d7807900fa40e438783370dbe122426e84e31845492e1f98d8aa48f070c0fb47e7891a10643059117248e17a424684190aba1f9c2628cb3089e182c380870f0d8a1b7c2e6853924720ff46b884e30af6137461052498af631da923c5e9091a10642ae87e7098a32cc229844f0b8e024438092430e1e322403c8cb8a48b01dc03a8336a4871b6438747998f320e2a3f3c48d0c1617a43f386450aba0ff41169241997e165291ecf0d0a5e3e42824c6bb23221b4a65fc53908321c04387869519731b1418482ff09a248f23f3c55d091a17a420c87e700f203a422982ff0e0232cc1cc870f247e1b1492083be8fcf0dfc3f34cb387f241223f3c70f0d8a0c14114863b00a612342f484192476182c17f830724860cd434b808120721b7c24485cd04ea0a9a244c1c10bd2123420c923b00a602041fc919307c610ac30d853f03d20bec09280f501fe35ac22d848908e61f9a0ecc1c303b1122602b84890fd21d6c09a815719c11f9e3f38cb3197232d465f8cc7008e04c410680db007645f23f3c0d109121fa43f3875b0e8604c405c808919bd490e17f83090e1e1b142ae8229091a17a420c833700fa48f41e8923f24721342920c53909a148fe36c8695077e113a91ec6c500a645cc82486d9089d09f613e80e3054d48ee021803d08a548e629e852707b9403e863900f0a6148de36582c320650b5e83586d4856f102482941d3856e074c16b52358586484a919d06b0da5419e8338288a463039c059522f8e9e1d623cec1d10f3948b606f80b2a457180c83c52298d2e0d5c15f86e90b760d4a565c4791595489e08c82d4a44b11e45df522385860c72910c3250719487e10990dea43b1a04369521b8d1646028fbc2c306e647dc8fc521985860dcc1a75217856a0cfa90ac075055d484e1b7921184820d52907c39f097148362068436a417046426152098c062c12903d0c90ed148165a08c7503ae2a5a901c69f0ded480627184e7181d47fe8b7834ca3fb080419151fb8cae169c27a4b5996c611e45ac51f98d5e0dcc38451f78b860d528fac075024947ce30886b107ae15c2348c1d70d22151a62ac4a70d3e31528f8c68b0da547be34b86e890971abc30b884aa3db1a8441e51eb858a080a8f4c6990cf9479e25384f6a3cb0afc8b79044a3c710842e651e18da241ac37b51dfa2de0d4a8eec6990aa516ae2d584f4a3b71a3436851d9a016422a8ebc2bf069d414e3029052a3ab091c1a851d38aee15ca8e8c68d0da5473e3978746a39b039c22951cb80f20ef28e4d05709f1471e03a84a0a38b0afc17b51c3a2ca415c80051c18b421b428dfc3570ddd46f611a8340a37718642e651b9857e19f2885d10b091146de401886d0ded46d634f8681235d46ce0488c88a363129c62a51afa01613d42d085a723571b4483586f298ab1a2c62a900b09ea219c8d551ad9ff613d48d5c5a70de546a640184f6a34f41ac36841c98392079a8d2c39907b1448e34485d92245468e30786ab0aea15c411085988183090c0608288a3433cf479c845d1c3d467e401886d21e5467684d84f4a3371a2c8b25199875a1edc03051978bd61a5437347d38fa6211a8cacf39098e3a9a8c9c5ed0772154a39ac8030e6945ee2f5917aa3231c84424518f8d0615ec35d518d845a165a8c5c20d0e5d049e0b18126a31309041a65187a08e049a8c2c57b20b7176c82d518390ce426c80051818bc21b4262ad09b0e4231528bfc13122fb1d5c38f517b8d2a154a40dc5ef0dcd1fbe3f7881aa2f3144437351658bbe1b428b1c5ef0a1a1b9a899d0570da5214e23c8852a2531a042ef90ef2247415c36851118bde1ba2880c7ab108543be25490b1881a13d2857c22303dd164e1158592a157104c27a506781c2020282dc3ab0a8941561158596a0a708c4413504987320f72800c40d200102ae01a80aaa07b0b3489944fd8d8613f2813c6c120b5405635e90b09fff1af48134c558d7a3152056c03d0159167e020903c8b3b167c2ce4fe38d7e3ffa7f0c6a921dd2196301905290b3014c7f148538bfa3f82428c43922c9213629b91628df71afc37d484b8d8e) (ReplayFast.packedGroup 6 0xec1f790dea5030ffc9405407811202daa02c2eb26d1500e34b869503d550062638cee8ec703e408d874d0ec605d29ffc09521114ff60669256a7f714bc68053f98a221bba9fbd3d71ab14fd60668cc2a7e7187c68a5365897e4d929f8c15b19c14fbe0a98ccca7db15f461553eb828e4fa607b812ea7cf19b433c8323224244ee09f91689a3b347489d8d30a7cb18ec2c753e3a1be1d4c08e4cfd99fa061465153e19ab20e246a053df824a0bda953c07d254d4a6e17b831d02b7056c94d53dd81da4f6e0b081c0a7b3067414653d799a60b4469153d582c2039c0e053d39a820e1c6b253d1888a02ba9e7c5390a7a4f0a68ec213041a34729e6c03b007234929e5ccd3030633f29e4c16325094f1e06980db19514f160128124a78711241e053c1946a35c29dfcca30312334a9dec2e727394eee2978d8aa773023406353b78a5e35aa9dac52f19ad4ece86f8777037d4ec63ae8130a75f28d46cc53ad80fa4eb251ac5390a7628d29d6c07f066d4eae0b0812aa7532ebc2bd8bac8fe704c43f984f0946b28d4517c57d0b0628ba9d3c0cb21bd4e9607f81288e731ce40df53a387fe4df29d0c6df1a2d4e7e29c853b045a165403e8336a73b14e429f9358a73714e429d8a270af6289263acc7518e6160c63c4c758af615f463a539996921e829aec6df26b94e5e01280aea72b052409853938f921d729c8c04b008e33a29c7c15f27154e3629c853b181a15ec605538b8cda19dc29d853d09b2119c1ed53898d72357a6b1cd990d72358a51ac5390a7628d42bd8a30a70f1c0438953859a2e4e0e2978d86a70312fc6bd537f895213da9bec5390a7a0efa43ec1b91a3521ee43d887d010121e643b88790101363e6c7852f1a354dee220937987fe0ef29bbc2210635443e3368679221d4d5601f9354a6eb070403d815d26e719b433c853b0a7e0c7418f837b04054dc6336867906fe0c729b7cd3119b60b446b0536d80da01bc0e0536b8372345a9b4c16302554d9629c853b26ca282a9b3c0610f6e0eca9b2ca090af2281a9b1c3ff01d6110c250433f90ce1eac19f53619956062466c535f9ac20e246a8535d9a2e357c1c48d4ea55b03ac956535b81d612629acc22503d54d5e68d8d63071235529aac0ff011e42229a9c07703814d4620984f8a69f1a54377534da25e0e3a9a5c5f5218d43761fe90dc89af011c26b8e0e8e631cc427853498b6a16ec14450dd8442437271dc399077d135e26b819b1c3d135e0248e2506260c2c71d83851c61133e26784d70cf91dce3b9874f02354d1e0e281e6a68b0b24122834ca687156c11385529583120423f8ac09cbf3b446e781871cbd4b8634192e0a68303a40788452a39b03bc8e6533f845a275e0b283368c97192c4eb51ef86ae47ba99ec6a7095246ba99dc4a92665192e27189da8c93192c2da86489fc314dc7f053398e1647e299bc60923f14cae33d932aa66b426c85553338da2415c8555331a30241fc848532fa0ae13d2996c85d102e1882995c4b5096e05f41aa8245048e00c24eac9d513b54ca60478350a64f05f41a7532588fe104c23050238a76408a991c51f0a254c861d28544a0531b2c814531f84060c6a98ecffb21e54c6e38586e8a6331abc304837f10394c5e2bc85f321214c5611182a6a6270af435a831ca62305f485c530f8582411c17d49d78a52275a986d0790b520cf2985c7a5107a12f416a5309a1224c1e35d880710614c1614e8256a6070cac8a05301821a12e297fc16709f542462eb9090867716b419d883aa5fb10cc23b8640a5f7162430386408e67209c39952f986560ad441d88490d754bde895880083df089c0f752f588020f0a979c5f506ce4992978d0ab1006217c36a52efa25e0e2a976c6c70d5e4a2241bc7df106d4bae2fa85d509021882974c23506794b9e359867c93ab139c4ea52d9a5b221aa972c2bf206e0bd40b18124902320444175241a48221a2971c5830a8e4b7c35d52e18b06151296fc81110914b767fd9078a5b71e5c41c52d9902e188a96bc5d30da94b5683e86f2a3cb1b2c8f252d38d161b4238ec71d18f14b4682392c0a59f09b40f952cd8212041c33e474b8faa1d2a143c613050d4b2e95e871ea59312fc963c0f7023d11662da85c108a5114622c85b908a14b16226843f0b994b0e1f28395023a4a841d652c182c204920fac55f03e94afe06d8775037d4af63ab812ea57700d406b871ea57316ec2e58454a13305940709098a56f03e40c1811ca56b07541d852b38d32156a958c05f00ba11741e481330ec31f543b052af897e1e7e1ca83ac85471cb43cf82a2a55b111425052ab81d6127a90ac07b2429003e097800f03e54aa60b281c0a54f01e40e052a589ce4a8e2718a72a5431edc3aa529f8f720e3294ec07f00ee127a94dc0fd02494a6607682af00f60702840c5d321014a5e1f5872ea52b174c8ed44478d66184c1008572887710ec22385cca527084401c80470296437a190c3210ce20c62948c15301ee4a3e2638130a51b042c33e528b81ee0472944c2bd0cf90bc6113802b208e0bc4943c54d03d54a1607f812486070c3c181867ca507153c1df528188820eea93fc08f015d49f608e874d24f71d5c42052798e9a1e140fb52778eae04c293ac0830172029c3a2d1190e8949ce08d922f026149c61638030a4df020c05d526da472))) (q (q (ReplayFast.packedGroup 6 0x4f8c7bc80c901023fd42018f7b1efa4b0c06b842b28b9412e016804b00923dec7af814107fa15b41ee4137805a51b40838ead00420064958904b1efa100c09b8080a097041c75681051daa39a406d8183029e03d482552b19cd2041c75681051daa060c0a7854d01ea03249588f7d209712fc297904aa56303240828ed50306053c02e80f501ca389c02284bf27c5153616e83ef1ef1041e16e8f7907de041a187c71f0eae0b0607a812e820f00ac0f3830f0a9a150473481071ef60b747bc84bf028e011c01b805d004a006416682c125920bdc3a987c921be0ecc064842b1fea02bc0b28dd901a63c22187c2dd1ef239a40a380f5005607ac166830ea50f035c7be47f9828e03d40158395097e167c96482cd03d615041d8832d0f89167e07a874d065b1d5c9474107820e0f9416e8f78820f041c73442f1888a3dfa16ec02d2505041e015802d020e51b2090c2cd023d041e94887590e9e051c9c992c90a820b340f5405f828e011c02e8025080610047be8f792576506c6ec405d8056081402f81071d5a0b747b6821104323d147c0805d07fa10047bd8f79024239a43fc82cd03d615049c94121820e3ab416e8f6d04323e0402e83fd1ef6131c2008f79072a100c7be82111e8a082c7af8d411a8a0bc418a8f772562389c0ce946280bb0b747b682191f0208447a2820b1ebe041c756805f00ba016410280f5005600b46a08d45065a03fc08182f11daa198c2b592e704be1ad42ca83dd0a82153c7bd8f79072a04bc3ac875d0f8e1d241d794070856389c9168dd90862079c7be812101ca50fa196c2dd1eda08647c082111e8a0814015802d1cd24a0c7bc859f03d64a1c2a0832d28e151ce9369406a8e30b747b682c704323e040838ead00be00b46a08d4527263dec2688550a72712fc1ca929127260ec2196c02d05ba3db41088f4504323e049418f791cd2082c7af81071d5a15b47bd832d0ff1167e16e8f6d04223d141058f5f040a0b042cf52e78056080c16392e6a8df159c101860d0b2d4ad62a785948ff30e5402f805d0ff24b2425f85410ea61f241d847f9898e017c02e92c9097e1d343a987550f9a1f243fc92b509e151ae0128c888ee71dcc0df54038a5e3df41fd846707b10bae281851285bb35146a082dd1e8a081c7af830d058e00940158019004200b41098f8105d615b42a8916d0cfa43742a58f790d2a150407a81071d5a0174262946b02610bae1758f7aa56b017c102839507920f2c1d6855d08f216542018f7c85d703d40838ead00ba131c09887590f8e1d3c88c82dd1e8a081c7af830d04263e0416382eb28de3de41ca940300be017496484bf256951be02c802d1a82351420083bf0776152c21590470cfa39a40868ed51efe11246ec930f830e513a175c2dd1e8a081c7af830d04263e040838ead00ba00b46a08d45059a4c3c34c82eb1cd24b247bc946788020efa16ec1071d5a017407a802d05ba1acc18686b51ebe08347c085511ef6131c09887590e9e1f1ca3382cd05ce39a4964946da5063de2a33c05f040a00ac0f585410a9e3de41ca83b1097e500e9b48e688aa30ff41ee42dd9a8a350416394670cfa0b740838ead00ba03d4097802b040a07ac2a88f790a82500ca35cf7f0eb21f1c083805f280a39a408784bf076610aca34c5030a2d519e081810d1cd23b5402e81071d5a03d409787590e9e0094a3382cd2592046c7bc81831e124af47bf5467840a00ac0f352bd830e4af46ec545b9bb23dfc95ec0e7062f1124057430fa5920bf695e874c820f08146a08d45020e3db4185830f1ebe08341038f8128b63d12083c1071a823514105821104323d7c7a28f81062e0bf2886c02100320ffc886546183063c2217ec2fd2599041e10280fd28c20bcc015810705ee1a640f45463870a3c22a30d4631f0251841028d411a8a0c2c3598f5f28b6081c7a2546581ce3222a30d4611f02518e10682191ebe0c2c7b65461859a03f4734805f00ba081407a80251a823514a3192cd0d3251842ca546381fa041c331830f05ed518603c83fd080610047bd8f7d1ef212fc08f87530f924abca2fc42b086251760578dd8a8b7042401592cd05ba4a1aa2cc4bf28af0eec7bc51e9857a47a2a2ac39907f20eeaa29c4430931514606b8431014d513e04280a6a89b0f9c1e4511b8292446c098540f845a02029f4c147281e4fa2a25c083019602e2a24c5e50c85511e06681b11c4d0bfe18482ff0cf951161138ff4a88708b419b5441811e322294bc04b252d50fe00c8021010150f600b801f01010ba6823812485bb0ba416e867ca87711241dd543980960e548cc5437845a1652a1ac6110ae54ade0a792b6a8670b8c80854318122024c2e6542f8a9e0ef2941c401250550b613680b6a68f086c9a3542b88ba02e29f1c03727c550a601b815307e64f8aa13c083086202a2a12c0df1911508e01e80e701011f3e1f2839507920eb43e387cea8430d94421541f86ce08d437a541d87360f02a0dc3e300f21f14957842b015d506607c82d10235097612880a884ab09542d1825c85fb153417e54178072053402383f7243d505636f870ea82711cc1ec41dd840e070c0ee5411845a08942aa540fa45e0472002c7d121be00141e4540d893e126413bc5e908ad025e04b8277018d412e0df904b0239502e1fc847323491f6e07887daa813) (ReplayFast.packedGroup 6 0x3d4016814d0e3e1d0c3ab904ba49e04c422d84c507b1351603c93db0025350e1968dd88ff3004c39cc1610b3f03bc0e0456b8856513a2a0c739014d004e09f801289a706b471384c1819a0ece0cd8f08875312fc7bc8f7f07f251540ef8441250e3762160c3fb08d20f620f5c4d304a5004e0098f8107ee04dc734805d01ea00b4756804703d60b047bc84bf27c649f426284c71ef6094e1d483fb04a63df2160c1eb1d5a004c7c083f7026e39a407a84c105823c2493e83f70ad613040238541076515ae2608047006e017407a83ff1efa036c8bf45419efe0fdc01b805d005a51640ef842b088237647be80d30a5e4aec94b87cd0e761fa4053848b001a15f41e543b39efe0fdc260804700ba03d40168f7b07f251540ef84411bb20ecc7be44c1808e00dc02e80f5005a13142638f7b07f20f641d4845b08ce1cbc9f18f7d0fd2136ca2c842b090d0b0601282c128b50cb618b8f7e85830cb47bd83f903d63ab402380131f020fdc09b8e69006e017407a802d0d723db40b2943f0192038439593e31c4e4464160432d83d63ab402380131f020fdc09b8e6900ba03d4012802d065a4a443ac87570e9e04747bf83171bb24aec7be83ff0882516225ec5030a210cb61fb803700ba03d401680790192039c070929727c63764713873b05835164041842b014d07ae756804700263e041fb81371cd200dc02e80f503d63dec26382c11e1212f47bc832d019245fa25ec0131f020fdc73487f91e8a150c9c9432d80263e041968f7d097a4432202c443015d0cb60098f81026e0cb473443b3a4ee4aea196c04707ee01740128f7f062e376493d92ba85833e041fb802503120b3c1968dd91efe101403c831683d73ab401282c100f20fec1fc8f7d1ef2517c0f5825381b6094c78441eb9cd212fc02380131f020fdc09b803700ba00ac86f872b0ea61f1c96483b3059a15042a181eb1e89094e068825285833ab402380131f020fdc09b8e690582131419684c11e110cb601b805d004a00b40c18189059e3b546ec8f7f1efa0cb40ef852f0e61130616084c51d5a011c0098f8107ee04dc734803700ba03d4010801902621d7486f80c9010212f60b283e38d723db2160cead058200b402380131f020fdc09b8e69006e01743ae90df07530f6423394131efa034471342c19d5a04dc160430f80ba03d417ec04725950b3e0c48dd91efe07de07593d08273060c0df4087820a3b5401b805d010e065c71380d1252e1d1c927413782a639a2043c45d035a389a009ce6902a6004a02fc2fd0235004e043805f1cd2017407a802d020e04743a687530f0a1f2409b842b13ae3de41f792af07660eb47bd854100260ff486e85951ebe15740fb41379cd2017c09b8087005a041c9cb805d01ea032407594291ef9041e25f8f791efe1004a1d40879cd2017c09b8dd9010e041c0a9830f01ea04743a9805d005a04e416793e3285250241f48f7d1ef23dec2a583d90b3212341de430f80ba03d41f18403250e4f8a09cc4c51bb2021c02f80f51cd2041c0a9811d0e9a1d5c187943f027204c4756430f81ea054c08e8753026e017401680c9285250247be8f790a96166424a83bc820f39a40a98dd9020e0b3e06980cb1e12094e0ce8e26820f3764043805f01ea39a409b805d005a4f8c1f1810708560fbca2b410b88560f8c2a083a9077a3de2083c13701ea04743a9873d1a823514053808501063b547138105021a042c756867d01ea01749f183e3023a00b4a14859f1efa3dec234856907b5021e09b805f020e3d14734803700ba03d4010802d1a8634fc6a08d4502a612fc26084bd1ef23dfc20083bf0776152c21584411efa035c1f990df0e561cbc055875322321fa4129824f0236029c16882cf010a020c0438f6d1daa389c086810b213219f4784869d0a5e1ccc24585f7090d04de023904b1d59017e0838f451cd204dc08b8119061e496c6ec81871daa3dfc082810d02163ab402f8047006e01740168d411a8a12fca2c8f7908820efc7be85410a96035c1f9867d21be1cac3ae877b03ba3d7c2b586b5252215447bd525b804a039c05784bf1ef2275e2248f7e861f00b4784818303123b546ec8f7f020a3ab402f81de85bb03ac64441df897e51642248f78826f39a4012813705ba3ab40ef8f090306062476a8dd91efe0cb418783f307de3df47bc844124b50c3e0a38047006e0174187454d8eba04ba196c0c901b649fc2228f7c83bf39a409b82dd1d5a041c7a281df287e03bc7be80c9028e011c01b805d01ea0fcc86f8753023e0b3416889d71ed9077e7348107026e0b74756832d1bb23dfc0a380471e8a00dc02e80f502ca3db417982d1023e1d4c3bf854d03be07642a08f5f0b3e43747bd454d80ba028405190df28120fcc7bc8f7d088213b458d432d804a519216ec021020a3b540c181871e1237640ae9422826f01e41f183fd080610047bd8f7d1ef2054c02f8ead020a04dca308ed480bf054c1fe8f7b07c603d4196805e826f00dc02e8025020a3b540c38dd9032e02bc713842b2835041e734803700ba009401081071d5a041476a854d026e3c240ae815325620b740c38dd91efe508c0738197015e111495e83fd1c4e10ac7be8f791ef6506e0689438a56300b494184bf1ef10b7673481071d5a054c82581371e1205742a6805d01ea0094010801905ba)) (q (ReplayFast.packedGroup 6 0x4ad28eed40505d1004626380fb0261001602584c70022001400193b0a21b011c88647c383ce47740f441db841a150c0e181da81771174068873b0e6e1f0c3a183c9001a02ea8dcc56d07b541fe30c8474a09710049214f7b84323d7e0ac872e9d5b03a4a204e2781d6111493f47db84561f6a04dc09b013217326a1c46d0eff039424c47518c1610643a0c5e90b991cf636591b88ca7102421945b3853a460483f862489a70a6431144c187f60f6a202d24f01f649b2145c7430eae02e4004812e850b0a2c2e1828487c7195432985b2876714a45f643a9883a17bc08586690ddd0c3e2f5934e85bb411434b82538b761bba0fdc86f218d07ae0b08125250a040c28541df8d0246aa09bc6070ae1042e0ca850a820f075c7a2408781ee4fa202ec1472515004e04384c5026e094c75680fd1cd200dc0828ed5002601fc02e802d0216041c187945909b63df42158f7f03be376406b930f0e761d0439787eb0096121c93b8f7a820f04dc1298ead01fa39a402e80f5020e3dec02581eb09a64f8a0f5c2531d5a03f473481051daa060c1d94107810e00b4083801300fe13141ee81fb002601fc0168087098a0f74359904a820f00b41298ead002601fc04384c507ba157409b80fd1cd2017407a8221044e08b47af8f451eda070c1689279023d021e09b82531d5a03f473480370026017407a802d010e3dec08582dd1f020884113822d1ebe3d147b6804905a2041c08f81eb0ea5041e00982dd1f0208847af8049010e3dec085813704a63ab407e8e69006e041476a807f00ba00b41d4810728b21cac6ec842b22324c3a16ec01305ba08941f142dd85ba3de420280871ef6042c09b82531d5a03f47348037020a3b54009807f00ba00b47a284c1075251642158f7f08923764987873b0ea21cbca0c80491eda087c7af44c185ba3de420280871ef6042c09b82531d5a03f473480370026017407a802d023a1d4c35c8f6d043e3d7c02481eb83d6437a202c2531d5a03f473481051daa004c03b8025030e350a16ec2531d5a05041298ead01fa39a425f83a50aee021c7bd801300fe00b416e904b0cc61ae47b682251e8a15642a18c0a85bb004c10f83e28217042c1fb8f80821700b41298ead07e63df402d813701fa39a40828ed5002601dc07a80250442089c1168f5f1e8a3db4168830f023e1d4c39e877f03ba042c98783ef1bb210147bc408787d204dc1298ead01fa39a40828ed5002600942608f5f04423e047138183030e3c246ec82dd010e3df2713c2531d5a03f4734803700ba012c09b801309823d7c10d8f45043e3db40828ed528321d4c26990de898313047138253035a3ab2260c2531d5a13041298ead020a3b54044804b026e03f4734803700ba1cbc3a3942d035e3dda09bc2531d5a03f409b4253829a094a84cc2c7021d412e1ec943507b90b3e086928c84a70b3c2628047002601fc02e80f5005a131c7bd83d904a6119c7be83f320963b5407f8e69006e4b2a3fcc0830ff1412e16784c71ef600b4009807f098a0f64a098e2708b6094c07a926d249d0b3e1678f090026275e03d93528ff3032c053456b8bda1552178c39528990b3e023805d01ea05241788ed501fe39a401b82cf1efa036c1f9917e859f0bc476a80ff1cd2052407a8025059e4e543ac874f023a0c3e25f89d685e303d49ca875f0f1a0bc4713830f1efa15ac23687f893af275c7bc47f9802601dc02e8025018e097ca238f77070a3db410f82251ebe3d143bbc1c303e515ae1878f7d008e052407a93950eba0bc4713801300fe017401689d71ef200ec86f83e507e23dec7c0846907b6162c94e430f808e052407a93950eba0c3c3ac9119002601fc02e802d01b63dfc1968f79287637642b583ba865b00ec1f690de861f004c03b805d004a06146ec8f7f065a02bc7bc844500763df406d830e85e303d49ca875d0292011c009807700ba009406682f1030a37647bf832d015e3de4222803b1efa0c3e1f990de85e3033492b845b01ea4e543ae8149008e004c03b807f00ba446c29794091efa3de47bf84410931004e3bb87f91e120bc471380cd061e3df400980fd1d5a052407f8ed5008e017407a802d21323dec7bf92811ef200ec1f794090e3e1d743a1904aa4ef116c1ec525b88b6493a84cc7f91e120bc471380cd002603f47568149008e017407a928f0eba502484c8f788eef1fe478482f11c4e03341878f7d002603f47568149008e017407a83fb07fe3dec7bc928f28121d72178c30f1efa1ddc6ec82f124591dde00990991ef203f475687f91e12052407f8ed5008e017407a802d01a606143bb81bf28121d74098928f098a500c7bd4777a1323de400980fd1d5a1fe47848149008e0174a048776a1330c3c7be89d7805a4a047bf430f8ff23c2400980fd1d5a017407a802507e60bf46ec830f00763de44eb80df0659275e00987f91e12036c07e8ead029203fc76a80f51c4e275c7bd926d1a89275e187803b1ef200b41fc83bb061e00ec7bc80f500ba004c07e8ead0ff23c241f982fd13ae3762187c01307e61fe478480db01fa3ab40a4830e9a8b0224a1542fd806a036c0a482fc8ff3004c01081610ff23df46a2943f284637641f980ff1daa03f475680e11c4e021401a80c9008e017484c8f7b28561d1c886c14d0e5d426607f8ed501fa3ab401a804700ba) (q (ReplayFast.packedGroup 6 0x1d415354c59cfe37a40c48f20a987376478481891cd153062f18826a97f08a415354bd83460c72a5dc41309f5417e2fb905ea97315f431154b78d324092a5ac32b1ed952ce20982310bae17e4a4854b19ce23b5c0c38dda889710f422585cca4230ddc90845498d1e0eac2a492f7894e4bdaa57cedd1e2a06146f052e38ba24b8a97bc40d09f502bea1880ae8a934bdc2a454ad857e484aa55c0e9016552a634785d10b06129c1d5840d0a8a4bdc27d425384a60d4aa53c5f90c455296120837506a140962f68553204a1552a51c1e3006152861b88f76a0270dbc809549da93a3c22a4fc37528b152766ec81851da9526e03087eb090d52167868e7103063b5a82ed48520ba2a9aa4cce771dba061c6f0549780a60f540185495858641b48ac9493843e080a90ad21521d552462be93dea91f03aca20548d83fa45b2a45c15b05f152262e88579262e2044348428784020a1aa43c3851e19521614e8293161d47f635991fca90715f46414fa79cee12fc7d35481894e13eaa3fc075018d0e8607882b083c30e8425c413da17605ec0bc82c306ae17ac34a85390d964484814813d005e12e485a81ff03c1417614c8a4c827b17ac34a9343008651e429c867d059e424c1cd85cd097204f418d93472772417209ec6950bd651e4a0881e7066e417409e93b9064551e69a1807f080251e2a3ec2c306aa172c12282470a164d0c33784b7096a010ca3dd121006142a68548202a8f3079c2aa54778d4217cc2be85630fa61aeaa38c5d704b1078616191210a7240a49bb84b100824d1c018831b06460784a3854758d82129c41d53778aaa156c200900d231a4ddaa38c13b066d51be2be9306a04b078c81253438ab64d0c0f3546d9ce212fc7c45463857e484c0bd817921120dd48ac906d0d6a07f4172916d0e79467684284a9233a219aa30c08f01614f7e8489259904620b281bc2bf27be03fc81b925905ed4f7e15f92e503d201ec11293dea8bf08b41fe8598a8bb08043598447063615dc19286baa8b715dc311545984824112a2bc29925b1134e2c184d2839f08fc0fe81cea89b17643448546a88f177486b543b830a0e3a86bc29321ae438a269c5f909a5472620691c9229d50e62c1942fa4824d2aa15c5e7103a198c37452d98bea17449a5858325b14e660eb92e927324ac2a14c2930462456aa13c23526094a2e42a85a9251550967f2844728370ff41ec54198c060a643e090c6a82717e43018c3aa80b176c2ee8a62a807197c27d5307a60e188a994c0a31b9d0246058809126514fb611882952042456c3cb8860a7d3469c83c51dba3b643e442152e9856a4ba29e8c58327d949561039254a3bf1b2c8ef51ff8d9647fa002c3e900094b9e1f29438a2df1b2c8b7517380a645ca813c40d204d3dee1fb8f7a8b67174c2d944d38ba6134a88dc0fb2235498658692e68b5f1a7c0ef42fd81f60bf209cc14902710cee2d7833a8b4b16949304011829a00421d4c50d075105460a894189a8b03446a2425d81aa09728f4c53923d14ee6110946ea51f053494753b181a2509a93ac0cb24e94abe1f492aea593053496441f5841a07d28c7c6a1231d490e1139242a3730ff48dc42dd86ae0b729cbc401285d076610381d8a5c317449704fe18bfa3f82937c0cb24dd4e4e11181e89e170344785524d81ba4932426c6a5109921060a38840907f1a9441f4279843a09e240ec60910394d4e1148814a69f0234a12409781c6025a26bc04509ad38ee1fc8e3a81bf037c9dc51a587f24692827c3f9209d40ee020903aa6731864062828ca6071624389529185324a4297dc29922864a5295ec373203d0c6618c8c250bae29da95ac80309f54ac63439302a5230d949779420a51b43ec43086d2a5172d2419e52818b1a464a93ec16f09f148ce0ad831ea11f182499c47b3a8aa15c221cd23320f10c662cd85a314ee17842f185dd184e2eac610869508721c2c614869f140a1ecc570829306d23f8c83c8325065621ac594879b057a09bc0f8908f16d20dc41ab831902b60bda847c59b20f2219c3d585a30df60d0460a8167083a14347f3c50b0cde44523d9c60d14ee178461384390e1630a434f85dd184214e436285e31756166c2e785a312ae254c3d98c15083a14342e68241047e090c5b4836720f2219c3d5834102ce3f9c28547b394ee18342f08c2708721c2c614869f0bba308429c86c50bc62eac2cd85cf0b46255c4a986fb16d209042e690ff0de6219c84d908f0b46166c34f86fb16d214e434a85a109f6128c254923718111bee1b3816f0f660d0221cc4391852182453b85e31756177461085e1184e1a548b18c15172e212c57086fb23f22da237dca0514ee177461085390bc2309c36285a10b460ce40b7836506b20d043d8880309f6128c35791e88873173c53b85e31756177461085e1184e1a548cb9281184628148b18c15172e14e4362859b24fa2da41ab8b290d4a1bec570860d0482173421c86410aee1a1c1959287a4821bca940c58925f611042a946fb86d2178461385e317561774610869522c630542d086a50df6219443381f1213613d42549159181149f62d085a306ce05bc1a087b1100613e293dc6af0e1149e62cd85a324bd439e7f2820121cd47760b191dc8ad70eec2b583bea4ef0fcc06e871ea4db03ac059525787f6119c1ef52438802) (ReplayFast.packedGroup 6 0x59c91a8b0505520a4ca7141e58a2207944f68b1b06560464533829d0fbe4da48768e708fbf3dc4a7e8e7683cb14443ef8a1f16760464545829d0146538ca7e81e48fbf1c5428887df29f6204a3efc4a70d5e144416183730fbe13743f7829d0146538c15490ed297a48d23f7c6c714a22a0c19581190a4a1fbc24b8a71152611ec29c8fab23ba3a423efc4dd0a52284a1dac5110e2a2a841da84e70f6b2f346318a97171e28a43cec16f25c6200440287930ede43eca8143b58e2a139c08bc2bd0d5e144434b86c7022e204429c85eb061e528c1da890f053a08d43ce8985143e2f0c05194cb29c61e5415487b522be1f7c30b837d03c61734841905108422fd23cec6af0d8e20448f484a3057a1e744f6816f2a0a2b241be95830636479c5e581f110022084a95479d846a0a742eb86af0d8e20448f485390d860af4288840d0f3a5244513837f0a52414418e831b0972056c0cd820107363e9c1549486921f1374abc4811865e20445e1957718bd204611a85d70d8620444f68bc902de14d429591e7174620042fb9568902308d42eb86c3081a524448794a9102205bc29589f6921f0af45128c732a021e74a2f8b00865f299c5458a93139a05bca544117857a144455086970d8e2d5c4878b8313ca296c40980a3053a17ac18794e3076a52ac15487b51bc20bb4197811703c950463cb880495430de416e4a9d953a15ec55048298c1e20a2143d411050e019c19b4287a94650449d68287066e15540af934703ce0b141914829853a0d941c588290f7d20661958818ab0f0ddc8c454278bae509aa53c299294d56161bf831aab070a742eb8fe528aa156c0e887a716360af4873958189ba2ee2abec2932af955fe2958ad8aafb3e1436f8f76aaf7205c40655798a522a0aa48c5370be65242ab9c2992ae555de4088bf509ba149461f557586564a42ab9c5f90c49528e02180410ab50eeea5183baaae30ddca2c556f8a522ddaa79c5d520be188c5af857723e5204e5c18b8f171653bca798812aadb0194018477383061dcaab5c41d08a909562f09181052608c412a885caad3104c4134141828212cc08755678d72416aab2c589088d47b629b91ecaac71ad48894bdb8af62f6aab0c3891db5557e1c38e56aabb19b41618371217605ec89081792111556e35a916eaab34d3c23a551daa3a1b4aaabc2310526532aaaad431016113ae27484eb2765554e5348293159d55461288f50aa9f0d8485c554d8c2215c232ec5ad0cba0cf239bc7170e6d04b609681f106450d461aa8351057e0d82aa5d4871ee155262a183aeaa8f19a42855543aa863caaaa2c1871b91550e1a28f20aa830904a9fc17d217554f60b390baaa77102441355398c0a209aa9bc1d104ad50ee11a829d237a50eca38553596924324253816f29ed54ce02880530ae91e2e0f9878b0eb952e62f994b886630cc42a0553180fe080a57dca8f05262beaa97c40d0869521ea438f84aa5b0714101552b8be615f43508562aa53059c0c65527a23a06fa2a0c08501a606142a0552587060e24795552381f2046a3b9c0f9029e1dcaa90c57d0d421aeaa8fc5ed0aad537608c832b29b9547642a90c923cd54160b795052a15546e1cd9282aa330e140c55517a08e04a200ac78d0029073e16281ceaa2b090c11f8030aa2715dca67461d87561a3c29a840d0baa44ac3ee882720b61874219551182de542aa87c37b23f954362d384faaa170d9411c8340a5031a649404cb98bba44ac3c9950904b20e9404f84508f7b08e41b2838b0f7a1eec40387ab197154262ee8544aa0f129c0b783412a0b46a43d852278656489aa81c2352996028c8de83870319538ea718ddaaa030d9411c94fe8f3b028c11a816f25c6063c40081110f261e7417c54ff82de4b8c87e8340a68712bc33e52b1805e0edc9a14287a1da504419b918d050e057c121823f24e247f23d3c23504ae1e9c95854fd8b2204aaa7dc359061d53e684d87ab29ef13eca7ac5b1068151d63429474a9e7432480054f1a5c643243d05227856a489aa77c3ab25c153b60098f09024a39a4a75c0130306062476a8dd929d3023c0c054e784020c6aa72c37b0641538e0599231016201d4012808f024a5212984c6a12611517e223945f1fc94b8e0b792f6a5b74b6c312500d86c60e2a41cc0db22351ed62aa855b045651547f2900c86db0b3c0c042558f2609620f2ce71295636c208bc40d01460a742eb8111022e0be40e881e303ca09543c787950f261e5c86487df0f7e20e497b8437086a060c1d28483065a0e3c3e187b50aee529c1b643b585c20eec9598555076a0e6c8c686b323d120662eb81d70b064b8c2a3865910310c2618491dc831f4bdc903818ea9c33dfca558de8a9bf17442c186208fdf1a141d592e10fde130a408c5f70b0617441d5847b25c2204431054dd9f3e4da473f52efa5de4ba2a6dc16f094e0a7411a91bd0f5e1eb43d88b490f261fb440187b928e213ec1c7809f080e062422b83a50985474e76e93a51ced20a62fc879b102e20a48e99090a9b31e6c40b826f0c46474e0f891d2a9af07c4192831aa8eb14dc3509474a9ab1e0400a530b8d0a4c2aa5dc4a72975534e14e838e885b10b431243bba566155420083baa9a3106422a54cf8bf242427fcc5e91ff153363589130a997028c2f18258a9930dc41a754c780f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5a5a1d28d108516763428c65168632045fd8b07094e104c15a869f0c0208e42ce926498e331c434f86f72362219c57b9101167531c66338b0917fa2d148a590fd1085266e14394e30e1e1a141bd899b06ce320434dcc6715362ff48a590572301152e36585e90b9a1904323916f04560a9c34d854b2681266e1ad8fb4932f0a1c38785132952365441d868528c6557c8ac81f118e21a14293899b132e129c8da86d316122a6c5fe885d0bc2104c829555f97222e4c55d869f0873180c1b48438aa57183486755199f7212fc74155158bc24fa2a31c2bd0d6a0dec89094e328c6527aa71cb83172231545c954e198fe318c62a8c7ca967020c06580a8a9530a1c387851306720d7c7e1499799022a644cb8b06a1030d9c1b28b089337319c57b8a8b132f1a7c4324985843a0a9a41dc99f133631544c048138d8e185c86747bd85324202143c5232952265c14387ef29c620ec36086f10f7a212c40991f90552353430786151aa6538408c8aad14a22cfca598b2290771bc4a5487bd1076265c14387ef2a2a1a1426e8984aa2b2d0c2898a2b0656544e08c94fd9f5e4da474a54e38fde1bc43de8b3b1706287c08c8a8b053a538642591f705524e9473947ef8de21ef45c78a9714522d0408c832b09ba313435690ad160a0aa41498f7526d239ca143c6f129521ef442594a9132e2044253883b29c20a1c3d087ee850f52a44cb94e30d0a0a1aa71cb4118c61e84514499790761bc4a5487bd132e538aa78cf411d2a06246ff54e3a9c653f442594f10bde47bc55d829914b60aa46a9884b15761b041bf852b16162d7ca598b8ca9e3212c28994f1160d538e63294e3170553f663e8b8f29c717bc8f749978d5e1bc4a5487bd10960ce441d86c72a26129ca7195150d2e0aa46a68d5525da53f40b78ed9059e265c0c054fd909653f44ed55159456541458354e390962c141b28a9705520a4ca7155138de252a43de884b18c62bdc1548d4d29fb0d94a7154fb9a9a3e5aa78c29905523e5aa76d0c922954bee19592faa9c70dfc7c354e1968631f4aba8b06a9bb1a5c8b154db89260efaa54d4a9297953461bf927aa97b1abc1bf9134a9531c2c90a85231075509e1a485cca5df2ceca6e8a1e90771a1429492ef0da5197632e883aa81b1624322537789ba2a0a977c85521924bba984c4dd16ed4bbe26e8c3f22960eca971c4b5096e54542e6523b80e6010c01e806d281a48ea913c5e9091a53421d9c52b0765485629484dd189d474e3429567231d439e8c086d10bbe299a80fc48d179310642294ba38a522ee23efc3ff07851ef627381119022044438a87bd168228a419581190f422e3c3ef83770482407c36f923502ce4e940ca91d28fbf2a5c38a8b0505520a4c5d186df21ce1f7a3dec11103ca1c5434287bd050e1e8429483b989ba2cc2143c33906b217bc4f089cd06564a442eb829d25de20644ed87a706c628940e886af0d2a4ac4143855b0aaa14ac2948f6d0772509482a47a182de129c34287a08fdf541455647bd82221c5434284dd130a1ef41be8bc90dbe0d6491a8167274a06543f7832b0232474e8e98e871cb243b48afc3871ce12f2626e86850e2a26143de90132add1ef638a82a90f7a1b7c5e4832b023235347b890e7a6d239c26a6c29d053229225e4c6c1155a294459882990bf208c42eb85251a9a2c8c209906322951ef615487150f7a2c5452d832b02320a745d1cba31ed91ef635782c306e64af490c9121274a06543de81191cd2557c73d47bd91f62ab459887bd22dd2e8e9b492151cd1261644b889b13c2279450986ad05860dcc4e68819144a1a548ff916f02791ef614c86d91efd044627381108f2b1c040d9405f81ee051c02f43b586ae55c2088c1e5076a2044088852909ba3132088c4a70e2a1a5c34287bd064a2e8c0b786af057a04441be9041063613dc0ad81f10402200417c879310420744a9594271529044615e816f064a129c34b85ef0552261414e81110dbe536c76b836320820644aa54111846a175c0b7832505ea0bdc0e88111260a1e3c3ca95350eda54625d1c2bd064a2e8c41447bd894e1c5434b85ef0d0a1abc15e87bd02de2f241be84f710021ffc4028793100e43ec26e952121ce175c14e823504ae0d0c0e886590d7651742c1937718e5439e54a90e715052f260b783390e2a1a5c1548985053a2f2436f8f6d1daa0cd40ca94ec97931abc3638ed71a9e0b3c0c092ed132f00a429484b8930b5414524490f85ea477417d47bd857a1abc34289cd0f7a276c1be890f144e17cc2be9308921f439c414c4dd14251ef64e6829d0f7a15f44148a2686db026c1b643b58e2a1a5c4878981130a2e0c1ab82bf09ba0ed461f490f8e2a1a5c4878b8f06ae264c4cb86af06e613748f28c4c921f079448784dd179255ba5e5d47717192f2626e87150dbe1a5c2f786c7057e561c3578373257a486489093450b8e091c0b3903725da0b3c8f394a322da20048128a8315de205ca894ba386fe41b2487c7151542204e26e956e876b1ab41b991fe83cb0ed427387150d0a079440884a7065e27b458d816f0f43489c3d090c909ed204626e8529187d0cbe342832f168228a4a789226865f0ce42888359061e0cbc14e8f7f29c243b40518f9f065627823f7c5291661079628881e516822f346318a29171e046454b80a3031e) (ReplayFast.packedGroup 6 0xa1c639c4dd18a131c69248c7a967f07c40b38fe6962b1234aac92269613086c10149e59662213c5bb4997989e460454149118c0636522a5c5390d2a40a2275c2c306de54ac890908885b3279442789e0852f08c4a2340c18a3e030209ec37b2081030635a82870d0a152c2f780c105860a5c30d871323de0b6434f814322b20dc483681f100a2087c192924526d251dc19b806f02ca13ac09e8b15132d04f61b8861b0586404c12091fd027a2a5440c8c7289d724448fe8b3e85b3186c38982c3168a28b408c82d906c641b49b490ed15360a74739429781820b0c2a586b5050e0a5c34f84eb22b20dc48368051043e0c949229369066e4d1c037816516122c54809824118e204f43898b411452481408c8e62962b0da49b48325297e24444ea8119162a2f2c36f8e5b070e39ca5e5d15f1cb12c5674191ff0db239fa584c371268e265c809824118e204f438992051ead265e48892810d3524465288fe31559225673186df1cc11a6e4ea8fe3139913ae060854b066317bc34b835705861ad48ac837120c242e4028934522de528c81b42978182152c1438c7f052e2d14516811906620d8c54d899f058645648368c71043e49149b48b09054e0a4c7398e6906771b7c7384331852e28b45a2811905b30b0c16c8b0906e241b49229369153652fc1498e6a85b30dbc91a9013274a410c7444297933e268416186b50d2e0d5c8b790608183152c34280c1052e1a7c2fa82d91706129c1988b1506560cec1b183691576050c4f281190de621a43d2880705aa548415991fd17190cee34f85ef0d0a4d2ca1c942f10d22e2c2bb87ed0d2a154c1d2920b13c90cc6060829705b21ad434282bd0286296c198836306d2410485a8abb064a07c41008bca86630a742fa934b10d621bc40b872721221ae41c542d98d3e0d9c9a5886b10ce21bc3c987270f56426c215868505b2129ca7b816f0676273414e9471071e0cc41c542d9943e50ec5454297850e2e4c6339335050e319c2538b9301821ad434282bd145a050ca828b0906f6410485a91fd064a07c4a3b8c7a818303042a585ef0d0a0a5ca31869f09d62e0c58a8abb094e0cac1b4860320f221a43f687a5100e1aec2bb89e502320b6426181d1074a150c2ab8b8a89d71a7c4278b3b155a08e430186fb13c10a5e060854b0d0a0a5c44a8b8312222e3c48684a70c1a13ac1b18143132e2e3497d9245275a47b485a901b02ca4a340b3869b21e54a360d980c516be4a3487951ed8d7e47b297dc6bf20da47b615991ed10d243ca275cb151706152c1bd84eb13ca4da4940c1191d1239ec821c6df1d0d265e1bd81430bde1b1429d8fe523fa0b141639497212e410a44cd3470aa913ae1bd814320da0c84159820109d62e3244ac69f0d0a0d9c4278b3b094e225419289e102de54d4a7c884710ce1aec8598577088e2cfa44ac37b028641b419082b3040213ac59f484f86ce1a7c35f832b056a0a9498585a58f5a1692330c2a50cc220f487d85a590d24c32275d0b328ea219a152c5ad0b490a5ea3180c1850e030484082870182050c14b8b8317262aec253869f0c0641e443588670f36426c275869f054913ae15e86b5063e180c27585b109e913ae0f8826f0526296a152c3251fc6296a14bc0c102860a9434f829709d6129c0b794f910ce41e42d485a709f913ae34f8af70472180c83c886b0f3613ac1928fe3151513ae15e86b5063e07c4137829315150a5e152869f13b6180c83c886b10d221bc3cd88070e4e08e444a88990d0a213c19286bb07160e3410b829709d5213e15e86b5063e07c4137829313990a961438c67161228b411c950681830af42a586c50d6a0a1c0a1837b23fa4104191832503e20a944278b93171e24345c680c117161f4e2bd918f0fa62132427c2bd0d6a0c8c0f89041064a152c362828706ce4cbc63f899f18ce28b435084a702de030463b9249231e213c4248821213654342b140c18c1a07f419a86b5057a448494080c123d10a9615e86b50a960dec0a1832303fa410419a912123fa1a5c2f786c5050e0a945c18b93171a129c85988672136149c8558b5e854b4bec4cb84a7054a225e0b794f910ce480a152c1f1064a28a444b8a270c1a42cc43588691042201c426918f0aee4e6c51291930cfa030680d916d054a03024cbc1f1064a318c4c08c610c1a42cc435886910de20844038727109a463c1c5857718be0a3c4cb52fb864a0a1c3428c7f133e319c5168c7b0c1a129c0b786a129f21eec424838b0d760a3c2bb9249132f464c322849520351a6e24e91e68b3b1b7c765454b8d6a0a1c387854b0c36265c2ce82c322b20dc4890906d043e49149d6903f29520abc97d85270d354bee38792fb1f0e0a6458354a98d0a0dc4161906d064a45640f894770286144c8fe8b3f144e046474a459d932e1672840d08117260da455d5463850e2e4c6339335968a1e8451652fb8d0a174c8d38b4525f62c22997c36306ce4cbc84051a7a34e4d2a997d1fd18f54a3699a8866907717d42d7454b850e53844cb82870e1e1ad441d859d058645641b8906d00a2087c6388b0d22021a6c246860b0832152a34dc69b19020da4583469b8d0a1a6c34f836923622bda880c5131f9d31c602886cb0bd2183491a824103fa05e4aae90cc93374cbc369459d8a4e0a1ca71899b210231c42ce4d958c02)) (q (ReplayFast.packedGroup 6 0x129406081110e36102c0b392f7100621b4288818f076643cc54a43b382ce4bdc40087dd0bc6028c1d984bf2419063e088869f054a045c0c7871b081612940b392f70ffe201c400912b0d0a2784513832b2a42474c26e86bb1452289450985770bce1a5444c9158894b044434f840b0e36030408b8511054a48d434d90bb048e02c43ce836909491e765568a49065604640518de126d236c238dc0c1022e063c37d8511054a0444494892b1636143c4f6832b023248d4a7e84dd274a1b6c5dc8cd902f64564a4692368df70a9408881170182404c85c8371274a144434d8fb31cfe0da408c8aac8a1f1a7c5338b1b15920cac7f144a5a3061bda205c1110d3e045c0608a8b054a2cec1958fe315ee144459d8a8b1786287c0518119246a0ece9d294611b610a960c781110de2045c06083570d2e12920c7c18f02221bc438780c10a1e045c1528a991456028c6ff82bb8162518412390ba854b0a9425391b502210a960c780c10a1e0444378870f022e1a14632916510ba1e4c50f8a8b0146555c6ff8af728c248d20c7c11101821a7c5e191b1179d04461528117057604444d0899f18ce0ecc1ab8a2d168a2a6c05181190e46063c63b84dd02ce0b0c34a8c512ab642ea1d9c2a50222319c34291c31901044615d811707660d5c08880c10a22045c19c933710960aa4a7d87ee87670aec1528361022e0afc40886850766470c54c43b381821a141d9816708150ece90890011002200c3c9885f21ce28acaab8b06865f181c3d942bb87661bec15d80c10a222d1419580c1065d1bee8f682ba87670aec060869707661296288840f8dd6438437743b385761a5c8af42bb854a045c060850f20860aec20686c101821a14809921902ce4bdc6b688011006217c8738b071532178c26e905307650aee060850f25de030428782a50576410c08b82bf06c60d3c0b380c10d0a2044205d2f71006217c8739214857703042878e6b20850a960608bd1018213745d14117854a2e0c08b840b0c0617ec30082bb1575102e0608b570d3e0b6684a900085772e345af8fe507ae4c22152c1170d3e0d9c42786fb054a2cec25382bb05b10a9608b879d0df61b141b3869f01821a5c288840b046a178c1529179232e179c3da829d25e64b642068c5e88172a2c4e684a7057705bca7f94f90b52225a152c6f10e260d9c152869f046a178c15d840d29fe401493289db0bf618041bd8a270f4227da15dc2350de21c4c060851106ce1a7c3428a1f057a129433082bb0572102c30185fb0c022bdc6308bf506f61e82205c98312fe178c11a8367283e49943c7840f08161024aab871b17ea2bdc3a380c506f602fc71c47b38b121ecc2a94d4d818a0a12252c4a30cbe129419e8c3f21f61ad4437867d216614ec6304b93846a180c7f18293283e0c943c7953705e91bee1b3869f01822f0c25389ed14ce05bc11a91bd0df61ec42d392b497170a7496c47e78e26179c9fc47a18402111c062863b05091e7608b80c10a1e1a141b386f10e1e3f3c3ce87a1081a0d9c1bd87e70472180ca8092650bbe28aa3f3cb0713b61b4ca9a88548f430d9c63285df0fce0dec57b479d81820d9c378870f0a1e3f3c34f8685179e1b4c42a8ffb06f641e43018ac8822f030408b8bd118ce2e4c516879d15350cbe5e8830f1f3e31dc9d683ab07863eda08bd0250222045c1978b8f01822d5c2ea8b83081a1b044258abb14b6353415485f9046252446a99309104a2e3441794f2865f03045ab8b830d0a46dc5c58511232d045e8128111297a045c40887a101820cba08bd0250182045c3da47a181822c6c3d089eca2f31a5c8bc51b78bb60eac20686090bce4004400912b0fba46dc82d51ed822203042888fc2a36f15dc97e515f8222030428886ea82231c2c088502586be4092880cd4d152e0a4c58250258182143c81290438e1e3f0a812c4dd018220445d190011006217c80192149fcf039c9544e6b8182143c1bf8fb29cc705f49094d958a1a1bba4b8c60b091a1912330c6bf0cc1030626e80c08f5b17bc1b882c3083a54fc0be850d048e091428585210cde12d425b923b28f51a6e34f89e106561a6a143c17d2a9d03066ca869f12e21b2c3d680c1050e2cc44b7832b1cc617bc5418fe315de48d4120817d2aba14b420c91ba9cc703043d68b31065636544b882c3050e1a143878c4f142604643698e6329fa0da4289954115dd265e1b48aee92e31eb40608d9509ba279232ec6c30f5619723d6c0c11b2a1eb44b88369132e0d5c8098b7789ba2bba4cbc4dd1b2a25c41b487ad0d3e03046278aef246a05f48d88c3e92e31eb46ca82bd01821a144b8817d21720d5c26e899692e31eb41b880c1050e2ddc2f7869723de0d5c389901320c242e49a2824702f240dca5184dd12e1312e8db883292e325c45418aef204a0a4c31d8f7696ef1c3c88047ad89ba1eb259fc80728b9225e43390788f5b365434f82bd01820a1c3428b7706ce39ac36285ef1426225c20e850d29ba1c4c54182350f5a2bbc3018fe3052641e4192886b10ce1e6c3d5826f167e542a3d6c36712e225bc34f837b0c1a3d5c0b391bd0f5a43ec403886f28ba42cc6254f57a14e4b8c285489786ce030461f84a7112d39ae34280c1057a36541b38997932e398e34f885b10aa201c7fd90b320f2312c3018aef1cc30deca2e4d958182) (q (ReplayFast.packedGroup 6 0x1b3c42d8b3f185554de34c8c2f29f254ac61585fb14f217842d7553586ce1bdaa95c36f20260b94a73550788a61462a73c66b0cc6539aa82c69f185e19fc21c5501809601242b254ff8bd24fe2a7ec1b913a953ee83591f0a69b46f4149934c985f1a6434b8c2f29f3139c06052418c021bca619c69f24822e8a616cc2d0af630caa7bcc390b0630ba21bc24f086d538e32b90b0a9bf03b4158540f8806503a813c32b0d0e1aea5ccc5f523392e362f180a3204d2dee14e905e96db0da4a0c4b6196c22dec5c684db16d92e1634f86f296c314a45cc8b6129be1a7c37988672136147ca718b84a9e7144c22754e3a2962db2a70c02700560602a6fc529173218045b0c52716c153560628474a983191432485e70e1d003e3ad8789001d447604180b68273033409c911d280d52a673984bf1f15524679984bf1cb552361c38fa4a90317a4a3ec70f0c8551ee20c848d089d51d60589461048e0d4a39ac6c121de12a439a54638c5a50c2a2bc5e9242619e487f93f8a1b7123430590daa37709048dd5439895242aaa17d3c522e950aea269127229d48ee2ee8419091a489c305923b013e40c2a06c40d104d15ce83a93470ae52a5629c8a94a7f31b2ca9547a18d8a1e829ecc3f12a914ac62f692b09ff31b247fc537786d2515a05dc3e7017549262f29248a3871a9c8e145658d4a159280fc5e9203d4cd62e3955ca0b71a3c82d52df8e1650aa965c04925951a462ee857b0d224b7c8c7532f829e4f8a329c5db0ca516b63ff8805107a43ec2d68342a64f11dc22a481b8d2e206a990c57725f94c362f594a28ca70eac329530b8b12155a984c0750931194e23c8652a5fb17dc23f8620a5f7022493552f5874a15dc8bd527381ee49ca82fc5d520bd4bbe2fb847f29bd4b9660a92e389c6301a96cc39907794ad60cf93d8a51b182c23a528188fe1892938c4810baa189292fc5f50c4132063008c80a493181ca0645538c0e16242a984410c8948ee322844f0aee4c828f1c60b23c51fce0a687f2a42b00e4a6a81dca41b177ca9d52058d86180c11c8826a3db1a5c37551e98d06176c2a347b1a1f621bc3d888030952543483c51d38afa3f82547ca8f02de273a8e1c60120f14706301860115b546de1e28460876f17b484b8031076e113a8cfc51115410a962f28699054946160d4902aa30749e49f44a1f8832287a8afd163083a143433481a90a1543d630386b10b1215c2873d06b229d265e3038996a1c30afc17d80ff25c942561288dfea04b17d43008bf89f6f013c02681b29cd7244437945ab90b6215441e90c90b55265e2f289969beb100c24c4d958472208a6b6c357208a16ec8f74d538d8608d4640c409298131ce342918498bf467c4194c49a2da525c26c45618afa15825d1c69f21a92e4e3018b8b90662e0e24e908496ef1a5c1ab91e4967b17d48424abb8136060254ac53b0b1e3662515c6b32a99287e305848d162a38ec22749e58bde36524f0c6b52a2d276e1b586030472497a4e6c49d09ed26862e58288932f162432148238c0a1024411497f882654e2426c5e50aa520a61db83a290233fec5a4930c8f3b15ec42645658bf61592391c2350bc243d237dd09b0e424704a40469ba4860e8a1ddd013268a080a1dcc2c524e105fe36f8f9c822f4bd41e183ff0c89044634a855481831bec9bb86fb02fe0ee41ac82c30222030408b87230d3654fc1b88e63048e0eec05880a31be613744cb8c508e47045c0bf83b906b20b0c1b0811101821b7c36d86dd0d3654fc0be83711cc6091ca3e83bb01621c8c0518df106d21e7234dc11702fe0ee41ac82c3022228b4731869a8f6b02c4a3080930a15152e356867c877305fc08880c1057a0ee41ab85192a7e05f41b885bb0b96091c28f850b016219a433784b5096e20a489082a51fd2507401f89291bea2632205d41f0f1d0ee620581110a3e4ddc98481110a4203041b384dd046a2ee41dc8bec8a1f179c38586e689870cac211c69f1fc50eee2878bd08773178c3d942a5a9460eea0bfc17f26ee030408883b9054a20440bf8a9b202629241b4869f0c0641e443487ed0d7e299c4e68685095e1ad4211854b14a22a4c19581190a6a0eac985865f098505fe1dc8111058605fc1b1932682ff04441dc82c3018205fc05886fb0f6a0dc44bf49839ff61e3a4bfcde509ba028c509472397a231dc51687231689226634f83b2912f0da43019514902305f490c43b987721bec98444a58e9202da1dcc40b109e0a9408880c1077229449bb842394ce1b2425786b5102247a429e84a515250ee6205884f06ce0a94378811107721c4c6b98b970846204426e8c4d17163122408c6c9095e1ad43d0442396822e2c59e43b98816213c37d83b90846102c15286fb0f6a178c34f8697057a2e4c5bb442386f6108a3f7c041007e0bea211c40b06ce08d415285e70df61ed42f187b30d3e044436480c11aca13744f28bed0d2e0af43058423172617345778243142602c40518de48f6b0304ac047b38c02102493247a18d2e4a22152c40b0de21c3c06082a48e3709242e646fb8a3e0442252c3ab078235a2205c111022e147c63942a58a323f0a0c7c5230e1d045e2918111854a102c088869f022e030434282c30df6144438d84a502ce0d14a3092f70ffe200c403886d031e517434d879d07670da4915418f854a) (ReplayFast.packedGroup 6 0x53e461e916510ba44ac5c891e8961f2b8c15b869729f230f42ec84c90cfe30ec61491650902217440b86210be6504c5878c369723094453f4b0f98162baa56dc6c31b292b460e3824890771c3c32346999076416a264cae30b060adc5e28ae30af60adc5ec86970e1e132434c86630c0e15dc2b88e3b15c61a5c28c8fd70a863d741778fc2954f172c22744c995c60adc2bb8adb09922a9ca7c857b186e181c58785e90c8230a423b8ad10a612c3e34b870e954f2e445718adb0bb21af42bd85830aee0adc29a8c6f19162f94602914f10ba2a9c5ce950b088e2c3a553cae30b060adc61d8adb172231bc3358be5180a30e4a5d8167229e217420985d90d7a14d49098aa720a62c3a61ccae322462b6a5f2cae30b060adc2bd8c8b0aee47cc62e84dd187513265c88ae315b615ec2c18577056e2f9438e8c3b18de31fc26488552192452c60291f3186b138c62e4be58aee2e445718adb0bb20adc34b867f0e1e436c61a80c117ca06e45114c35985206e45074be5818206e45f289fe98073e2c2a18f48980350c46444bd9a9f230da5e2d4f918752e4628f82b729f22dc66148b5589c6304a57ccb7321f22baa56dc2b70d2e53e461e498581c609ec4c24ad190ae453a292c4f709f212a42098ba70a4a2e7a563c44716c12ae61b393e895670d8c7fc4a6b8bea1a7c42e885b10aa205c4038ffb0c461aec1c1934a9077449c8cd42b795662b8c34f82b70c02439c37942b795662b8c2ec883b15662b8c8a7869f156621547fd86f30c0616a442e8793225653e415b8ae30d2e19fc8948ab9156a54145688ac714d617a4289923a95732b8c559912910aa3fec87990c910b6201ca7c82b70de219ac333866515722b1c909824102ce422c56d875117c12b6e605871c95ab037406b8258956753e45594acd8cfe19ac7304ab38d3e1a5c55986f7076643cc1b38ae9186a54ac5b84ab3959a1a7c57186970cc62acc2bb857b186a44c40f8844715aa2ba2559c869100e21ac34f867f0cd6198c35d8325222a1a5c410832515662ba456d837116e20da4301879b159a0adc3788ae30d3219a433181f106261e748348c35051e181ca4090dd09b230442718c2695b71a5c34f866b0cc60c6c0f88ad590ca29f2559cae30d2e19ac3318ab2959b2b8c34c86970cfe19ac33194f718722e8c619937710d60c94574882115670deca9d831a926b05e4a4b48cfa19246b23ebd14b093b127492042b795661a7c35f8ae30d2e19ac3318ad50fae398c0be852123821bcc43582b7119e2b3449a893315f12b3634f91c10de621ac89586bf0a6a416ca778c730aee2b3456d953f045e3202467c17d119a233c57cd53f0a323fa2566c6bf10ca08c40f88c81180244c460142b78a6a2ecc574940514fa0adc5f347d795aa2acc34f86970fae2ecc60e837129ae29f461a952b216e2ba23ebcad515661bc434b837129ae145c3eb8bd92a562b341b4870f1f9d1f5e34b8ad50a2e2acc3788ae307562be426e85db188a2a1c50d9001081a1f5c8744af98cc619ac1b891210d2e050c8ac906d05ca087c85c949f268a080c0bc817b0e1e31240218fd695ab53e456a8ab30d3e2b8c29a86970cfe19ac5d98b71183a176c20683670dee21ac4349205100e2d5256acaf915a92d56574837b29ae517461a4af98d3e0d9c37b886b15662b8c29a86970a4253e45d98be70c02354c53e4ad58d2e2acc5b884e717212ace5718ab3229d2ae634f867f0cd60deca6b945d16c12ace55c8ac715c644a434f885b10aa201c7fd90f30de61bdc5b083630a421a7c33f866b28ba2aca563c69f0cd6398c290945f10aa3fec37983b30c022b4428f84dd15a52ae656a8ac715722b8c2ec869f0cfe19ac1b891e1201646bc84583690952059c85c921305ca41b456e4ad5958e2ae434f867f06e2535c60c84392a562b7a563cab90d3e2b8c33f954923622b545e2952b08722b1a56ac69f236219fc57195490bb2466c8f0885d10aa0d8c1b4912b1ff6416c37985770c0213745aa8af915da47cc56a4b558cd6527ca9582e520da310255ccae32252176434f867f0cd64284aa491b116c22d548cd91e110b60d8c1b4880728ba2ae2850cb6721422d42894c69f2a69428634f90a1225247841b38b5b0a4e2d92aa4d0e721e5535e87994d710d12ace30086031565535e403881f15c619ac331879d29ae463aa9ad14f10aa3feca9a553b83e208043ce8c34aa0b17d43018ae694d7199c3328a7b14d6541452142ad81d20ab2a9cc8552a6f2d247fd848986ce1222264c5d925a510de2d884368913431c37b85a9091104b609684c8aa1708e44bf550584821d42a73c5950c9149561d2901e8f031e343c09254a4c71afc300840924c5517e8a78ae2985f1a9c8d84c2b8e2a42b2605c69906f6517ca734be5894e4cca59fc37f16152b8ea7c8699185e19fc6158c0b182e2b8c5f28c3095c753e434c8b3f2a0a2b8a605d4f90d3230ac59f8ae30a4630c41b494f90d322cfc5718c2f0cfe1a7c30193e897cb14ac5f286d110aa4324a1c8529181543e6a8590f90da930ae34c94f9185630ba59fd4f90d322cfc6188c210a52138c6054ff990b6201c42e88210d4219fc33586630ac6535c35d4b3f86f62cfa615c5e114f12cfea7c8699167e29e25b5c60d1ff12cfe61794f90d3254dc5b583670d3e19fc33585e12302)))) (q (q (ReplayFast.packedGroup 6 0xbc0ff83da85070e1c7a040bb85860dc428f84230a5202ec4c5814323fa261c35285fb0f76262480a88c081771eec0a183710586108c8fe85290fa6059c05d88a1115222ac40790f28177050c28f803d08461eec7ae9159017600fc289827b04be13147638e951bfe39040e78841014240d488e40bb9eba416c0a183710586108c8fe801d00e641c41ed87bb04be01b401e80430a3e45642628fe10506419428b849b1fae37fc7ec8fdd1c821a1405d93b0a0cb127c22c4fe188463f843e9505b88461f4c3068fe1834e41ba7aec7bb148314a438749539fc237fa3ddc3710846404c03791590ffa087c1ab83368df703044a94685807a01047ae90951f2d108e1b887fd064a1f4c8ac821f0a520b0c0378337084601b4a5f82b70fde0d5c0b3803f03e2147c0e78a4111de262c45589c10e1e0a4c34286fb04aa39cc3dd8c5583120e42520c79911c2315447647998c060da414987992259108e4b188bb084623723e9c06d06e21ff4161814324264aa43e9493585260a7447447d380da005c293905a839f14a428f81cf20ca1f4ca7c8a748fa70b748ac83710ffa087c19281f10d6a0b0c890869f0fa648dc25189352ab642ec0bd916d03fa53e44e38a4303720da4467929e926b01bc45d833723621fbc1ab88cc8fa714ec29c9335118a1f4c46341cf839e0b760608a76839f1ad4334814306e21ff48ac821f056e0cdc26c8165275a0b0c8909245207e147c83281cf05ba06e479783691e82144c34a86e31c76404ca488a42839f4194389870f0bce073c16e47d7a2b20dc43fe821f02861ad433486db09b242e49a283bb02f624d216ec51f13961a7c29389c70fae27120e7c1b922b20dc43fe821f0d6a0b0c8909069039e1b7c8ff806f0fde0cda0e7d15906e21ff410f86b50586448468b86ef05ba3cac91b9251268e0cdc1b48e5900de556c85d817b22da073c5208119148541a636c86db1e414196a7c8a7ea0b7031c0d950539e561b7c78c5033877240ca805c4a923693fe62ef86810afa4cb48b24fe19e8206240c28e95250a3be27efd0f316c13e566fe8ef7030e3a4a6cac6011709354e209919c94d7174c3408a6b0da932e60dc941899030104a224271846209c2639c5e106d20b5c915417f82fe3eaa635c3871f6930e607480f1257130de38991629857491495441a1858648d41208613040247f40d0828c9823219c3d58c0b86ce4ba232dc6c125e2196c4bf4be78c06218a5f2c2931f0d2f660c48de4978b17542fc829525b6532a2d2c7a50b4904462c4811097231c2c42545f18d5217c25b8d2e9203a470a3d8c3670d4e12a40b784fb0f6253d2587c5350bb242948a746d78dae0d0a57cc53b0a721652431c86315f2194492e4af9a0f219344314ae39616080a566c80310da201487d848894fb089c0f442c9859209141aa49b5a86245d2177c60321c60bbc3dc864d25b91d06206874092cb106ca7f490fa15a0aa23dec7130dd9169e8648ffb09f213dc2d3865720f11d0627c92071fd51a5e10093388ccb3fec86484a92a1a42122f8c5fd20c9151604780308a4b1b249a141fba1f607ea28dc65f0cae193c1b3927923064a2c36844d3856e010401f82f885cb243c15bc2b70182139c15bc2b715c614d433f82e50a8a1af42ec8525229e217442d8855100e4324295837f0a5217c42698bdf2a164ccc56e8657159a146a269c4e309a517c65ad943916c9134e2a28ae305ca2da48a7885b100e217441082b70a4a176435e85350cfe19ac295837f0a522f8c604950b0d462b84a2e84d28a4b0adc2918659056d146e606857b0bfa3fe2269cc230af63f82264c52b16b50b961728523056d0bbe8c08c6b21c50b9615b85f105ca2b8427184c885cb1a5c26985130a8a0adc571867f0cd6199cac3921105ca0bbc0b38195229e217442a885f21921c943b6851b1406305453a81b91fd614c4aa18f151e0206345d4847707061ae41278cb88a37472427c8525080e53fa269c5f10a36134c57345f18a8a0adc57185f10cb3305429492e28be3176429a914f10ba1af429585290be208c44bf8bdf09c62f8a2f8d2a314ed151615b8697184e14a42718c108a370adc57185350d2e17442c1851b0bf2151460e86c114fa08c49ef84130a562f9a2a2c51b0bf22b8c2c1867f0f79146e28d861b056e1a5c3318c2b15d1146e571861b056e1a5c8a7885d102e134c1b98a43262e2b9438a8b0a89a70adc34b8663185513262948adc856f0adca7c84c9136a307a264c2b729f229fc34b8c3d15c6453c42e88170a362ed4264867f0cb217c457582310a8a134c61d45f1856e53e453f84c90d2e30f4571914f10ba44aca2681d1102e146c5da896512c619ac33386650cc6404ca959235039e0dbc12082e5186e0c7498b8ff9020a30ec2f890970e81196615b869729f230f45078a7f099219fc571914f10b6201c42a8b49219217643358b73046a05bc1a0834315f20d8c32f865928ba13ec61b85a71ff126d628f8b708a8b176435e85352302095442e809f225625fc2a2925517d1146e15b94f91852138c609851b08f2149c5f4451b95c619fc15b869729f230f4614916510ba1f742ec8b0f136a54bc5f48c1f0a362dc2587c69709922c3c2158b910a322f145ec8fdf0c7a3f725ecc63b0c7e3f6a5e2cf911f2e18e47ca4b9189922b8c33f82b70d2e) (ReplayFast.packedGroup 6 0x1f5c2bb85b70b7a190c33686790a7e07a481d822506360c7c0cc8533a6ba28e2200c5bd0b6e15dc3eb815d0c86100469186df1a5d100629c8a9f0802328c36f8caa8803094455741bb8fae16f429985390b6e14ec29f853d00f201dc03680c903d21654200883b0c8a03ac24a80ef09220ef49e688a9135a320c54f8c7717ae2ffc6a3857f0b0206ec2f185fd0812437c99a875d172a1b0c11a88250fc2214c629813302863254673825119c522a629c853d00f20ef429f807703d214ec5518bdb135222a464d80a309d522a62a18ca4907701e429d853900ee165429f815d03d21f5c2de85c50b6e03a4078864110764df49a08bdb11521b7c5e585431ad12f2e6958c9b0862349241dc7d700f214ec29c80770b2a16dc2de80f10c8203b40ae883b14d34e84688483b8a7214ec63b81b909d5100603c853b0a7201dc2ca815d0fae16f42db840101e20644320440180f214ec29c80770b2a1f5c2de85b70c8a354407784011a322a6c0dc89d28acb17142db844f270602cc6a344018a7214fc03b80eb03d22f2a0c8cd930dbe35c20aec15d0fae15940c885390a761004116868524a2360c2de85b7107510062de85b7080208a4a3e4401a4a235c21adc5390a7608b46ac419186b629a40c8815d0fae32340748ead297e48d41af435b832200f499a835f02ba1f5c11685bd0cf214e42db853f0cce4e7c34282fb272620ea0c8c15d0a7214fc0c8835b066607a42004a698aca35c2200c15d03220d6c19985650a7214ec6bb92511ae21654342840114d135ae6518d69086235aa534c5c50b6e114c29c853b1a46328c6b48d6b086229a41288d411b074f946b94d7783220d6c33c8667227d356620085949aab363c1414c8ba70233721adc15d0aca4e7c1ad8d70832306440ae832519164cd429d89c113761a248c09191231d351e64c8d0d04a23422678c53f0a7a01b4ab6419191a24cd20aec15d03221c3c9ab4c858442080a0c8c5650fae064464249cda1ca33320c8cc4919e219e4333948b06c1057629d853f02ba31244e6821d0406351c1af81912469351e3eb815d0aca32166b8863b1ae505764e6866d0cf2351c18e815d26da070403c80771909351e18989d726e534ee03c807715f133c63eb85bd0a7216dc29f8a3314fa51f2642d10f139a0c4c3e949a99a3e150c6a3444388860ef22b2c5770fae3234642853919e21a044d4866d0cf20a3c54f918110c21c9c2b2821d06361ae48064565935214e467889ab0a7e07a42b2933506bd159633c85390a76199c17a856506563562678ccf10a7214fc9c98d551a460d7c29d8d3b2669355629d8d3b266a26a46788c4906be074429d86790a72199c17a8d590aca1e449eb4cf199e21f5a69dc57b137532961288ca499e315dc646c5b70b7a51f2551c57b154526a62bb85b70fae16f4a3e870f13521f5c2bb85b70b7a19045198d330a864e8c6bd49a98fae15dc2db85bd0e1e1904114828f190a14e429d853f135226b4641857f0b021a046468d830abe34ec185820304f633c46648a9f2302218439383251ae6494466e80f7028e04bc3ae90df019a0e42646c53901e208a433686790ce614ec33383fb135e4e3c8b94c8b8a7226ac99a4c87a286453a642c5390a76321c2bd8c8c989319b433c853b0a7e0c7413c9266987b4edc6884bcb9a62094465647d78e261f5a5bbc37b1aed2abe6a086df1a9d1f5e29c853b0b1e1f5c5578d98969b34cc6aa8251195d2d2e1108b0c968f14e429e9466955f160c29c853b290528e69f08d10946714e429f9392939b19b433c8952931334649f98d0c8faf26243898539190a14ec3eb8c8a931314e429d858e92a70c6c0cc831e915334bc2a18d78914311541e047fd820a4ffa3ebc57b1b311f4e2de85c720ce2c32342c40315f115965a3857b169513ae519857b14710eee2dd85c30c850e76306906e8507030461441cfa1e642342b2405f80be073c1b887fd02c602ec8ac821f0d6a0b0c890814306aa1a140a0824709d5073e1b887fd00be059405d91590d6a0b0c890851f028605ec0bc84eb0a520e74141916d03fa073c38783bb01821a7c613879995c210e634084388777144c7e78f4106d253f20e7d159017605ec35a82c306e24484141916d038a07f425187fd043e050c02f817909d60eec1ce816702ca01d419281f10a3e52fca2081cf0f3227543e980c103721b8436f87bb9e023c341288dc88dc33c0c6e582511e210a0e35a814300be01f41b887fd22b20b0c89080bb02f605e4275821f0776059419a9335246e136429391610a2e52541b086e10fae1b8c9fc828289d71ad40ff8c48873b0dc43fe805f066a456410f83bb0a520e743668360873b45641b887fd043e0eec0bc817b00be058c0b2833500ea02ec99a83250d6a0b0c890851f02861b2c3dd9441039e22840fe916d006248dc26c86e10fae1b8c1ce84eb0507164414148a1a97e2284a7c8a0f15d630a414981b91e21228636f88a1052627545578aeb1d1604645e548a1a9f2283c61481b91e191eee38787ba80bf1ad41b882c30a3e45643fe821f066e02ec8908b77056e4794aad90bb05c60b340a18529032a144c38782831d2a3b1c756895300bd203e7a0852f1fb90a0e1418f968fa72b9456f85fb0d4a273437947bb987a2d342899513147d0a0e1418fce8d0b484c16482028a2f)) (q (ReplayFast.packedGroup 6 0x14e429e83c108921ae465047e98a7214fc10287e90432084c0f48d208fd3358410a82111aa228cc69840ab99da314c0cb88a9135202ac6c58d61012a034c01a8c530a7214f49be83c11c7601e403f842b1b02012c6ac87e926be122c30d82b08e8b02546298189030a336c3a28d048157025462986b9015606240c28cd10e8a33e2055cc53032e22a435c8d5d19da0254069803502ae26a46aa8d5b00964a5c3f485390a7a4df41e0807900fe10ac055848b053a186c1588d3c99e3335c9428d0099db0254629819711524eec29786b91ab933866aa8c52999b02540c48c53032e22a406993fb1aee021401a85390a7a4a5c39d8d0f014d065e62993a3032d32969de8d1d1a4e131c1858ce29143326c9de8ca0832f314c29c853d0b6e065c2e288a0888708641098d5d277a34aa0cbc09518a6110c0cb80db1b0d065e0cb8d93199a14e462986771c7619b46bf8ca51a06041426c8cf119d9329629c8c53194a38ec6bf804b19b200dc2218d87199a02540ab938319c24afc94b8f7b041a357c1858d3699db14e429d8a170af62852670cced19e2446a666cc53194a4df403c8095288232d6681818319b13296652812b196a0b8c6b74c7b809e31ea65ac1972712364a652ccbb18a52f6e06c80d3193d2d1e02580491a692a761028b0d1a3927e6a9394069313036c9fa4839984615ec61047f381822ca2396cd051b1633bc41c825da80236020ecc63f0e2902566298d130129065e5a38c5281fb03ec3f9409593f2314c29c853d196a519c9d18d19032e34241098039009a010c68a83f5012a1cb46868d2501ba09743be910d19c203f4844808d1a8e0c2c6858bdb03b109764e68cf30e76345c29c853d27860f0464c842b010a0972396c53d1a2a1cb406b8c990a724f0c68b47d786ce2d82396c19704f6025468580491a3234541fa8d09042600e44c4872d0f1a342c68c82130a7238ec3eb9246931305349f840959a3234541fa8ccd194a326406b898902a6065c684827b1a16012468c82130072010c29c853d0e56446404a8cf31a1e4c3a04ac27b1a16013429f853d012a1ff40188ce101ea4b2a4c4cca51a32065c2de85390b6e14ec4c486451a8e2a72687c42b078106960d28322994b48b42248d16832f34640cb86b91a1d065e9ce82e11a21064e116903e821f14fc29e804d011a00c433b8679032e064c0874c8d8b7a16dc6bc49f998a627e46528c8c9a274a9c9be4ce7828e49ca646c53b08b6413c689845d1a6527e66468ce718a64e8c29c853d18a6519c05a85bd0b8a355423a8d810a7214ec4fc4d798c824eba6bbc5391c7635f2673cc8d016a314c2de85c50a7214ec1e28ce7168e4e8c23a8d8b13f327ec2bd89f88b2714e429d85929ab30fa47af4d33a74634522c9c63d0b25339e1e28c8d016a16f42e2847708ea339c62985390a7a519c29d89fb0a7227e42bd8d1899cf314c6738c8d032a314c1e285c50b7a02d423b8475110e010c8b48d590cda02d433b8667110e19e402186731a6535661e2866d0cee03f426c89f513e6136c4fb4cf1898e33b2646cc53191a33c46ac93cf1a2d356629c853d1932214c688853328ce349668786b91a3133c66468c531a4a33c49be807927b533c662980b50b8a171c04e80430cda19dc33c86730cce3564087917119e235a603381c09ab302d4021804f2275355629c8e3a9a67066c8b84d2598a6339e07381c1197701f49be44438a7214f41ff8442994b14e4629853d254e0efa2a2c5390a7a023c22491cb062d041602781050a8932360ca8d111a2e140c68d8c838dbe144a3a2c0ff26fa01f409240a58e8a0292638c66d0cee013c02984d898a735ec6298c7082ef1d940bb4c538a4635ec62985131af131d629c853b18e931ee07e908898e31c3c629cd790dbe35a25ffc66d0cee14b40d684d897b70b343c84bd78c72163a5e5c44524d92e569e28c88939b01344e64b77a9f213c22a2c53f0a7a00f42a2427b843a09ec5864aaf811a45d2551c7c121652a7e06680d9197529a61108684945b0134028828c8bfb17f402885bd0b8e0dd488385fc93bb473ca0345fd8cf217f24e6c03f0a7e14f404a80ff006126b66728cef0abe33a23ebc7d71a2526a61fb924a915314e429e937a90fb059482647d79a16157c68c45fd8376484a2b2c229074114ce171936886b736646bd85431a6506ee0bc817b211106660d48352832350f4644415d8fae06ec0c8815d080215fa0aec7d7032217f40cc81bb13a610040ae86391aa23464149838716ee27720aec53902ba274c3eb8a2d0b7a16dc29f864514fa14cc1ad85650dbe30f2429c9cd107706240c28cca8a671f5c2bf853302b917f63eb81bb080206442bf815d0bfa0a0a2bfc5bd0b6e190c323935709d708b4342419183321f5c0c8863f0c7a3662115c22b15f106460dd8199080235540ae87d70c7606420ccc7d7033220ec31f853b0a7213ac0dd840110fa15fa41dc53b0a7213ac0ae857703761f5c2de85b70c8210042fe857f8a7214ec63841998a7605743eb85770b6e16f432181990afe06ec29c84eb080217f60dc8a688aff15ec63d4401a5524dd20ccc7d70aee16dc2de864503760664200857f088a02ca2bfc1bb0332100429c87d70aee16dc2de8c770c8a19e429d84eb016651040dc848d214e345c29692a9033e41b20ccc53902ba) (q (ReplayFast.packedGroup 6 0x1aec98e8846916f22ec3ba88f30d3e44a48d888b52a82230234cc8c9117623cc2f285e9118a22dc34c85770af6253e22388c691e723cc48cd4f9117523ce3ba88f312c2253c48c884f0f16240a4a7c8f312c202ec26e897691e7253c652807100de23cc166833703ae010464e832b1e953276020832b1e9e1b7c7a648f98bde00f40218c9e91e732742b288f311f2404c47848f98eea1a7c037806d00e201cc1b386f710ce1eac8de8167205623e40b7887a993b3274a7c8ca699533fec6ca4ca791ea0d5c4844c9da9f23272652c59329f2256264fc41d0a1a115a4a7cc9529f2164c4ac894f2a82327448447838d061dd434f8782993b1a0c3ba869f0efa0d9c37b8869100e1e0e35d918f0aee1e0a4a7c8890b2625642ed8775129e103464e8909202648d405d835702ce252c45d88f50cca467405181d70f1e16a412d4c9d929e2224206816f09f2200440287930ede43eca8188ba99370d9c9cc4c95a9f22582648c4311f5931a61b0932898a723f42c1890097b7269c2c189bc97af10348ce4745864a1d125a3c04722fd26e64dc88c711fe075ca15469784821a5a54fc65721a92a7630091aa935b0cac98349a98bca156a4c4c535223d24e634086d310aa4324855898109c625a23fdc1b90ff650e2454c4a925e1211601f80431089228672c95451d99211679884bf1cb11ff67788f3e8ff306e46e547ef9b5e395c0c28e4c8eeb1dd43f5d4f912c51fa61958fa68eeb1dd4425478b86be15923bac7750182139c3ba47879226164c48c4783888e256a3bac07100e61df43ba870b0b26257c4ac85990d06160c2e8844712b61a842f99307053a22ea3bec32506561d1447a477592c21a04294852b0a46252c49c894f2676178445d4745857a134a396c963017613744bd40a58106032c052911c8e331ad415b82bd0a49164e34a930c8acb0adc15e87ee83b7014402685cb0b820a32054c0d504a2076c3c1877d0f6e1cec9ec800d01510fe61fc92d88a8b05e41659212862f00d402293a683eb1b14365835c834b03045024139a9f2278a08dcd4f019e3312087c03d021d016e25f808680af19b433b84d907f64e2a02ac05b012a034c066813900aa4f1c648848b04f632b464e8057194e0e542af811b192a069c64b80fb034a0f2c3b09394834b015c2638ca68237015406980cd035a324202ac13900aa2abc4c44055819a015409c848b023633240b8c63f0ac9046e66386b919790236233811a80af11a408d405580aa19b408281390cf209ec0d24055809a00f40469089027209ec245853f0a724e4c02a80c90cf20c5c23680c704be211402b811b027e03d404a85c50cee14ec66f8ce319ca33a44d681f703860e540fa8b610a1605c43c3411b8a7614f4260405782720234064846d018e097c18b804d007a422407a827b091614fc29c939300ae01646778d391a0a34c463d8cdb0306366431f854502361d343c287768a8b14fc29c939326a64dba0b8c095007614e429d81c30a861c640b88c688917100c2c9431782720234026803d211214fc29c939301ea07dc18b4443872a0f221e0c057025d0c5e09c827b00ae01640648d2f1a6e070c23680c704be065e3c5812e8273036406d8a9f17b6352c04681f71a9d038e29c853b17ad02ae31c849e812b314c29c853d28ce314c0cb85390a7a4f0c0718139062e038c04a82130156081410b844300b20c2c1e044438a7214fc0f48d1e878314ec29f820304be09ec1e08ccf1936338c65b911d206a4faa1e0c5390a7e07a209cc2050a7214fc0f48d1c812b0c5c07180ab18a6065c45480952776336c09c939d05c235c209cc059012a314c68e8a9d1a62097c107830b1aa233bc13d93eb198e1d7409c87491a0a44742a28cac862f038c0558c53032e22a404a85390a7a4f0c9de81631c763474942830b062e4eec65687450e590c5e9de8d1d061601641098443193632946718cf50a5e061488d40e398a6065c4548095062e025407180ab18a6065c45489a919c22d1c3f481570a7214f424580370e5644641e08c53032e22a404a852f02ae10ac2248ca9031233343fc81a71985122e04a80e30a5e02ac6298197115226a46708b4702ae0c9429c853d276a4f0c0b183c119e22284654842b090f1cac88c8cd081c7314c29c853d1a1e314c0cb88a9012a0c5c0cb8c53115226a405587e919c2121c5a3809502ae0c943ba87fd1142038c395806122321fac668848b19aa4f2467f448b9152327c0b1937d19e24a1403c807f0916186c30f82b119ed327e66b8ccb08ba069c65840e3968e02540ab8325114201843f580e28ffb4f3c6294775832e314c45489a901561fa46708487168e02540ab85390a7a00dc030872f0fd61dd43fe93c301c7314c4548ca9194e122c22e861b0c3e324464f80e304520ac23fec095031206fa243cb47012a055c1928c531152010c29c853d26fa0f04035807d08924f1c450872b00c244643f584871afa32a46688cf11a02062405387f9000e330c26387fd19d533460c2944e914300dc01c80351142324a5a3cb4706164e42650c18319a10c5e0648989278e023418b47e998a614e471d809518a6065c4548d8b01b64eec0ab89a91b02012c3f48cad006a1d149d947e998a64f3c0cb40ab98a6065c29c853d0fd202ac65093c31959334607c93e29943314c0cb87e90156) (ReplayFast.packedGroup 6 0x21dc44e8873114e160c1498f0e83cb06e42738888803301bc03681e5038212ec89b8357007a006400b88d5121a22d443f81b90526155c6e18181014623e4483408b811612ec00d801703ca0d5c1249137056e0e9c2c986c500da01c40398af90b32179c30485590a1d022e1d381e5097644dc045806d056e00f40218073046610bc2da86150dce127c22c8510885f53441d341e5874e173c32681e50bba148c21745dd80e6164c038859500de0cdc366878711e22d8419585dc885f01bc03981e50b2601c43268595003612ec10183a70d5e173c19b806d007a005c021837f0a5652f43848529018e0abc24f8459085e0d947b58aa488a319acac241e583ca08ce29183a683cb1b7c03780730b9e08cc1d3870b003601c425d864d04060cdc036803d00861c8c24f845106fe0c840a181e5085d1c8e29583a68c9b0e9c2c9801d00e6193438591a30e461cb629583d88e4714a41d341e58066079447a895f0efa4a42326cb3f074d10be2c984bb11ca234c46a88df11c2235c29a8683056a10ba2eec57b1f61173e038806f066e0e9c2e786db0976006400e80710d5e0b0c1b9831d06362c3481484cd0a4612e22e7c07100de0cdc1d384bb00361abc8fc82c306e6183c98f45598c8e21442e64557807e00f4764442f8d461cd2211cf130dbe3c521d3c0330fd50dae15b92ec84e300cc08ac72d1239022e2f386090c8500ce13885930116045434f83a710d6219c43787930f561c9c1b48033134a0dac48a8239119246f4a2388a686d700cc0458271022a2324261836b120100ce1388593022a00cc9bb84230f0e2314261836b11f9108e08a937706d21a7c1d3886f0e4e219c3d5886b0f2609c42c988c5287622721d3c3b302290dae1ab856484e300cc04589bd022a0a64138433b830e3b62138c033119a1a7c019808b137a0454301937709860ecc4d3890310d60adc40b80410086528c2ac85cf28b509be1688dde846f0ad44ed408b9232045401982370d3e022c48187451fc5022e08a83690c06246434f83b310d61e6c138886f0e4e219c3d58237097644dc1498033007e00f42c9808b11fa15941ab889d0f0e0e3c4d8833b237a03343b98dac811704541b4860312321a7c1d9886b0f3609c429a85dd200a022c2f38231052609bc43787270f2608dc25d913700de01b401f807100e60e3c12c8257019a0dac7348565031221ea1b5c03f0082010c038807306760dac7c58c03085e3e6405387810e7d0dae203803d00861b7c22b8883085e1e0a19dc189067639ca11bc919098604520fdc36b0c0607ea119c07100de0cdc01f804311e21fa448441fb83f6210a08ac4bb29f22372031c5d1007e010c31185431cd900ce25d80630bea108c326855711ba239c46984bb115e408442e88170f2644ac438806d0c3601c415585d30d9a00fc01e803300820a7499885b30e4615dc11b823310c623940eb8ff3207a373472e83a728a2045439b48e7897622bc15b88c711ca160c99848638082010ca8f472389760104021862322b615dca8f88e48c9b19fc3458689118e2562211c4230aaf0da434080630ba6469a211c0630976235c30d86cd0de201bc036803d00e201cc15788af10f20a74051870d1bb90a9634f93e881770dac391406391ce02ec2ef842309760104021806310c60a942f28557122623d446e88bb0ab615dc4ad90210d3e180c55993e8854b018c05d84bb054a234c45788e503ae12ec45786cd007a01046348876854b108c45d806308462564118860301761afc037806d00e201cc8a78b0f10ba44ac15280a3085e3fcc43d42a5a29e21743c980bb0462177c211825b03ae23d2031c0bb0856018c32686cd0f15018e0318019002e0074152464d884612ec46e82bf09a60c9405d8923118a22747f180a30c9a0952491c369057e134c1928423190e0a4c45d48638d1a23d205dc0bb084622ea391c23917cd02ee21180bb056e248c46389590d1212ec46e829306d21c8c6438909064a0afc26940bb8bc2108c25d88dd11ea180c118868d06d2218c9f489090d4e02ec4a548e78846257a26ec5e51225108e21184bb1b7a1a2c34f8943057a134c192892f115e17848c095150d9e216c30088e7100e236c35d84dd0aee47cc46f4943925e12ec46a884f11a524be34f84bb1b7a53ec9154423925e12ec26e842311bd24be8f888551ff62262489c04100864c2a47fc86b102e497a479c8cd0b262312463c041008617b42ad483d8bea188a3c1c0431f121b7c7bc47758bea424234cc28f20e112ee25d88c71226216c403877d0f0512ee46386990eea23cc34f803d0086244caa491b110ba21548958ffb1746365425d8577088e26cc4c38943203e24bc1d584dd012a3fcc4ba871911fd12ee3ba88f30d3e244c42a8ffb0dee0d8c42d880710ba44ac46386812a9214d434c86cd0d7e542435d8325097620f4159945d09a626e2489c8f310561a62463c6990eea23cc340869f0d9a1bc4036803f008601c48c0885b10aa201c7fd8ba321e6480c6ca836306ce231c2bb86bb06560e0c3be8913129e1c3415894a8929f17944a749139226268c34b8940929f01040219565256623fa463c0410086111c4d989a3116f17942ab469991e61dd434c8a6b0aee15f44a746998eea23cc340869f0082010c4648699116e23142ab92b30aee162445988c70656)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c7fa4031802e00c2040c0170101152e363854a854b168c2d482a48ee7185c30782028e8b212c571473f829604ba39ec369197119d615b86748e6f012c6ac44378b4610da32dc0490cb51936305864c8e6b4d9404a45db8d9646ea2a4c5db0a9112ee30b84ba88870f94221469786de1a5a103c2070eed1cb606694068e4714f44b246fb819644720a0c2c702811af615b91c48d130adc39e42f5856e0bd217dc2b705f50bde15b82f68ceb0af494d4663856e40da32dc1c3242916ae36085aa8c9b106458a46338bd2287a318d4f925c9154e2f485528c3b0adc87046158d1a2d0a197c5e5065d177634388188b9f175c98245b38d8218722ccd525290d00160a680048b2700ec973458b8736519a2b8c4310115159679283851f4112ee162837f047e07f425d828c8ab70d5c80945599746454497045578146371a17cc2b705f113760c1815089a71fd45bb44bb8d5e06b4191449b802e0ee485a4487802e414486644518b164512217c017281d0f2601a8486874f03344fc400d8e921f4405c800d07910abe266867c84f30e541f283b084e30fb401d80db02aa1caa135c03501961c7a130c6b502861362119c07900ee165a08ac32123d60c72083c0c50c3244e2063cfc71c7211747e5408b81a63342039c26904ce3da2038ce2b1c46099471c406f8bae08c414a825680db005c33a90ff219d018e74181891bd9010e014802d030101060208f2f07063c5a020c389291900fe1f783ac807b00e490f4033890211ec5af401d8b421b5200dc31d04f20c7a00cc017009e449200bc01b002e00643c5401b80361af400b82b7006612ec037806d007a010c0388073057e134c1929137003a23bc46888ab0bc20a4c118803f1316010449b88c7135e14d434486d110ba21843c9881712fe1c9c12c82571292407c4df85f918aa018a020c033003a22ac00d88d1097623bcaab879310ba400a01fc033003a147c4cf896309b625ea00ec01b0a56148c02f801d118624fc4c0896f0d02178499d401d80de005c039805f057e148c295803f09a60c9400d84bb00da01c400e85e1105621744308727072206e443c8891110a08c432d403f803612ec295852300be00742f0829311be236c45488e0803b006c45c88c1117e12a449c401b8032325200bc0190036005c01f8577003a24cc4318bda803b12ec00d8017022a007402088d71262247c94a85d310ba205cab9847f1251010601f85770036218c02088c90b062312020c03f0aee218c25d801b008223a42c188e4808300fc2bb8863003a01042fc868d022a16cc9f6894108fe2632020c03f0aee218c25d806d00e2006c157801d003201044d2893506c2041a01fc4bb00da01c400d82af003a0064037803f119224d4045403f807e12ec036807100360abc00e801900de0a64045c33706561c547ba403f8976006c08a801d003223b447488db0d1a17dc99888ae802f045425d801711b6006c4a285f90032251c2ef801d252a0a6442e88170c4a120449f4017802e12ec00d88e90bee007400c88ed0d1a11ec2d988ae802f08cc00d801708f2264a00bc01b003208cc4de85df003a1a3435e860500da01cc08a842b0936022c00b84bb018e01c401f8cc122ca217442a920d15b60abc48a8e2906e6098471b403f8466006c00c89bd0bbe007434686bd00da01cc08a842b093600fc134826b04e2208c42a86d084e3006c25d806d00e20abc6a4403f803600644de85df00da01cc08a842b0936022c00e806f007e00f48ed891506f2229c6f78e8503120704794423380da01cc00d81150856126c04580170976031c020847b046634a46968e2104e20dfc7aa42718baa09a4135905f104620b2119c01b046612ec036803f00e20abc14c8e6e8467007400d84bb00da01c41688233055e0a647b7423380de01c419b41e58b96114a08ac52b011700cc00d89bf0032270425d88ef003a4a5442a8b49284209c200dc01b003b00cc48288fb09c614a447b401b803200cc25d806f00da01c4039801b11de27040458577003a26bc8a788551692508408a408b803200cc4e0832b0d1a07944d584dd0115079600c803313820cac34684bb11de453c42d8855100e2d2435d94210d46247402f897a811700cc00c89c113761a84824401d8082010c45b401b80e201bc19b808b0d1a0cac00d85d9229e216c403801d0aee1aec32b86a30a5614a4291893d25e225a200ec32b0036453c42d8807231e00744c7852909c625d200dc0410086006c45b898d0a52138c4b9401b8656006c01e80430bd217943188633125a3ea46488de2803753e44ac84dd0976006c020804300e201cc101859503ca156a045c07100de0cdc00c84bb00360104021808b134e179426e855b0406079633184508117006419584bb11da01c403783370116233200ec6ab0c12007403985710a521cb2045c4bb00820a4c0eb91371e8500660f28071003215940378337011600fc020914c83cb006437d856509ce23d2045c019074e164c36684bb00de01b403880730e1615942cc82af066e022c47988af1166232419582990b063dca045c01900e20e9c03985930e16166425d806d055e159449a8f8100de0cdca5a8c5280330e9c2c9806f00da070400c808b0e161b7c37d84bb226e00fc0f28233108a237445d836505264d340b39484846701c403985990976) (ReplayFast.packedGroup 6 0x3ebc1c28f40967b03340698da8962b06246ee4b0f9e7a37f40c48e928abf157c7cc4b0d9e220e147ba4ae38cce19e433b87e8929703644a54adb830e37b24b7c1891b81157e7b1855f1f1d256e4b7895a9487033c5214ac1807600e47ac4a2994523c82559c1831d012a9e0c28dfa8c3f3774700861f1bf9262e425898a935f39cc74b861f1d2522864d788a0954b3bd474881831e7526fe79e8e9303063bda039ce951e82060c77c407180e601c44df8f8495270d441af4a799ce6060c76c4a6b9d2237ec0c38ef4949f0e247904a47883217bc22a4a43829600220f2c5bb03c9107e20f809c945b0afca3a4a299bd2061477349f993f23c3250fc447145d214e4298f228e9b1d3470449f99bb6062473849dd8b6e171422749c187063c22499c5b70b8a115a165d345059624ca1a2c34506bd26fe1368f6086370af417b41c9a68e072418d49bda79634424ddc5230a2526e630d8714929f011c4a749b3870e3e8a4d7cdbf1c9e06146d848539bd60624740483b90a6326441d8c930306325a4d5cdb90312391a4d3c3891bbd01ce0398070934b39f40c18ee49273160c2be8bd291d31b1c16785231575239e30d88e711d211fc4f3474d8312369a243c9390e990b16162848693473d147b682d11cd1210e1b9922284c70a64421424daaf61892052c24d04c602924cfc97b1cad263e0a78ca086030c0433e85c7131d253e025894e87434a741d04993806e00e401a8daa931f0a24586498d8b762a9a4c5c6af0229262630f8f3e92ff011c4bf496f81b225ba4adc96f01ba256a4c3c0390a860fc49b3498184d61d0c937497f80920114705497b9e260b4477e43cd8abe0f324bbc1a309b125d62dd823f0f8515c676c8ddd0ae23e2a179c22304520bca4b2c9651c2e032c6e1497392e625d406b80d11b3525d66e380cb1c3525ce06980db019a36924b7cf0b249a38a24b4c22304520be24b2c0d3019a367a4b1c29d0532291a4b0c6132a65257e7d683891e7923b630d8ac111da2b224adc0cf1c3525662978fda929f011470648e584a223924a5c0cf01aa366a4a4c29d053222c24a3c53f0b6e19e43e182f8928b09941348e0292871d3c13849418bd251ea49fc841245e017249ec03b233124e63ab93ea926f1c04387474b8b6e1714229473b88ba35143a58442814f035c38f872f0e861ceca258479014d24d649a8f71041e3d3249ac211042a3d1a13cd2a104f11d8607f8aba879b131c9478761079924ce8ea80308fdf030461247a98f521fba004c267001124c60c281831b6524be0a68404925b3f746ff84311fad24a6716845d1f1d248e10882151e910cee19d8ddc91a70ffc25042a191a6365214fc2a1053d247e14e8a428bb717f42ed44338baa205c3ee843325ea188248ec6932415246615b853b0d664a22217c16501de10ba036c67900d924568f390572435244e36f8ece921b071c0f340fd87e653e407e490982a6055c0ac8e548003011c14580b900021c7a0c9c05307fa064a201c0eb07fe514a055c4030155241e2a7903a920b0adc8df47b1959a1ec2421c3651085240e0ac81570719240630c94d491fb16dc37348fb846212045e240c58366031429648f98a5e3bda47bc481171923d678b852f1f59184620c861108e923ce0278051064123c6028822101011f7e7dc87df1f7d23be888851088c7118c78c48ed960a11ec56b48e9890211e44fe48e7945227b423d89f691cb150c468403380662d645c7403380662d5c23f8b4e91c33b6477b861f1df5237e2dd85b51459237601d8039006a374246dc9df0146293a46bd43d287e060243bc7ab213605bc93e84f70b6221da46aca7d05e9094e15b82bf06ae094a327c5a10c9e13d2469c86d0e4a26da468ca9309ce29e2466c6a71895118e5ec8e7a88c30adc1ab840e853f205c3f1847f25fa0a7c231846107d62772464c2b50679231e0b794f524f9215e29888570da91fee23f87fa918b0b9415b807b044a0ba417b42cb859605e41a746278baa1204313442d8bea08d414e8367283e102c932882d0859230e03e91c69183089c11682f8917f0ad44c448bb8b122132457c201115d22e61b39079203a485a45bc5e70c121c2c3204011808e00441f4917c916b10345cc48b381f605d2104d1a90efd065e3bf86f7218e200c8fd400f9ffa26c2005c2bd05e90026104800f0e8e02dc004800b032d22be308911707a603141bd828d048608fc1dc8031027e543a3bfc86d240511a61fd84690efd22ae0b791bc881708d42fa829d081651c2453c0c117c522760b7859d837216747664891843654b2444c6c50c0e179c2e64843871e44bc42148858806128200ac049002a081a441c6c128190e8e20d83a290ff02c4059802523e90b5e2e982d7167921ee1b3907910ce1eac39086d30ca23ffa43cc15b05f121de32f8342889705ec01843bd805e071c22583bc878303ec3a187570782501a3e9c14d02a6391a00bc0170fa521ce00b8c7a8bfb005c2fe41bb802e06ea438c0172065218e00b945690c3005c8f143b7802e0eda1dcc0170771216e00b8f5690a3005ca4b4845802e52da3edc0170fb520d600b93e69047005c9954819802e477a3fac01722d91fae00b916e8fd3005c8b847d1802e424a3c5c01710691e1e00b8fe88f07005c7f64421802e10823c0c017212d1df600b901a8eef)) (q (ReplayFast.packedGroup 6 0x34762e985f508761a0455c4cc58d16331268ac2bd064510ee34f843a9a2709041534d0f90c207f40834d0d9dd22acc7914aa79e762a9c77a4d0ba03e14b265accb51a2d34267418f2503063baa681c8a10dbe1ea2680d1551e2133fe5dc955715dd2f0e61f86a7178533e62fa9208867f0d9c19f90c697872f0c5458af70766260caab4cf78d4e4364332859b10aa1b5258ac5651f69251658a8f1084ef107413b426784ce06244a24cf59dc239ec0c38de4935f4d2486948e19bbe39d40c38eda8c3f26bc470861e99e7139c5ef4cf18196101259ecb3d0196387a3a5c095074a1d2a677c2470139142e411850a99db00dc01a8dae99d7138c5ef4ce989c63392137cdaf04de373a5b2c4e316c933962738ba699c7139c2718b24999b02541d2893291f323e476745c19b9614bc6fe45b98b721704322441f8486107a442c48d0c1651249bc463d81e218f44424c9b8b76170c3224c7f9656136c59b49c19e3227047894c778d92140429080970b9931ae6358f82934f269c6ec4c51aac23b525ebc07915f12d3e0478b4e97a32f5c5e7443b8d463142145c0f10875000e0a68bd080030a2c000871f0e8e000c91c4c6789ce30462718a00981703ac21d4bd182b23a7a5ddc03b00723bfa21dd26d236610ea5a2ce3f0a5e387258ec4c708852a6e9a3890d267126ce1fc9249196523fe47f934a88f711ec4d94959856e4a2242dc9591e7d1ef627384e315b91e0ea3191748b67183442d45498b9a50c456844379f9614bc79543ab8d3e4a1a129c6830d7504e66b7904302721e0c5dd8c110f7a17bc605830f18ce31fc6148c7717a22a6c14e83ab163a094c0b392f70a9220043ee84370b652c7654d8c77163a2d12605cbbb18221ef42f78c0b061e103c06087ef056e2ca42ee8c209823179c14180c1120a2ca453b84c320262b82605ca9715162a0c53b8a670bea1a9c16c4b838bea2e0c27d47838f0604e48218bbb861e103c14182b701822da45948c21193629da09cd0430272302c5dd87bc9817410c36281391816179c482840f0cd60c3c29686330c1655545aa90b903524e948c494c513aa0da47d94c0b8f0604e25ddc5bb20c1195675284c71e6d04e682181390caa22fe271868fa9f22d9232ac6550d1e53e4609468f8caa136c8818a0e8cab0d9c32a85ef0dde0adc27184e714e6333459246558caa0adc207465586ce0c3c605877f100619543479001032e29cc6088b248d1f2e9c5dd868f19c919561b3877f10061a9c25490ef0dee21a443387ab0caa22fc6714ce599ca2e9c4278b1899cb0d9c35384a90dee219c671865d856a1972671c4db162d302e2718c07109e2cba5ecc4db164d2c760eb8f7f215e3d4245fc6c3117d195658e8c0b11a1194e2fa8b8a82732d5432a865313ca40ac8c282b7274a04e45ec94c5288249142cc46538caa0c3c29086528cab0d9c6728367081e0adc29084e319c6213c5d38a730caa2f7a329c4e316ba2d4c5bc8b651b2a41643294ce5a30a3eca671c4e716492d56a7c8b5499c311ec63f4cdf9e4214bc7de4cd7892a124c0404cd580fa4c223c1c17d0f0509ae3a1826a81770304141831916d202ec61346358c5618d2634c5b90b82191a4d5c9ab1d491d363a68e1c980b3a1c77681871be12f761b49149076526ce5ee8479180925164a2826504d236724a2cc691b45099e4a28e6704ce381a2ccc59913663c52668c5e90b96091c4c68457092a3222667c14329c93336974901d2405243e38a890e817702ec57046358c6a17324d9c5991366552a09ec6b50279001e1f2845d000d332e0ff80309993508487e914a90af177c23c88568c9f1b5432786d2998b1a345944cc38372280a00ec51b06ce065c566886709ea1c8400e4cc19ff643024b8c5e912e132f684e909f0da532e67fd902c996321dc1b38cb0957b0d9c1b48abc9963219c0cb46558c02178c11a92e924c643ec32a917692cb25947534985930a0c825d2d34f036511ee658847b08fe2e9259fcb3f1f9d32de289845484ff117479b427584ea09fc2e64a2f8a7214ec30d8a2f152932c6240847a995b3dac13282691c49329e81a86fa8c233a246f981871ddd0cee19d8e7287af0f5c3084ca581822eaa58acb151ce53286799873b1e712106420813101f6392a64fc51f0a2123860c388e0993b069c7164443908200343ae400789ae1cbc003871f0e8e1f3405c84431c7932666fb81891d19325e07d9394992b0ee418e442d8baa10b2135c04504d506861b781a085df0da41774889828e4b1a421c6af108504462f38110905314ec444441b883620a2649c5f929b10f2606983c897fb17cc7fc485b8d92216a23dcbfd08f62f4247ec66711f9321e7478c871de532467c883831f55321e0c38df898f703bc24f4b0d80822c347c343478cd641b20ddc6cb068e06ec33e48b3811222ca634c2671bad268630c89a120fd31564d0885a95630da41b38ab098a7322403b81e8989741ec83e883c97cf0a6414e8a4497b739fc79081831dcd2f6675694c497a73cec74881891bf52f1696a8624973317442eb88d08247048c18e4b5f9c12369c0c38e1296b3009c6444b579e8237fc0c28ef8969f03fc0c0496f94f23c4206bc0d101ba38b206ac0d501ae3e4a031c0631e4924c68a3893112de39424b2cdbb031239224a5c94b12c92d0e48685cc967f) (ReplayFast.packedGroup 6 0xa4c1d9886b10ce21bc3c9909b0e4e0e3c27a85a104b2061414a42978bc21b5414b885483af2a645458a490c0643620e9c16d02720adc0b481d306ae27920e9c16902720afc731869f03ae1bcc433872105ba074c58391f115c10b7654c91f114ed075e290891083a731cc68f416d82721a7c0b482bf03ae05b41ab949f1786074c5418bb9216e2bba0e9cbc3052e12a43b4878f05ba059c1a9834f045e0d8c37b8867213642c40e98ac885bb20cc5c588030b52180c4368a4915921bdc7f58387299505b60b4813903ae1a7c15f833d2426059c0b68c4f150630fc865882a82db0f8c0b685a90bf61804208866519ee1e3c5e782dd17f510465fa869718c10f8e54c8cf715150cf65e18341052e0cf442a859b0c061b545834341989e2a0c6398aee83af1a7c15f8e630a420d0209cc06f02d21b2c09c81d707c610442fe824106ea1c8ca7f8751080e076c43181670ef234ac20ac4a909f6200c43690f121e650945fb441182d201bc09c81d707c6104420a80c10876109c594443b9506294452486a706d20ecc434886f100e1c9c1959027071615dc1478970882b10ac20a442789862b8220ac911082a10ec2138b308877109c2618aee884f24448ce8297171616c42d084130f1e1ee456b83690526240c1c7854104b110565418d5314e1104659d8af709862a2a1f1c17d0a1a107485394ff01822b8453b84c31651075e037813902d210440eb825b8bce0dd42fe93f903b6151412086cb1a1e14b20ebc5e717860f8c11785c303a62bbc5248aad159212a414b85e3014610345c6878f04b2096c8ce8477051e075c2fd8c9b0c8e2c049818b0283a7180c1b490c710d6219c437879321361c9c0e988330952467485885a121ae299a1f1cbc3082a2a0c5dc8aef19fe08c42f1840d0c060da43cb83e32011105635382970f1e1054433909b2a7a20ca20ac3b30de61bdc5248ac90b5242eca658167070e1d02208c06f0272179c0b4817d08220ebe2fe854506ea0ebc9fc44118a4210445418cff15de2fb41b48cc10f1d104635383419cd621ac3c980c11a59074e67f8a82827301bc0b483610272074c12ac5fd0a8a0dd4a7f934503b61e020e9c169050e074c1b08255189e434414a425583a620ac42a90c9052e2cc461f8aef0d1a422c177818504a904e60b4828703a60d8428a834106ea52940488de9032a028c4958138868305a414381d30682313c583860302d90d060b48287068221547fd90c9052e30fc5dc8aef29c60eca1d7c2c905ad0d0680191d116350a5e3538ffb0de6180c57b84a9119d0a5614a885510562c1c5c98c64852b1a9c7fd8665247e1bca0e9ca9915162a0c1a08a5082db1a9c379833d10ce3194390882a82d717f41208b6a80df05a414a81d300de31343538357293e2c1467c82cd0de621ac433886f0f261e6c84d872706d20ebc6318c2523ce46740b6816b0b62168420b8a97220244b414b865b04ad0ebe1ab949f160a0adc4f28bcd2aae2a5a037c169052a074c1d78357293e33e4154910100de2bbc1b494a080df527c85c86a702ce18745c5841503a22bdc037898307650ebe1ab9310872f524c19141d383a634aa16cc32b0d0e51ba0e9c29502d21a9c20882d9132a26445a08c6309522a5c213842b0bde10ec379886b10d2219c3c987ed0f4a426c6128693023224748a581d323ce46741f7839717f205b40b584070bb61c5c58287c528520eba21dd02519f210a620c85da884f318c25486a7179a233c206878f233a16a48128cf905bb1a64a6542d988221a9c14a81690bea0b745948a5116761bcc16c829d10d62e2c8ce8b1b0f2616c420384130bde51c459181850bb62db455642dd884e17d421487790952421443588690f26205c3f682dd0bae17bc2fa92352176440411785cb107a1894a38915b04ae15dc23b809f03a2114c83a83a5123a3082214c5f50ef212a48428867213642c4652442782ce194c3bc441188221fba16bc429084e0b5a208c169052a03040be895714ee0a741b8953f246a42e43c382a915c21b7c20842d783b600c214acd2b0d4e16cc0b4829518fa309454b8c2f0876318a14ac1690b661a9c15f85f50dea0b5c4cc899d197e2a646138c650bae0b644678b8b233a1e3c41681670b62104c9098b07052a01bca67862504260fd456a84df29351de60608c148deb0afc7318d1f0bea174c3cc868b235516ce69586a70b6631f46128a97198a178461791ab18c6148481245b38d4e347c2fa8cc50ba646aa21dc2bf1cc631cc582441597162a2a208c3691f0d0d06346933c867b43645e841699a420a0c0b480c118121ec460a42b983e248ca0b4c2831a3a34a42f387b30a1a1074060843b12ae30244a8895506320d9c2908a7717c608d43008b7121e249a437a926510ce1e3c20a84110f560d0419e816702d20ae42d9871715c21de41498865052e077412b47b381820c645d58a7706ce08d43d94d2d95c22eacaab8a768f671ecc2908be29a5334a4695c0c1181134a635380c10fde17d41b3907910d6219c43787930f561c9ca1d8a769a4b0f1448045ad8d8616b268ecd1f05061a0421d80c1017634746928c23063217ec8d54d2797da32f461f4d258d021accab28961115e349442a8ffb181243c45f14d25a29e1b442f088d09a3b0a0c0608c251a3a34860608b689a3b347468fc0c1184d))) (q (q (ReplayFast.packedGroup 6 0x93628683a91e41042e0348067066e23ca00ac3d3186a0f4c12681b9002a042c15d8af5053242f4154871308510aee16e9071020e0f8c10e8bc115120aec87b94df0902155a16ecc4717e611fc298880b2136428c9a8424d87a6042c1e3824d0842136c25484b7176a0b7453f44b7959e23dc526442189be2bfa126c3c707a6042c00a81b90bb6136c1b890bd0586417415485f114fe17e42eb824d08ee108421486df069e065478444299e2206549d59465067510867869465148d0f1e1e9810b002a06e421083c709b648d40b3937f219220243078530878f2f1c24081b90a62202c3b59235078e54a2210c3d3021600541f185da87a7042c00a81b907a6138c59a8b2f0bea0a7c590842116da2aaa210d071051e0f8c58c85d50a150f8e2f7842887a7005427183e306e22a142108af105520da4abe83d288430054542810b188606e491a81670e822efc2f784290a590f8e00a84b702f2059c271810b03721cf41f1842115da2b143a08a44884317d40dc85a3053e10845328a6d0baa1204838828f049910860dc829f0bea0a742eb8741049a249c5d08477020e22bc0f881fd177a073c2108d248b472edc2d18a8087c71cf40dc84b709c6194c1f182a915ba4e9408c81951ca5194e00a85ef0852042c296461d853a175c12645a38bc60a74285c481049912de27180150e7a48d4a7c8adc84c70da41a08ffd2455042e00a84e3021631741318bc10a422a240b48bf284c725f459c817d0372143420e8c130a160d8c25b410b89c600540be810b06e248d43898af1150a0aa41e9410b89c600543d685f502fa06e42d1810b246a2f9a085c531101a205c938824d0bae299200ac1b909c6042c1318b3918ba2e04623816f002a311c5f9838d90ee11fc86242638216138c1318b7d1962310a131c10b09c617d41318b13165e21dc43386f884c7042c27181b904c6242c5ba8b6d156e0a7c5ae88af16c20d6452b948916f20cfe3898b96853f11fc298880b1012426c65c42638bea042c27181b9056a0d9c131829f067e25b45768a81115e0a745518c40867f05bc19f429f8372098c1b382b50bea0cfc863816f10d6219c437896b12ce2fac3d5872711920e3414f838e82172d5408584e30372187459a8b13163217d41b38481201d187608584e30c3a2df45a9852116ba05a452b461d8216138c30e884f181d18762fa81b906ce168c80745b39186167a2d1c5210b51042e389841d0a1a06e48b1866902163d0225bc50d023212dc2d9429f8b4616c4194829e8c1f12045da424d849a14c22f8c4db15d5176e26d8c1f18761fec5f445b39cb2067c74345ad8b5a26fc9188f948b5b0654a308b0e8b5316a45d0848117dd16a623f9224896f4e9409484b7205d166e26d8cea8ae7125c407454596ea07ec57644fd8552292c7c144f795fa08dc5c443c7878e2a4226fca9118de23ec5e344c3808623cc0c0813f192912762548b8288773c3476b81851bb5109ea4289891549105673b8f1503123782208c29315090f8e5f38af087a70da45f243c781462f1a1a9c6b3145650d41e98cca868712749a842dd85ba42c21a0c36921c5077e2f086a703bd0cf6012947e802b25e4aba8af5002a074c62c42dda822555a16cc04326010b4e2eb829d0eea52e42bb8ac6852f10b453641a18c02068214ac84f164106860b781a0847b4bcc312809f080e4c9a11dcf251bda0614775423982b61ea20e9c6b312c222ba0d0c413159a500c19f416d9b2a41ac90e41398c0221ea096c1a500df01bc14a812d211e01bc295806f052a04b41bc81391ada2c2c42580c1220230246128c2306322ca435181d305b104e6060806f052a04b409c816d076a29dc6048c2517c6308c18c8b29053a1a8c2fb82d882db0a5c09cc06f025a1aac30780c1052a148c0d09101055230546048c2517c62b8418c8a770d4617dc118813915422ca4343832b0bba4c1c61085770ae504e636086df1a7e04e2096c29500de4c64037852b025a34aa00ac57d0d4214dc361868706560ad481382dd28ee212425584ad0f561e8c1a182d3047a08ec00a412d80de08e429186af06fe03043bc8b6909521a8c0b7833d17f231e40b68413078e0af427d88010ffe20843f8812c867b05bc25480c1114e104c27d88011042474c61142dd8d0e4be20b6c16f17f22d042098687056a05b214bc0c11812309418c8be318462b848e9857d103e20c4a5342399a5601bc295806f0d460304291853b047250942238fe500860e7c2bb836b06b20a5c36084a9184a0c645b48be314ee2ca40b784130bee08d434382b519f61cca14bcc6317ea2a2c59d85f70bae0a7434389ac8473183c355852301821de42548b6915c205bc1b282392a2213f43d785a108262fe414c8c9283af44cc0b781d70b4213e214ac0c100de148c6048c2706323054340933b0a562f8a096c12d0be1096606f81a7033a24c20ebc6d110aa43240b784f909ee16c432f86d683a717e42f98b0280df01bc0d2416d8b5a13ea037c06f050505a65bd8837210504e62099063287101be0b4813903a601bc1ab949f0182302460a8ae10c0643445c5406f83a601bc0b681390d3e05a415f86cb03ae17f4120872329fe484c3a8840702ce096414a8c4f082a319214ac5e11a4e33dc5fa86010b5d09661f18a8283af075c1a0829718ca2c1c254823106d2) (ReplayFast.packedGroup 6 0x12261b693bf1a2111ee4d28f1e88ab33f468843af9f3a3adc7be83af1c6509ae135821702ae0fdc86f875d026639140c48db4883f14bc20f444d82de2a3c23f8a6e8853050c0d943759cfa0dd4126442792b6131472b8ea11e3e107c0a384d106220022210cde71dca0614126441f9d96386478d873b1e390b460c68712850f0a1c00a84c522260f4c9a382d112f6060c768426b842e395c70c8dc502a609a437d83f704d50f8e4d2824c87a739f47268e451cae0f1e29780fc83fb07f420f87f4875f290c7b2418b83163142004ce191d423c140048f08875311ec67043758312379a1a0c0c115c10ca670c8f1904da3c12193c08f069a060215dc3f30e610a1e76d8e7503063c4a12cd34529c107261fd849e831b14a400ac06f002a338a08cc0e90651044e470818d070633d2056c1871cfd005600a806f0372044c08c81a903460964056828710860d62056c25902324e940d181a9002a044c0378523015a1bf437f81c9057617bc36d86c726e20c9a0e4c1b91382267c11181c884b304640d181a703520054089806f037214ac92293ad04b22c2ca5e83df093e46548d08cf284b3491408c944104b10a9670e826f84d21ef212cc0150d8e02b4291806f022604640d381a3274a491435786ff04b24eb429583610bde1c2c36f86db093e3334167836d2052078422a4259837210ac72b8ea11c324fac3ac875d22321d24a2082a4823300541bf8118827701ec4c5411980de06e4089813b02320a1c00a91f706b104ee08c8113002a01bc05686c70dfa1bfc3808fb702761e44094802d004a325209dc1b904de0d842f78d030dbe345c4da859882330054089806f037214ac92293ad26d20dfc09d8b0b297a212c1ef849f1cb609648d0811919d504ee00a9369275a4914089806f037214ac05686ff06820d843858d030dbe127c9a983750276510c213920086eb340c9a7879486831b1c68887a917b60ca62268c00864f210c1b642bb90860d72152cdc529661bec12f8293297e530a143c5651e3109be68889c1133e1ea45ed8223121a4b12089c01500de148c05681950336067c08941cf9cf23b7c0c38de2839b32ec4ee417782ee3baa089c9d702d630ac36386af039e0c8418e8843039a19ac16387450ee61e040f781130bde1c2c1ac81cf0b9a275c6158287048609cc0e494651cbe268c13782a184a24a92143d299050e063414ad43128c90a1e900825b85321ef2089c35d0a26044a0f7c161230d073e2db85c5012a10041d291cc831b39a46ec81871da905fe0f782270bda2d0a0bbcadb1d0502b6056806e817f00cc1b28176815b06e405684e3017e05fc24b85a9031a30ac1958fac82ff073c05fc4e3015a06e405f80150e16125c2d4824d18560cac0bf424d9e761b7c78f41cfa97a00520c6c4970b523cf20bbcacb2afd02fe00a8523017d04e666a859e817f04b40dc8515017e0d747908c2b02270cac7cf40bf825a14540dc954f032a0d8479040ad8a5600560968b55022602b400a80bf166e2cbc3948cbd21e6065c5908b3306d2074c5554113825a02b405f811320162f62089c015025a02b463f40bf802a0a1c0568015017e2cdc5898b2501bb54e48f840bf802a04b405685210d4e02fc26d8b1102722c7a05fc4db165502b600a8361015a044c11740ad802a0d8409681b9022602b405f91d110be1c943b6853108ee42e483081670b76172c0c6809f196d02fe00a812d06c2044c05681b9017e311454390b92026059c57983690682169c3dc40bf802a04b426d8361022602b485c901302ce30745c98ae8815b06e405691d10d1a21547fd8b4921e612245b084e316ea242c52b8cbd05de05dc4578ab6815b02b45bf8cb1188902b60dc80bf0c3610ac353852d08b6106424680dd12020dec0e983c51966407c04f80ad06ce2e2452f8b61095217ec0e788cf233a07c43c785b11a9a168481840ad8bd2359c78c8d65239a02b205fc1b90e223c9429684fd033e06740cd819508b6097c0e98fb51c6a3aec7758c5706ce022407d8b8914be2dfc5cd80bf09520a743a388cf0eb61ee439f839082270054387801506c204b40dc8f25032a42e4089422f8a2a410a06ec6a7037213dc3d884a912362afc48b88cf0c060da45ee87b9201e0e3c194832701ba1384885417797e22d748e8836710aa0a945a488c8822700541ae812d03723c9427993ab1d06044c7e18f2505d6066c0cf819d1dd63aec7da8e3527d60d9c04481770eb1005600a806e831706144d3416b80ca35a200acb5519c600540b5822f049a06e4271825b031509362f38521049a06e427182bb05420a5456242bb95a60a56195869f17b909360be83ae845f06e4126822f09c60aea117c24d037205ac35f84e3052a0cac34382dd16a6242c5ba837b115e10345b08a570a6e17ec87986910bc60eac4338b79104a15dc83a822f268e4ce216ec69f06560ad41b38811253d0a560dc832b052a0a845ae8cb117d509360b584e30a420932051cce901464a9214acb5317420d9c8a48d94849b06e412682a119c909365ae829517bd05ae0dc816b09c6062e195869f29f22f7456e416b849a00542fe94ff02d60dd41f1840703b6218c0b384e303720b7427c880510061dbc436818b0232365467542dd89ce301a126c4e306b206e4126863119621a3a15dc54519621a7c1958bdd156d)) (q (ReplayFast.packedGroup 6 0x79443e81cd26d21ea4681836083cb005428f82d1005a18dc31685130d8a1b640f281a31892176a0f2c01505a200b428f85130db21b140e680af0c6e18fc31681e51a0603b40cd89d702d60a9c288874b0d6a41b419082730589079601693dd0f2200b405789850365073601680e905a218dc31f862d03ca09ac0e0833d0d8a52ac0e689b4850f0cf4057818d068e103a135c02d1d5a00549a780af0851079600a852705a200b431681e5254e066c99186c52956046429e853b0cee19b413541e5802a147c168802d0c5a144c36286df295604640958ead137902be0168015033e06a402f80af03ca0a1c1ae80a914510a1e681816321d5079601680af06f603a4a5f40af802a1ad40d781a9005a067c62480af050e28a445081e503ea1b6ca8b4287805a067c05781af1892005435a81a926461b1436c95171a0502be01681af1892005416886370c5a02bc0f286c51369079600a805f035e06a4016819f05a218fc262835d19be3b9c75c80fd1f7902be07493230d8a0464057402d802a147c0164093804e024c4148202821715b4642402d802a017c1ac810b033e30ac01682d1002a41b4335833d0bce1bba085c01500be00b419e8295034e06a408583590b3d042e168810b002a017ca7080430d6a050c016818d098a53a45a7808f01ea12cc2618359093649149d6821f066e0c3c93f81e5028a25dc9ac83bf21ba10ac7e08fb321020c4410b81b9050d0c467158f8928da3d1c7868045019a084c4c34295802a017c1ac82948577019c3fa4295805a2f6c9b481291f3e293c00942879c3a3a947988bbb019e0fbc5a3426b87b61362095c12b025201d4a35426784ce385212ac7bb0ffa23420f3c62b181507968d9910482833a946dc81851d39044e29d86070bb500b600a851f0a220b44016863902821d2c08986290bd2063400a870f0d8a147c36c85da8283044c168802d031a0054314870f0d8a147c36c9441089217a403c807700ca2be496281e70d6209541b64113802a050c08982d1002a00b40a093230db21b1499f816b0c7218a42f4826b0d6a1d2c293819f063a19ec16284d90a8a0792135d33f07a505060168113254e275c00a82d10c5217a499186c515f20a52089c2d1005a18e4089874b002a4c8c36286d913c2340a089c2d1005a00540898143089210fc31485e926461b1436c814103170dec5d241418d6a01445a585cd2862545c0e58141190a1fd4018856d0745044e00a814302260dec2fe411385a217a4016862901521b1400a86d9022650c435a852701be062ca99857507aa0ee4268418b802a0b442f4802d0c5202a40c5863912b61b7c36c86b50d8a044ca8b83e3087e173422484c503ce08141168909001214bc15d41e7921a26a42ca418b8d6a4eb41fe91150cf61362089d39f24cd02a69918014805b00b40ca802d254e275c05482d1002a062c0f384950e724aa400a93230dbe067c08941e78bd219142d8860d0c0e080c01781c5264641d41df418b93ae17a407384450c8a18343038b59040500b600a818d05a202a4016818b0bd21c3c362851f0dbe1b649d281e70c561ad402f848884ab0d2c3f541e78a3e17a42dc8c9b0c8a16c4414860d268e41d402f804329c254c41df418b8bd21114322860d0c0e147ca2080770406017ca70402d8316005401687911a064c8a016c18b01520b4400a932300a217a436286d91a0604a4095802d004a12cc03d92610c1a191402b8870831700540a18445002a112428f82d10bd2191428986df0b7e16f4306897101be1b644f0847b015213140d986b506220c142688287083e1fca054c01502860b442f4801504d61834322849501524aa466740a984d6062c16885e90c1a191422084450856063400a870f0d8a147c36f86d922f609549d294e1298607b405493bf09bd062e00a932305a217a4135860d0c8a1104222842b0dbe340c094812b26d200ac03d949d03ce062c054426b864e0b4424a826b25520f4e0cf832084d70c9c22283d3034e252c0d4826a87a70b441938493088a0054a668971031a1c3c6818129005a12cc2f84327864e067c6158320867b06343874327867a069c0d4895b064e09ae17593a50dbe214c23194c312fe00542628ced04d50c9e19e81a9002a147c16885e90c8a326c28986df0db20c9c02f808f002a147c2de85bf29d2010c0108870867b005428f82d112e20f4c0d980df09f204a419e812a87a7005428f82d10bd219142de85bf07a6109c27ccd030a25109e28986d913c10f4e00a805f002a0b442f486450a3e112428986df0b7e16f436c89e107c600540d8895b0a3e0b442f486450b7a16fc262842709f213f41e994eb0a5e085c15d460f8c0e54b22fed34f050902a678d80a91e4517c61ed82608bdb375473281891e09178e36594268bb71ad402f836c81533c1477e80a91b8916c62f485b908a513f60ab84fc8b4f38647508f091e0a290c78945a3a93230141c194b08b4303ec5a340ad9bd202b477343278cf612cc19343a980660d9c1d4459fa98a4e9451445679dda3cac0c28df08aaf06a42cc42bb818225444aa82ba8a6f14dc0238ea48a8b0e648dc45379cb23a9401b92770eae2102285c5ef28c113f60a9814d1c8512de1f984b68467159c11944f995663ba2001c157000513dea7c8b6f08fe2d6a26fc6b506d912de1f783f71fa9) (q (ReplayFast.packedGroup 6 0x1f403a8145298e3224600895b03ca009c0e693b9220212dc47c86eb11ea248c2d08006815302c400a847510360d5c014813b0366147c2948015056e0af41bd81f505060d04060869f16d23fc460a409f8052147c29480b1027606cc00a82b712622d5c17182df05da0cdc268932306ae027c0db815916ae24c426284d703661ad41bd82e9298e248c054844111f20a542e08ea71c3e468467840a991ba02a438f875703720cf204fc28301821adc1bd8b69182a3fc41a04029827606cc1bf8029013e01bc058813b0366005423a835722be206c2968bcb0892116c2f883e105c601bc47a815911f206cc1bd82a912b606e470f84051d4d0f864df852f29222d54952920108162d92014c0b1027606cc00a82b712620b7c1f0852306f20e04382870706be19f482385ef00510f8600a813b12620b8c19b815905da01bc0db81b306c62d5495281b90dc23b3c7538e1f051e0d3420242bb89b20aec174402989720784014802f0e3502c609d80b10a3e0f82058c475016221fc03780a30ff102c6037813b00e624c437280b1295602cc93695550052256c03c85ad0a5e07bc23883d888eb04ec0d9837106bd117e96492a1255d0f861f0887f0a2201ca1f0c51116ad0e8615e82b705f20c7c0e2903b043622ec10141f589a21314498934f179611244df85c901b607d2188c4d5099a1a2209dc01506220b8c16f813b035241b2003ceab0422001a09dc311002a0b8c942815b03520e84585813a87430c449428075288201ec03e80ff002a0bb417182b707420d5c33585030dca09cc288852d00862aec811875108d6165c2b58bc8874306a400a82e305d62cfa188c0150a16140c1d085290622023c175835729c21b64425824886230e842858503002a0bac2888357008606a40d381a30a5601bc58583e1062206e470f8f3908964a942cd845d08be1872188c35700862c2c1f084fd08561b943048abb01ea25942cd81b9232a468479c813108820fa43ac831129221f1c3cf43a18a16140c00a82b7034e068c36a835700860e84a20948f07a61ad4064807900de1acc1ee868e8743142c36a86e5002a0d5c0d181a70352140c23a90730bb645e41d084df81820a0c1b38b688743149c2628965056e0b3415e906d09a20b8427e81330eb21d743a783a112e6137c58743a189ae0e84220894b128a0c44a0492c9041e22522edc1a920e6005436a835700de2d5425ec367117d11d62858503002a1b541ab94e10dca068c0d4847502270adc15e85db02261ad4306831c88eb142c28180150daa0d5c02181a70a5a182c25e901f0832123486d946708ea162465944bd897a142a36ac2eb0a17005415b850b06be53c4a47805f0da9142e373850b29e11bb60d9934f0acd1bae560852f1775159e21d94af0706159a36cc5290a461b1c00a82b728c2523c1e986fd0e064b1436a46d78c1614b236ac80f00dd17264df84d109bd0b16359952d05f106de0db82c484e7170c2e485bb0a061d820e5c5c9043a09cc0e5891904051b0e7f390408b37166c67946a18a2609be5af8c0504de52c234cc01509fe0daa349c36b0d2313fc289468f837207ba346c3a91f5a0e0c7c9467b9f9a3f2475f84c70b5113de0cf8611254e147c290806f18f63e545aa836709ed19ae0d48b3e8cd31b2480b466582b606ca32dc095074a5184a4789dc855b22dc15686468ca7179c30495550c1217a460589b50c8d17c62f4860b136a454a2dfd19729cd16c632385e928c110e634f84388b3f3a8c6db81851d3515d6372836088cb182c2e684650c8d15b629c853b0b1e1c4c6cc8d1b072f06e463a431d872e0c722b4d3611a2d15160778ff68a2f119431a44f98e1e342226fc52f03df46540f744c383722702259c6fd0dfe23a224dd5470dcd12567978e8903063bba249c3ff093112265cb8829286d112e90087ee888711149ad41878d72380477d81871d2d10a62358c7a884f17a4ab543e3a9b609da1edcf091cd2060c76a43a3993615a494643478d6a0c7a165c5110dd9099e81c83da84cb112c165402d84d209941334015802a017c01641ef9e6a396c70f8ea72342110c79c402d868e06540f79011005a49141ac944100c50d1e00a805f068e00b41d1835902ed0d1e0f78fe7002a017c016834687a70b3ca7443a3a6d207ba1a5c07d0b290c4664c8f3283df005401683110696275c0cf819b032a1b1435a805f20da4dcc33581ef06b205dc8889230869700b400a805f074606a41a543a3802a017c0168359068e08ea1a6c7c121810d2e1ac8b14868f0d640958d08866f3c5c19b8ede867b04cc7534337830a378a196c0db065906660cc834c864f145c0854311802a147c28980150a52017c1ae904285a3389c03142c5967a372a14ac5c1030a23e2143d111193e1baa135c14b168d07960f28f9283eb3b3c6508e1e800f3b0c7608e0f000e3b120f2cf8f1c5a3e2c39d8ed8839b46cc2228829190a19220c6ccad067502be2dd913c81530fa41f78fd2805b00540e680a9005a065405794c500be0d62057d3a5005b005402f835901520734057802d002a228443e8286815f02a40e680af002a149c016818d0f224f7451481b30e1e025c0fa86db06b20d5433886792a2d02a600a85270a3e0b4401686370c5a079413580a90d8a1b649d686b500be044c2ed804307b619dc4bb426b805a) (ReplayFast.packedGroup 6 0x1495480ef019221f47f3801505c60b84037819f033a066c953816b032a0044a0a870f0dba028405e852d04de183462a40bd802a0adc22d860b244e5304a1b89a9136602a64a7899329622d7c6028c8714d609a405e87d307ce1d1c397820f1ba63aa46788ed28143005415e806f033e06740cd819523fa09ba008c001000a4aa4077887d1fce0054171806f033e06744eb92a7032a26bc0578c691526179c41485bf08ca14b427f87a1061a06343de40058002067c0ce819b13ae4a9c0b58195002a0adc0149041064219bc35980a905da1ce40b0904d0382508c0648109282a1c3c1ab86dd000a18348828c552982172c2968595120232cc4d4400580de080c01783dd022a14b42138935000a031c648801108f202847b8411588b6001649a8005002237847178edd1d6604460a68cf0802305641c18ed71e8e3abc7c68039002100167e380051d7904260008161209a1ce40cf819d13ae005415b89af016f498496040a98002067c0cd801520821acc337832100520af44eb816b032a426417c952d2076078c30685e50152072c2e6886105ae14b2054c5e5002a078c000819f033a05ac0ca91050486519401880a9282a168a054d1050b9618344d7864324ae1a6a04bc6b512b21334820409389c62994543885714d901c67e886b91f49001e0c381ce80030004001c6c52211000600a8003000e0004026934f00e2025c37e870101260adc1af8a93057e1faa04bc07100024d3c0038003002a1c3c68182e3002a4d3c3878d030362056c989407180020134001801500e21bf438080970dbe0d7c34488230a25025e00180710e021bf4000934f000e005445082e3035a14ac0498a93012e1bb2049c70b012501c6000934f000e000c00a870f0e261b7c68182e3295e01bc0d885670c7618fc35c885a8003001c0018015056e01c400082bf06ae0c4426889370e1e0b241a886fd0a3a091c3f58513057601ac034806500ce06444504001800214a403840938dbe0adc68182e305d216442b34001802a0af400a8071000e0adc00081b309aa0aba000c071002a0adc268800306be1b7c36e87130002079c0038783035e0adc35a837b12b212c405482e305d20c7c03d8075191246cc04940a9954a5214054832505c2045c141834101821a7c7f18a7681530be418f83a12506086c04fc1372a590006001835f0dba1b7c0388007002a0adc68182e305be0bb40ad84d10366000435a837b298e0ba2000c15b015252bc21d8215129606cc0ac837b068e07c404f894f02822a9c1f98b45000214bc13f40a982b606cc38982b70c7215540ad82b70d6a0dec1a3895905d207c4258807d077e02a404fc2830682030434f886514ed01c60038003002a02dc1ab89370e1e1bf434486910d120d5c1a882470b760afc387921105921c5430482b7013e079c3c1955523661914668807900ca01d42c582e9076e4924854854f154a5214084917300e2045c1a0409f856e2284171809f05d102de003800306be1b7c36e806f021a044437f8795181626d40ad895b016e48f2088c003000e0434037835f0dba1b7c00a82b70e26079c3c1895b247a02dc176887f022a14b432686330222216208ac87f03ce045433784b50a0a0ba403e8075089e15ac3148c00816f2a942978b451d9a396404492a5006e0a4c14d80b70e8601140a99276822f14bc08b820f1e01045e27e852f0caa14da08ad02f0f690436037835f0dba1b7c00a82b71a060bb40ad81b30f2a4e1c086852d244e045431f8aa70a5e028c6e44115a44e045431c848f0aaa0f0c054410d83664e1c1b1879500de005415b8521021a0a3c31f8aa716aa14bc1a6859a821b043408acaa7254a14bc3dd410d8c5618e42aa810d07c609dc1cd902e821b045c054c1b904a9027ea638566800f001c0018015056e027c1ab86dd09661c4c0d481a30a3e5384089409f800e29040014007834e000c00a82b7000e1b7c1ab86dd09661c4c04f810d05c603fc0ad92850aae18b4a6380a903965392086c015000e0d5c00186dd056e12cc389809f0dbe04347569461291e06a4037813b022a0b6c33e830d0bfa01c43de4115a8c210f40d49441034601dc7568145220a20a4190952d022a19c417c4145a88201e4a478ead011e170c64d87a10ce20be42a783bd18a504ee4a0844f0a1214b2086c015056e000c00383570dba12cc36f874d0352068c0378e8b09fa04345e98b550a5e26ac1b48e591b9203dc653812e821b000c00386df002a0d5c36e81a900de0adc2598713013e18fc086841505b619f4745874d0e2618fc4fc82690f7a0c34142410d93f20e0c74540b1a51a0e8c2a88c9a815319a455d40a19562554a04fc10d0a0e1b5c55d40078006005415b835f068a1c5438783490c121bf434482cf0a0e01bc17581e10c6a173421b8637073a48f40dc82a48007005409d800703624d3c001893105c60b7c8364003800e4d3c0d6813b002a01bc49882e305da4a94001833703723b3c6e58ea71e0600d4050804701f6084439f875d09da437a014c6af2081001e0038143000e06bc09d801500de056c0398931092a2f2c4df802706ae12f45aa852b0ca6166c23f9200804f0d7c28982bf2426148c3de836916a9001e09d8015056e02c4014809f08ea206c05482e305be0bb4268843f08922f2c2f784c503661ad41bd834705d2))))) (q (q (q (ReplayFast.packedGroup 6 0x18e07f800100c617a407f8503250a0baca6386c50c1a2aea031d4690bce140ca3482cb0d8a18b455d402d802a00040d480bd0a06006c0d3825900c60e74016409ba98203cc3bb928c80c7140c0d3825904e64414016d3c92082002c19086b31611006e05e85030352000400a81a70036018c387863f06ea18ec42983f50d8a179c316809b05e6096415e811305f614b4037802d208a05e468987c30b9601949468353196500b622d831b10a60adc1b6830d12fe00b40dc8e571d42051c054402d8bda118c194826d1c0a06246d0401b817e0004a618015056e018c38785e70d8a06a405e81a708c6140c12c8167057a0c6c08982fb06660cd429681e90c16006c822839d0b96031c186802d020a53040798c81251904162468491091e020445888e311b206e43a040c7863a154c197401b8c16026c1b6830d050a2b442e685170b7203cc00d40bf80020054031870f0bce1b140d480bd0a060964089806e817b005415b8001016e53140d493c9005102de2079042815317b470c8dc5041a260200dd4e111ae16340f440018036066c000409d86b62d3446840018036067c000866d002a1b0c00080150036065404e866d033e0b8c820409d8cda19dc33c8673056e05ac0ce87e88037000433685bd003602742b6802701521b7c38485390a76163c1838d62815314e429d858f1b264dac63a409d803600042de85c70cf200540548a33013a4d3c074815b12d20be4153830706160a3204ec5c50b8e068c41d809d10e502a605b8001003616f42db80a9017a1b7c5e58646817b02541d285bd0b8a19e42db8015056e23f4287815b017a191422788c117ae02ca05ec105214e038c9368971028614b2054c0010036005405b85bd0cf214e42db853f01521b7c001864314fa21e205bc01b0002171c33c8015016e28cc05e8ead15260c1c43c40bd800202dc519801b0b8a171c00a80bd10e6068c04ec1ad013902f6054804f0cf220ec05f896905f251a40af8cd6816f006c00085bd0b8e16dc05b80bd020a2a4c5e589370c8d02f600d80010b8a02f441d835f10e606b467740bd8002006c17580b7815204140ad8cb48153056c2b4401b8002006c013856d0b7a02a436f94d08153005405482e30002006c01388fd0ad24e1c9a7865b036502a60008c490002006c01380a90dbe4d5a054c0150002006c013866d11fa4e1c82040278e2a346c1cb8a948037000433685bd0b6e005415b802700360b8c054870b0a1e20740d4883b17960df415640a9802a006c17180270002171c0548229016e02f405f8ead01d20d7c1538377152502fe04a83a50b8a16dc2299469107502f600080b70cda076489a81a9179620ea05bc5691d5a32d2054c0010036000c49b866d0b7a171c33c853b0a7e0d7c1aa81a705120c72001c5bd0b6e000c321401b804e0004336801500361c2c49b904080e301ac0348af88037000433686790a7614fc00d80010b7a16dc321864714d2499a013c001012a0e942e285b7002a009c03882e301421c3c31f86df089e52ac2b440a19a3633740c181891a0e3ab4657407180023124013c001012a0e942de85c50a7216dc29d8015004e1c3c36f807105c615a405094c1089e50dc03c80b28143196c853866d0b8a19dc2db853b0a7a49b4246826709b214b2038c0010b7a01c4a60866d0cf24dcc110831e80e30054000866d2082000400a80270e1e0d5c0d481b1000202541d2866d002a4dcc1bd807700f60e8402b8b950219009e2de85b70c86191c53484eb24cd000e27586468003000c00080050a4e4a9c0138c7b0a521c4c0cf819d033605ac0ca8015056e017c15e86b5216a4c4c26884d925a23f9c7ca8611075207f4003402780020014294819f033a066c0ca8015056e017c15e86b526260d7c26892d105c23f9c954887d019203bc01389af0c22001e003836906ce0046a7c8ab4800f53e4575836516e5001600089d7000a537c0cf819d03364a9c0ca8015057a001c295802918f60b841718fe725520324008923523fa212c1af83df004f1b7c013401180524aa415e86af06463f9c17182e1254e31ec4eb94df00de004438a86df04dd009e53580a916be1174643401180de47dca68874506be08cc01790750c3e0efc22c8611017e3e52003c00113ae0014a6f806f033e06740cd92a702d6065400a8713000e0b8c176873902c2410419081c1284619bc35980c90b2e004491a835f004e14b41ef94dd0d1a19ea013c25f00de1c4c22d89a11966237425b807109ae13bc013892307061c7c7168eb107823b62013ce311dbe101475a40118002275c00a82b7016d001e00080050e26275ca6f819f033a066c0ca8015056e004491a934906be1b9c003852d09ee53749184007a54e275c15e91fd0b2e537c1428713056e1864144824328ca009c00389a1061a45ca013c9d701de16cc22092a912ea0be2008c001000a1c4c0cf819b13ae065400a80111fce4aa430880ef1f2a0284296802706ae53741d44027800a02842968001032a067c389806f002a275c0cd80111fce18440b5835f1526009c3c340a1800206540378713002a275c0cd819f00223f9ca6f833b20ba18440ce852101420d5c12d8abc81431a840374011857a41041628320800b0004037819f033a065400a82bd000a0b8c7f3887d0022148ca5e870b06be484435040118002) (ReplayFast.packedGroup 6 0x14ec29c93e5000241346c781a48007018c336802d02c2048c2db85bd00061914031802d02c2009c333801b0dd24e1c4eb81c1254e4f540ca80e1002e20d2016c02700c6000c00d802d179628e49de80c6805b009c001801b0b6e199c37485b70b7a19149c38144803716f42db80010dbe02da001c5390a76060c0318027000602742db86670dd2038c29d85390b1e009409d8503139a026c016801b0696406204dc0f30a7614e42c785bd0b8a19dc0b1822d0326026c062413b80c6009c001809d08aa16dc33386e901c604ae61e81a4813b16dc33386e90a7214ec095802d02c650dc03c8b94800714e429d858f0cda16f433c85b70dbe191c0018a6912a604ea013c0630cda009c0b0809d024703bc0cd92a90245027604e813f0b7a16dc3228714813b04fc03180271ac64ef49ea809c8247067c091413f827e009a0c1c9d7254e165208bd3550e9651a2013c027022e24dc0a2d3d31a21009e2de85b70276009a08bc1170b8e24dc1758a92828324dc54941178afe000429c853b0b1e1c5408b40278c86009c08bc5bd0b6e02de32193ae80c7018c33c85390a7e02dc17b801503da4fdc05ed4f913bd02de0318679022e02f417d80150b7a16dc05b86451796031e0638d40822f045c09fd2a713ae2be208bc063022e28e209bc0850ec5018e0318c830dbe063a031c5bd0b6e018c321813680c700042de85390b6e14ec2c78647179616f42db853b0a72163c3238685044e018a09dc53b0a7215fc2c740a181424eba09bc095074a322c0898a94822f19e429c853f14fa0bec9cf4115845219b433b86790ce6199c183827d0fd1044e29c853b27a2044a084c74b012a0e9429c853b1ad604246b8893917a9044e29c853b1859043611492508213025469185431ae1041604a83a50a720d6c518409d812a0e9429c809c803719e403d801a81ff02541d285c50b6e541a07ac2f50f223122074c095074a17142db84531ad627b2063c0950a72328c69188e51ae10316130852c817f140c04a83a50b8a16dc288874b2682510205ec095074a16dc29f82250f8502de6b8873519a502c61828300813f19b4339805104f60c2c571408f82ae4fba031c095074a322c5a689c6805b19e429c853f0dbe235200dc22705ea4062004c06b00ca1282003c015056e00040048025000e068c291815b0a262f6a004c0010036001c0ad8009000e068c0008bdb005a111421f84f90a1a050c0d68001002a0adc296928d06360c0c09f920e805b000400381a3002a0adc5ed831b0606002e27f85108013001c0d180010471001e0038009002a0adc00080250016148c289934f0f2a3f0a005c015056e000401286c7011e002ca4793370dfa1c041678689208a4d140488523288216ec2e5806500620e6ca79400b8c121b1c15b852307a61bf4756948f0b610026000800921720004005801b8d8a1c3c6ba400b800e000400a82b7005a002c00d85b50c5a1ba499180010012002c003802d0036182c9a781b3002a183429684ff01d20adc15e82ff262a0bd2005c015005a002404f932300020adc1438527098a002c0038063088a112421f82bd0d6a13448ee82e5031611ec2f480df0a92181c3148d0d109a107c054c0c11071027e005802d000e018c0048001002a0adc5d282ff061213fc68483d10a59002e016800700c610fc0008015013e17a415e86b5027a0d1c00588c50c1e152204fc063005a002400380a90c1a0dec04f94e48153000400a800b000e00b4031806f088a10fc2f485490c1614b428680010e1e45aa031c02d0012001c0008015056e48b428881b309fe147c0378bcb05fe06cc4ac831500c5027e0d982812589018e1d7852f0b4d00b6003934f002a000400482b700c617a4377802d0365018e000800917b621fc00340438042019c092402d926e3f0a00dc0e9023202ca004c0070002005400d86cb057e069c0d4817d0332527c9a285bb2366523c756807501924a1433186bd09fa4924a49811300de06e4004401b800e005415b81a9034e006c713850329c2010c75682eb0a221b142f3843f07a6044c29680b10ea1006e0008015056e02da003c001003628a400a82b7000e26ec012c5e72635001e000801b2172001a007c06f16aa4a943de800f0ded001e000801b002a08ec3878a29004a18fc21086c50c6e18ec31687a907e600b403180a902c6477418681250d6a03d429681b3018a01bc22d8473000e14bc793859f1e5a0f34783406398ee06ca016c2bd056e0c2417a8223005a1404288841906f614b435a834709a2027a016c5cd04ea071c12494c727890096012801b00020054015c2bf29910096000801b14520054031802525be1a4a012c00100361ea40168063017a058c11d870f0d8a28a428891dd024a1ad4186802b004a14b46a682490ea102f600a800104761c3c36280a9a08219bc989800b064224640e2821b018a080a031c0010036018c000801b0f5208ec38786c50612005415b801b000208ec38786c5005a0af4005837b01521ad41a384d1118a071410190f503d102a600d8001002a28a411d870f0d8a002c2968511203e25c4a8d8919248500b6016800100361a6451440638e0208ea016c00100360054514823b0e1e143438c806f014606e46e2401b800206a405e801b25be0baa00dc001035202f400a801b005a018ca2c94c72509)) (q (ReplayFast.packedGroup 6 0x3e5a022ccbd173d00b6041804501a600d401693b28227044c11d415d89c631f20a9c4670981044e08994aa8183030405d41459e12001c15440bb81762da4502805f00dd04e615f8e628177051461481530272309438980bb0b06309c61085eb02c5054e09c8c2506720c640a28c2909be1a7c625829d14ed04962168124827304e4340815281771a7c34086f106721b3418c84df15721b3c05d86011846074c5f14139984e04e459482b702e230a40ae802482e304e45948a05025a03fc2938c1503422f8a0b1c13916520adc374815d8002281209cc2cd0271054e18c86d110aa54dc61481458a5204b209cc015140904962fa85d7046a102c14e91bd0b9e0e2c312838f04220fd40aa83c882232a6c9a382231a99028e166801481271c3c0008fc28067414c797402999d22ee2013c0010015004e9188013001600540cf819523ae16cc0cd819d0e263efc013845b1dd63aec71a81111bd9009e1d48fb48027002c00a819f032a066c29185290a5601bc28892310052004c17380ac8027275ca6f92310b66475c7de8ee71efe37a47a8803304a21132007c16b000d002e0058007002621f4918819f036a005495392a901de003c01392df0a5214ac28a80a300de37a47bf82e72aa2024a013c2b70fce1c3a007d4bd18d202bc3248489045d002e003801310fa48c400585190a42001c0518139031e31a40f5400b8a3e01bc29186c9000e004c43e819d033e005415b840f09fe0424005869d16aa1ef41b4800e80171834142830d0016009a051c007032a02b428a818f02ed004e003819f002a051403792310026028c6ef401382a64134918831b024a004c1c180a31bc9054e0b0831a828b0054003819f03364c4a0a0c015025a0af4ab1413f88261272006c0d108ba003209ec4a325fd04ee4b18afa826f0a6448f412b8d2a1acc1974123906e10d208dc2d11a11046607f8014812f288434b89d88007000c04b400580060012003c003000d045e001817e822b000c2f1411380060462087c003051504360018c0a8213000c4ac41058006152a07fc0030e3103d6001852481e7000c40940e980064772071c0030d11031e0019430818b000c16740bf80060ba205bc003099d02c600192cc8153000c1b540a780064142050c00309a1027e00185cc813b059ca56409b80be04b204ac05f1401023e2f085df138502369a2826480fb42b44ea40718be61582031c87f04750186442864880af061493a4055828604f2016c045014d009e10f80b0802f055c26940038006015404a83a5005a277403087390006364c04a83a51266277421580550b8a16dc29d853d19b2009c25f81531282099c6bf80170c7e015c087811a80c302541d2800300e100b600180611b2601f40018d93012a015466c84bf005a023465584311b0e03bc954938880c3000c02a8d3b00c24f6c66c406180060234655809500c210c40318d8680c3000c04a84bf00c227a2046d23100a901f60018d6f0a664e22030c0011add015e00180950226164c31f82171a9d0156a7c8095000614ec29c805701524e1468b808d1afe0e54025815700aa365c1f8803b022618fc6a7821700c21f543db83b100fa13142bd83ca80fb015c29d85390152138c9c6405780ae000c6c94057800602541d2805700e32774031c0e31b2d015e02b80e3002d015e0019385194a02546c38431195634ec059402d8a7214ec9d440278a7614e42c78003012a364c66c84bf0225005e6cb8003802e000c03292a9221d005e0018065003e322400b800300ce0194034806b0b8e19e400084550332006a00bcc7100e2014c02785390a76223c44f80171149006e28188d6802f15ec12e40038006009c00d8017000616dc333802d00c6023c02b40638006006c33c801500c628cc17a4063805a006c00185b70cce015c0b886e880af018c016c02d0036000c33c8a3301ea006c2db866700fa1ba40018057005a005c1928163285e026c385815d187a14e429d8a25144e4e6c34185fb0755026e519810880fb005c02b8c8d005a045c00189370e1e056c33c866d064609ec3ca4057805a006c0018679002a28cc17a8163285e115405f8002805b006c00b80030b6e199c016805700fa023e374863f278101f602b80638006076400d8d7280af000c00d812b005b19e429c853f002a4e4c17d401b8006006c013c0ed0801006e001801700360434013802d0dbe358a016c1d91ac5009e00080170b7a16dc0138003003628cc00080170b8e045c0a085bd0b6e190451781048037000c00b801b179600b436f80630352069c050866d0b7a1c242818a330cee19e4333805705f206ec1ac4057800603c42de85c7297e0a341858095074a015c685851080c700b436f80171ac6000c00b801b179600b436f80a101e20234000866d0b7a171c33c8115013e52fc40e8355051a0d6423682cd011e2ffc2798cdd1a0e04dc657402d8006006c5e5801705d602541d285c70cf20d845498969022a251a00dc001002e16f42db801b004f1b7c6bc401b802e000c07f80010b7a171c2db8ead00360504320401b812a2abc7568a33146a4d4c66d8d191b1634146988cc71ac2137402282111285005e001822b00fa413429d853900064f942db8667002e1ba4115807d00f2122c6c7801b022e2e5422a80e880370bac4de81a4802f000c115807d0916) (q (ReplayFast.packedGroup 6 0x1d741768f4909da4a4a02ec0611d6200b402e8f10809700b4788807700c23ac400a804b029203341bf8039080a1d6422d87650a5a13cc459404b802a00b40308eb101f63c440a4807706c601640258089019a13142948c9722364ff497d87590eca05cc03f8103082618140168f1100f61f843f2909b0f561dfc8a59421165901fe094805880f7098429791b680ef01640b380b5005a199202cc0591d62018602581af005a3e1c586826d06163d8a02ec7710eae00e202cce7301f200b4788814f02ce25bc0258089019a01643a38767017205cc0ba805d0eb21d3c95b8cc92a45017601680391e2101660168f110eb600e2025c02d1e221cb43a3875b009600e4758405785da4d1a025c04b005a015c1858b0c80af0c4c025c0b500960dec142404b9ec600b4788872d0e8e1e241038f4913aa059c0168f11002a29e41768f8280730524929402f802a2752016c19b1d6206740ca8ed9033e3e1c01c802d1ec638b413684c5029a131c9298f8f0ebe1d743c68749280e016406b81f91f26157492b402d805e00b401c84c503363ac40ca8ed901f606740a684c71f1e080409783df0eba1d24025402f805a097c01c819b1d62065476c80fb033a38b40a684c71f1e0fec7c980d728e500b60ca8ed903363ac407d814d0a9a00e4262819b1d62131c7c7814d032a3b640ce8e2d005a355c3a4804b254e03ec0cf802f04061d1409787590eca0f64296839f09e6246400a88b2809738b422d8467249e035c7c9402f805e07fc1ee4039832a3b640ce8e2d0112066c75880fb033e3e1c09a875d0e9200e47c980d71a8a50b4a0380b91f1e3d8c12f845b0096015c19381951db2066c75880fb026a1d743a4819d1c5a00e47c98d451f1e035c0cf8f87011250b47b1940704be012c265852901fa02e423f8d571f321924a0b8f491122017c48c8abd002a28f202bc3fd079e3e6444894171e91012e0ca8ed903363ac407d81350eb200e47c980fd033a38b43ae87490112035c05c847908b6067c7c3942d1ec635147c787c702fe4a9c7c58d5707b20f7c1c9839f0ade00fc08493ab295100e60ca8ed903363ac407d81350eb21d3c077816703824aa439c8f7502c639cc02e8ce702a23e5c7c194a9059a3d2422088d32096335430585750c8500b603b807b0382020c01681a91db100b6030804b005a00e42228f96807301fc26b803902aa012c01682051f26036c09684c51f2e015c06a40db8a5e3e4a06ac7f707e62dda03fd34f0095015e22284491f260cb47c5404b80720c9402589d703622c32025c0611c5a135c6ee802d0856012c01c820500ee055402b85410792116c23e8f93039217a4228904f07de3e2a016c04b007201dc03f80d51c5a275c0168467093100b6788815502ce081403b8f9301b602cc7888ddd1a0200b206dc3ed02ed035603d807701aa070478840d5809611a47c9922d1bba08140d68eb107e60bf2025c04b00c3275c788404b81aa3b640258f8f00720c94102807700fe06d406d8ddd22aa037c716814b1f260f9c17e80611d61052e03f8077040a00e47c7804b01aa3b6406d8ddd22aa037c6a18e2c81bf034c01a81550296037c7c9414b87ce00b206fc49908b6493c39b874681b73e5c06d8bcb0a3e3e4c297812c81b7012c28840d581aa065478840d5835206d4041c039064a2c32030c1ab1619012e7cb8f8f009600e410280611bba00d40418f1103363ac40a580db1f2603541f390df032a1d7476c80fb0e7d036e01c80831e22066c758842b1f1e11047c583e5072a065476c80fb0e7e1d643e394f90759020e0308ddd08563e3c0258039040a01ec0aa80d301063e4c2208f8b07ca164c1e48ed9250a52a2041cf8f00960f9c1e492bb1db21d0c041944b1939020e0d3892880c310ac7c7804b0072081422284491f263e2c1f6803b02e23c440aa80db00c2020c38f8f4908b624a43c282270436037c7b1855f04be07e20b8cf8f0072066c758814b02e2020c0ce80d682e3067449440619f1e0e5401d83ed009600e4102807b00ee01fc0aa80db04e21c7c3e3878527b23e644788f630386020c22d892901be097c030408380960fb401d82050e3e1f342c982f109b6526a030c20503e500e6041807701663dd4112822d01063e5c7cc80390892300a01ccf75045a020c03082251e9200e403b807f00f61df47b1804913ae3c440b88f9301b608140ab872b0ef6077416680150a5e4eca0b8c08300fe05c42218f9682e33dd4041807f13ae3c440b892ad1f2d05c622d8225045a01847a4803900ee01fc03d877d1ec60124102915324fe05c49168ed91c5a493c3a381570e5d01867cc83f507e20fac7c98f8b1f1e100c9b1839900c1020e7ba89d71e2208947a4803900ee01fc03d877d1ec601241168f991bba020c0c481af035206c47588ed91c5a0fdc069820500ee01fc38f82fd07921d0c7c9842b2896116c24c41899e2205241838eb08107275c7888ddd044a3d2403b807f00f61df47b181c3040a3e1c0418e2d031206b47584189840a01dc03f807b0efa08b41128f491ec6070c4eb8f111bba3e1c0418e2d01a63e640a494170eba494c0c3c1a71db1020e0698f63010650b43a38789259d058e0b1833a82e3034c06681711bb9060e03f820507b20e4c49e417fa816469471680d724b505dea2a8f8a82e348b471641639796) (ReplayFast.packedGroup 6 0x2e7a02ac055013e2eba02ac0b100aa15ec2be8bad014e2ec204fc0b100aa15dc34f8447158608dc1d9809f162d02c634f836710d248ac0588ac280ab201c34f8367204e2c5c06c80a7175a094c192868301ae1acc15e87cb14c650142a3805503a22b0c17c82b910c9036634f8bb120f621ac40b80d881af0d9c5d790b310d6205c06b8bb101b31dd453140d7900e1a7c0538bad04a60c9440f8baf0bf6158c0f89027162e0af4ab180d681631a7c1b38869216641e45d7860103a62e7a02ac0a7175a1a0c34f8807124a248430d80b1162e0af402a8e61175d01560538bad0d061a7c40386bb064a207c49289210c3602c458b879d03e2015406bc0a7175a1a0c34f86bb064a33a40a089e881631a0c34f8367056a0cac16e9399046e204404681570f72211c0ea838b204e03642c282a2814f0d9c058886701ae029c5d940d786ce146c8598baf0d660cbc33f82b7162e0ad434f866081631c84058921d176502c6049812b175e0d9c859809f90ce1eac04f40a7825642cc5d7409f93d20d9c04f80431156298a04fc0bb01fe33a2049c01513d102062068481086501e60a1950e8087280c0008a750162020460e807900862d9c1b38093183610b407e8ba8812701e40408c1d061e305c0218b670bce1bbc9cc82b7164d020604f8c070d9a02042948c1e80f302c40498adf008601e405d8b6706ce18c40538cc3201d029e0218b6706ce029c43787270a5e0b74593922100a9029e34f807920f1024e05d8093183e29d4301804316ce0d9434f907910de1c9c4d88a028127024c0538b27056e009428940a780862d9c1b295750c2a306c98c8c1c8087010c501409b815e01ac1dd40438086307c34f80a715be0ecc437872706d229d44d880ba8087005415f82b70136027c60386ad00864af204dca03002a035c60f80a715be0d5c60e8a7505de06e404d40d78a5218c206ac13b0091029e05380b18cb2307a053ca03002a527c1ab8a75183a017c03c81df180d027e26286308127306c2958be1140602ec0dc805b14e9023615a83670b4a4502040c6f11406144c04940798bf6180460c81d317c101ce2bb844713a901be7fd8ba280db41548c68f6c80130024046406b801210ba034c00903f9019e004806c80cb00241dc405380122112028c0092845013e00487da809b002440c404380121faa018c0090fa10086004878a803f0024018401b80120202007c009266e1b1c38086fd01c617a441185290e160adc304800f208a007c1a8400f8012038c15f82b7048a090400d8513073612e405380b1066a0ccc18e8cd7001e01e461c9249077d007e08a80c503c1006e2898cd0801f46cc95c400982d6003c0d4807301aa0084037800900a6007c026804f008624c44df852f22ea035c0f7400f801e01cc06a802100de0024033806500d201ac7db801b101d003e034800f00ca0144155807301b6005a028c0d5002a0afc010805101be041c731852c80e7027c03980d481b7003c07d407381f20052010c16b0042007c026804f00e6046c28e80db03021e5206dc0db023701cc04fc00f0e2501ce06a800102d6017c06a806700ca01a403580431a12147c46b40098012003c033806500d6127c03981c100ce0194026804f00d201ac0d9852111ad01ce06a800900e6003c00a809f0e2635b204fc00f00ca01ac295849e80e7003c032806b093e14ac032800f0012014402680690e220ac41428017195a2524475402382363f0a004c1a902d6007c06a807303ee00241b8802306be08ea039c00901aa010c0398023801e1c04388400986e2003c032801f004601ac362849f0012106423585ef0252027a007c00f01a904be4898eca82530dec12441258bea2f1207ec5ef00ad03ee4a488cb052623aa07cc051009e1abc1bf8d1481bf0ddc06f40db8d5e0dcc06d40df83b6237c07940db8586448206ac0d500a2013c06d888106fe0dec45689d50d3e276c15988751fc60c941a380de81b70dc406ac0db0042007c44d816b1f6e060428f80d481b7019c03281c11f6e059c0be889301b622b434f80f90686221a07cc051020e149c4ea8b93111d037e447889b09b6223206dc89b0a520356271888e817317dc94040b78826194432f899a816b0aa482e801681070a4c4e7407f88222bc203dc29913a901de256932e80c306e485f92d680b711fc2fb861c80b320044358a9f09e9015e2fa85d7053a08d4a0f840b105a08f2025c2150432188a024c2a9002d00f62fa8367024a424201cc0b7084900d613c811c805b01248c54017802e38b40c380171c5a01847c980e5005a3c4402c8ddd01a600d401c911900963ac40a4804701f60614045842b08d23e3c1f4928f0eba437c0d8846d1a8631ac6fa83ff1f323e2c02d803d041a39cc7a480571ec5018602c80392232012c75880171c5a00b478880611db215c41e384c5098e502c7c74061802e327201cc759005a3c440258eb1002e38b401c818680b3005c9a78e2c8097005c0d68e2c802f012c76c81a9005a3c44635804b1db200b47cb80171f2606a40d18eb10a06016458694331ce6021ca5484410a21005e0168f1100b2033429783f3002e1314096405d898a01ba025c04b00b300047c1404b805a3c440308eb10292033402e81bf0096016403b8f7505c63e0a03bc04b00c23ac401680591e220334192803922ce)))) (q (q (ReplayFast.packedGroup 6 0x30403780c116f620bc3ec829d081217dc2ea861b270e025421b923d0b2236146c4805b086a20941c2824f1f563d6c17090ea812b06d402d406f853a186c373880f1f2616d42dd806e81031a7c343832b056a0b7442788b9131e0b52039c4090bee17543ee87e3102e209c21a9157014a02e2038c51d0a2101be15494df043a4ad2036c9cb007a288a02cc06d00b227fa036c9f70a52138c4fa405590ba205c02a40658856239a02cc03d13890156310957300e5013630982011fca01e414683d501860192024d0f30fad00f602a861b0de200f42bb8a1f009215f42bb869f0bae0a742fa907503a2013402c907910d61e4c40b8257046a0b4a026c0490aee41d42be861b0de20904038836f246a111c0b3805f2a7e04440268a21027e27ea02cc4470fad012630d86f10e1a01242be85770bae17d422385af146d01562eb829d107a01bc41640539232111c7f2807903a60e7ca0d404d8aee15f42238a168073284c015cba310ce1c84435804d13aa00e450d85d300550136378861b04be272401ec713009100e601e8a17102e17d402a85770af228548bd8cb3007200a44e4804d00a641da02ac817104217d4975883f00520f144e485d7009a1884029c9f508ee1064480404d8bea11fc83b403d902e27242eb803d0a4227d49908446807b1f8c2fa8a1103a63f944fa83c5264900e640b85f5090241dc4e4402ba5a62802012d4f900990026021803d00aa0d5ca4f802500122b9c1b48a7b0176065c43787271362282a004c02500aa0d5ca4f82b70086179c377802b02ce05e4288800906c64d1402f866300a616241b48add18be2b92004c055056e0d5c2f386ef00561444012804306e20adc1ab819710d620840b38209094623340bc949f057e1b149a280090cc6014c20d85770b120f14085883f00723032015c02b00a9009602a82b706ae016401280bb00be2d5202cc03d187602ec294920080ab005402f8c11017500f601e805900aa10ac8cf4059807a0054058404b909601b201ec095009a0254021804b010200f402c80ba8103005450340598bea10340408058812b012c04a402b86ae00aa04ac61b00e22344618803d0d3e0a742eb80bb09020492038c357067d012e02580ba809b0054507404b8096186c0268a7f0e26177405a855b16590136021804d09c6017c539404d8ba20a7402683b500aa160c04a85dd11b5013614e804d0bf208c402a85d10a6a1b04206925924e1013614e85830bba2aa415b8357057e015420684e30c4e2b7441786ad020a013484d813c8097010c02585f5170a160c435881725d601142f780708097010c341804b007901b630d806c809722d42c185d10a6a17d45d18559186621ac1f781592256205c44184f10a8e188441e804b0fee120c12588bd281101c621585d10a6a17d435f869f170a1a0c2c1855910d6219c61984e309de13b41d2912b1042205c84d804b0a8e1884977883d08ee12143e7807101b6101c20b8453127a4d3c49d894d07ae257206dc82709ea092c25588bd1279014e0bd80530cc5036603380148093186c14e804881af319c0964095881a1204091862680cf1ad40844055807a011402a801500cd01b609b804880cf283c05d80670c96277caba89e309c60252033c61713be1a1c19585ef138e175c14e806d13c60ddc079824100ce0d54203841d0832059c02189f3017220c441788072136548427d8a090cae5172036c9df138e1774503869525620a742eb832b0c3617bc19c87a706b207442958529097641d4a12947900d9015601e804500aa02de50780b1817614a463340938d5e1c4a02ac0550c36024c15f83570e260ed409b80bb037205141bc8195069d024e0498b7314aa175c14e80bb01621efc40b80b9099102c605d81b914aa0a74a69839106c60c9435780010ce9024e02a82b7017606e40498043013f00044f240938c361c4c1c6852b0a52166a02ac2b70bde0004374403d8c3601142f786f10bea1c4c02a82b723de1ba45c2886b10ce21bc3c988170f561c9c00089c7111600f44f1405580aa1a7c30d86f10e2602ec2eb829d002e1644876904d024a11dc47a832b002a277a02ac015138d0116002861b008a0154561829905520186389801680ab01545d9806116a2156c0494061808a02da02ac093008a2ed402a8b5113d2017c0228bb500aa2d440028ba72016010c09c8ac305320da4030812c800b0014022c0bb0a52138c5d34005800a01145618bb5013e2ebc2ff86a506d22ecc83c88670e4220ac531409f81262ed402a8b5101ae2ec2022c093013e2d440228523016d027e09c8045808a2e9c02180b101b22ed41da8bb314c61a042f0809e81b302c40228ba700862ec406c900b176503662f38511120902c65a880b1016f01545da40b1976202c45c88bb2816300145d78045174e1aa45d380430952487434085ab016e14ac5cf404580be2d4402a80b0800b024c5d88045176600145da805516a2035e4f480a786ae002a002c0a7008a2ecc36282b7004a00144f440a78d6201145d985e7056e14a45da805516a20afc48280f50a2101160538045016314a45da40458d620adc02a8b51057e03d402180450872430c56140a78d022e9c35180a701622ed402a8b51057e398c561889714c502c629180a7974e1a0415b804320162ed4355832f175a176404fc52b2676) (ReplayFast.packedGroup 6 0x3422026c065000a0204378852100de0132022c081000a0304878886d0e4a01cc26d80650a4226dc0dc804480e7019406084c519d1019600280810de21c4c2f7850d083a537424d817d00f90016a7c800501020d9c0608065218221b43928025056e147c06b84e3037226dc04f802880cb147c060852119d500960128064800b147c06b8015056e027c06080150a42021c002808d09b62d6a002c08700e621b43928015018206e430d89b701fe00a426d800480e71b14040801521e62264039408d81fe2d72043c0a70029020604080c0810b009405e40818102148c507851f010d0206291801501fe2d5203bc57911fd018e003871300c500e601c8a1c809314a406b4025812a14a41668015004a025402f94f9009200d44ea81fb13c5012616680150182009434f8085012a0124434880709da409ca7c87a510d62084433805f00ee17eca80858113c60b740de808080ef0cac34f86871442228c5b087d7056a0b74046865d05aa06f410980768093017c34f83b313aa00d40249202812b0b3400a80d68117138c060408980122dca043c4db1439021606082cd002a147c6334025859a0092041d4f9141d01fe2118f168097138c50840459416012c022407d86b2006203dc0151542118201bc037002d01e64e08f9b070e3db203acae7052629ea039c011005a2d82037c06f13f901c61af8018806b00d403c8fe5047e090c163885080d740440938101069d019600a80bc80b3043422b40538e1e0062027c6cd0e220d7400c40478d5e01f201dc03b056e1b9c2f391ed00020dec01fc2a9007e005a01dc2b70dce179c2da881b24f6011c01d804d93de270c01e89f0808f030415b86e70bce206c8cb86c5008e019ca0e804d0a4e15ca026d2310b6624b2023c03b01ad00fe4ea807b010500ee00091ec806f2f9c03f403586f60132016c2bd00a5008e03a80be803723bc28940198032006c01d8f24803700646ba819d1c6a034406580cf1f7e37b47c1801b021a4a9c214401b8c5e043a00cc02d1f42030401184db003645ac01f8e3500323aec0278e8301ee21f400b8195033e04d47758fb50eba022413484a4805b013c01195190182136c00d8fbf07e6006475d8e8301ee00dc192807104d5008e00c8ebb009e3a0c07b8147010a01ca00dc0191d76013c741808b0036008c043401b8182016404580351f760fec00c8ebb009e3a0c07b8147008e35d40778545093210ac01684c509c246941ec925708de3ee41c98607030624f41d6801b0f6e05943aa8fa1023e0864166914d022e3f12016c08b00323aec0278e83127e0654016403580b2006475d804f1d0603dc0a3804707d2131c0458065012a03bc0358fb9006a029421580a308bd02960058496806b006475d804f1d0603dc0a392c3006a10ac2c38df51f8902560278e8300323aec011893e811711dc0278e832a3212fc7e18441014a1f7a02cc03f1c6a006475d804f1d06116c02c8467163a3eea02cc0c1009e3a0c00c80591d7501ae1ff809480b313842728059127d00fe060803f1f7601ac0454095840a01c40b2801a80d7006475d84c701ca11b40ce804f1d06006475d80231f8624fca8c8441092500fe060804f1d06006475d847300d600fc0ce916b01ca0fec24c8fc30882546449f403f80d611cc00c8ebb009e3a0c07b8147098a136ca058fb9023a1d4c3e4808b01ca0fec1608499072610ac01f406b80d6022e0ce916a80d7069c016405980323aec0278e8301ee051c1f983ef07ee01647df8fb91f8a008c03581310eb21d3c045914d09d22222045d39708823f0a042c0191d76013c2438e8280e70474051811e80cb00dc9f190df002a1d4c090400d8eba0f9c006402d9dd6013c741802d1f85013e027805d80ba1ce47df405d80ca013c00c8ebb00ba3bac03980c901da038407380171c6a37b40a683f3010a116c22e8fbb234a3ee404587590eba44643a4831727620a44a03408b80ba3bac00c8ebb029a494a042c019125e3aea039d3db009d01960278d752582040c03393aa809f0194775804f1e4a006475d8fc3018245ac5e58ded00e6131406b4073992e1d6488c8149010a022c935842b09e61442032d3c903522c52027c04f00bb4e9415b8fc305d6140c477404f9dd608ec7e18bcb1e4a006475d8fbf22d601741e3403b81a601cc6f6402d97962b6a00cc19b1e4a02ec058916b1f86025405c81a3060e3bac7da81ad02be055c71a83871f0600640278fb91f8a00ec06194070e8e00b403240c384da0192058cf250162055c0d781a3035a3ed47758e35074e09b47b3830b0ac901c67d0821100e23d4a05dc0cd035a38d205cc1af162902c60ad81a31a1102965cb8518812b0fbc1fb83e900b23ee47e28fbb08820fe423381530c7a265c24b4073819a4d3c71a40719f42082c10c8f67120e3f12032c30b1ecd01661f483ef1f760e647dc401984520ffc078801880ab06e41b3900e8097012c02c806529f2283434085f70baa2ff48b280551411012e032842b0c36012c03784970182138c2738a0100e23ef2037c04b0c360cfc060805900de139c503406f89ce4bbc5078ca91059012e032842b0c36012c36d86e3092e3f72025c06f0dbe0164032842b0c36125c0608d911b1a012ca7c8a0f174601cc435404b8dbe53e4025406f80b20194215861b092e01bca7c89c680df)) (q (ReplayFast.packedGroup 6 0x8c00883390d16075c024402b805a030400e8529005500b62958023018247c442a90c9094e42ac29484db17dd00762918011003a030401684db18b900b60118011067203fc027401d81ba008a00dd5390da5004600d85230021006e00880230d16006c5c3852b0da62d8ca76885480370044019816700cd0046019816700461a2c02d86d3003221548648ffb0036004491a805b000200fa008c0230d162e1c5ce84a721564cf400e8b6316fa430c008401b80461a2c36988551ff6016c00c803302ce1b2401a8b9d002243cc38e802d003500d6011868b0da621547fd9235009900ce011868b006600d402186d310aa3fec026c5210a3e013444c8af121e22b62008c01111322e72021c523006500d601980230d16148c36988551ff655045ce90f30e3a074c01a8b6321e22df2019c0230d1654745c380c100be00ae26d8c428007000c012c05f0091008e019805f004a01bc01583670d3e1bdc43387ab213601a401188c7008501be294803280d300cc25786c901b2010a033c06123ed00ce0338032803b01a400e88671fbd000e37880010005015e4e5900b1391012602b8049000501a684d87210c9d014e09b8074806f018401b400980120062001c00300a5019e001815c80cb000c487406380061c3a030c0030e29016e001871080af000c1af405580062742022c0031435010e0018a3a8083000c289403b800628fa019c00318b500ae0018c8e804b000c5cd4023800631b200dc00306b9004e0018518801b000c175400b800626e2004c00306c1001603880038006002c00480050a2201ea001c00900060304006852b0372006a001c003001600941ab82b70e264442006c0250662002e00580130a52000c0064013801604b40da80130037000c90092a500b6166a009c00b000614ac006c7130012009415b80012222004a005c00900020034294800d00160094002802a801b001401282b700061c4c00d840e8017002c0318033004600340018591004a0adc36286fd017d00ce004802300060aa430b80250d8a044c01d4023804a0adc00180090e264444a55823a801b009400180090f520bcc40a400b80060034030800d002e0024031949d07b6009415b86c50dfa1bfc011800a801b002400681b901810036004800d00020062006c041001a00240228003008604bc0b78055000a04ec36f805718de0d9c019405780124d3c1c08795050a0c2c2614045801a000c52e8293002200245c781b9008a00ce1bd8032808b0104006800314ba0a4c0088009171e06e49a7836307060a140d9830b00fd010e001800d00824d3c0228a5d0526010c0084045804a00ec0018041269e001406080650276010e012803b056e000c00480450e2500360218009018206e40068ece80870a6414e804100121b1406081b90086043402b80670022186430b8a53053e298202bc02500122f2c01d80eb24da1b140868477053a0adc001800502de04ec30c86170c264aac0558a91151a464c1b38b9900ee2342022c38126920004377404380120a7406081b9008a010c033805714c214ac2948a530ff6295a02bc29f00ad010e00481b9053a00140b78043049901160128009008a26fc4af82e30031011614e804514b611fc02bca530a4e295426d8a56808b0a74004800502de0154021c47f14de149c02184db150101060208009004a01140018005126208ec1718b0d066e0e24767816f06f60352020c04500060024020829d171e06e411d8025001224c417686e080830094001800914ba0a64008893104760b8c1bd8040808b0024681804500061b1404980e8808b015c034800314ba0a64037801106f60112037c0110012340c01286df05c60dec2cc40698006015c14e8b8f0526004438980090372340c012838100c6130c0198dc505ce09448ae40678006001452c829d170d015e0048d03004a000c0028057018206e4032813b0a520e0403184c31b8a3c6417382a122b9019644e800880c70004004405780061c4a02ac003000a2a2c14e8c62801b1674004400b8d8a02cc64485ef018d000e98c80090002001c005800d000632c4002805680071a7c00480010182065400a819f23ae06744eb92a7036a1b14a7c8a5504c6004415e88bf0006019c02a90b4801b00240038005001a53e4044400d801206540ce819b036a0014006816f00ad0036002800d00af53e4021400d8012030400a82b700021b1443b82bd1d3238445aa880b0142138c27781330a6200347714055866a01440344009a9f202dca7c808b000a1b1450080430012278c566808500ce128c855852713e5013638980b4806f0aa401b4045938201e41c283891eed00ae16c80a8800b00ac00a80ff0056005415b8045000a0304290804d02fa0d5c15f922913ca51d400984970b521082026c02b009a011406080810a42018c2f7850d037201545ae805b14ad01562fa805714da11fc02a40638056020402685f5018201140028521005216a4031816900aa295a015c04d008a0304040851f0055018e14b8b5c809b013400a80ff0102018c1b3804d002a0adc06081b9008a0014378852117de43044368725136e30dc0144063809a005415b80c103720114002806316fa0d5c4f28a2d00262a147f7802880c70464026c045000a147c50c4045808a019400280810de21c4c026801500760004009850300c6) (q (ReplayFast.packedGroup 4 0x172004c0490012030402f84e3008900260068009001e14840b689c480131784340800d00921bc40318009057e1a7c00b8e6313aa180c8d54017801a00743788025002e14b200ec00d0de2018c004802500921a7c4e486811056178454e885513ea3fec29083b31422275404e91d8802f003435380492016272c80a86030bf6025a007c02500ae003606080850092003402f80830a46003c29580a9011e487425188552192005c01489eb1152279a00bd0b1009500360248371003a012400680170482421c0b3817d00da008c4e98915141d005e005801680470094024800d00721a9c01e91b1138d0076024800d003a00ea00fc52300c5007601e805480231abc03140038022000a006c61b0019006e04d8002802f186c01f400f801e000a003c0070005004e0578002802300540078026801b0de4006801100c20004023400d802600348098011005d00369a286af0d960adc071904523ae031401885bb0b86026400f839b001a01644c64013802e51640098011000614ac24b88ed1f79005e90c80170022404c4ea8013032a024403594c4802f0044809900710862754009819501221e44a62401180c214a412f80370022005c88084db00a5004635780648007112c294844b0022000c61d40118022008c345801d005600b400d8c6e805b) (ReplayFast.packedGroup 2 0x24000800b000e002c00a82bd001a0bdc9538021000a418400180630035001600a82bd001a0bdc19a82fb044a4a9c0288005003e065402080ac801b0034005c00b003100360038161209a1ce4006800f00264184002400f802a058415b801100c61b1c05f400d8016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34261 : (runProg 6 (evenMask 217) (s34261,get4 s34261 0) p34261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h44 h46 h60 h64 h78 h79 h86 h91 h96 h106 h111 h112 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34261 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z961 91),(R (R Z4859 u78 78) u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1860 68),Z5745,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2820 53),(R Z6883 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3996 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1167,(R Z5157 u86 86),Z1167,Z1167⟩,⟨Z2044,(R Z5852 u112 112),Z2044,Z2044⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7135 u30 30),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u65 Z421 65),Z4298,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1369 91),(R Z5292 u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u111 Z2323 111),Z6270,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u111 Z3247 111),(R Z7407 u46 46),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4622 u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u79 Z1599 79),Z5558,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u60 Z2675 60),Z6646,(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3495,(R Z7650 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R Z4878 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),(R (R Z5768 u106 106) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2880 u64 64),Z6953,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z242,(R Z4030 u78 78),Z242,Z242⟩,⟨(R u32 Z1202 32),(R Z5183 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2082 u112 112),Z5986,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7192 u30 30),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z469,(R Z4473 u106 106),Z469,Z469⟩,⟨(R u91 Z1392 91),Z5364,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6358,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3331,(R (R Z7449 u30 30) u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z742 79),(R Z4672 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1703 65),Z5654,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2724 53),(R Z6721 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3563,(R (R Z7696 u30 30) u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3840,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5057 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1961,Z5791,Z1961,Z1961⟩,⟨Z2906,(R (R Z7033 u46 46) u64 64),Z2906,Z2906⟩⟩,⟨⟨Z310,(R Z4158 u86 86),Z310,Z310⟩,⟨(R u121 Z1271 121),Z5247,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2152 44),Z6077,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7271 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4530,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1471 u30 30),(R Z5399 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2560,(R Z6454 u30 30),Z2560,Z2560⟩,⟨Z3380,(R (R Z7485 u46 46) u64 64),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4730,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1763 u106 106),Z5679,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2744 117),(R Z6778 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3619,(R (R Z7764 u30 30) u46 46),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3879,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1131,(R Z5114 u86 86),Z1131,Z1131⟩,⟨(R Z1998 u47 47),(R Z5818 u112 112),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2929 57),(R Z7091 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4222,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1325,(R (R Z5270 u106 106) u112 112),Z1325,Z1325⟩,⟨(R u44 Z2247 44),Z6174,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3202,(R Z7353 u30 30),Z3202,Z3202⟩⟩,⟨⟨(R u68 Z583 68),(R Z4582 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5537,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2634,Z6526,Z2634,Z2634⟩,⟨Z3430,(R Z7574 u46 46),Z3430,Z3430⟩⟩,⟨⟨Z894,(R (R Z4792 u78 78) u112 112),Z894,Z894⟩,⟨Z1817,(R Z5709 u106 106),Z1817,Z1817⟩,⟨(R u53 Z2762 53),(R Z6835 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R (R Z4863 u78 78) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),(R (R Z5754 u106 106) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2834 117),(R Z6897 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4010 u78 78) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1179,(R Z5164 u86 86),Z1179,Z1179⟩,⟨Z2053,Z5864,Z2053,Z2053⟩,⟨(R u57 Z2951 57),(R Z7144 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4382 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1374 91),(R Z5297 u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u111 Z2336 111),Z6294,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3259,(R Z7424 u30 30),Z3259,Z3259⟩⟩,⟨⟨Z663,Z4642,Z663,Z663⟩,⟨(R u32 Z1623 32),Z5564,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2693,(R Z6659 u46 46),Z2693,Z2693⟩,⟨Z3501,(R Z7663 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3809,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R (R Z4885 u78 78) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),(R (R Z5773 u106 106) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2890,Z6976,Z2890,Z2890⟩⟩,⟨⟨Z251,(R Z4042 u78 78),Z251,Z251⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5198 u106 106),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u57 Z2095 57),Z6006,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3013 57),(R Z7211 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4486 u112 112),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u32 Z1406 32),(R (R Z5375 u106 106) u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6377,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3341,Z7455,Z3341,Z3341⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4689,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1724,(R Z5664 u106 106),Z1724,Z1724⟩,⟨(R u53 Z2729 53),(R Z6730 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3589,(R Z7711 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3859,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1070 u86 86),(R (R Z5066 u86 86) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1968,(R Z5796 u112 112),Z1968,Z1968⟩,⟨Z2910,(R Z7052 u64 64),Z2910,Z2910⟩⟩,⟨⟨Z334,(R Z4174 u86 86),Z334,Z334⟩,⟨(R u121 Z1279 121),(R Z5251 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2215 u47 47),(R Z6098 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7295,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4550,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1481,Z5408,Z1481,Z1481⟩,⟨Z2585,Z6469,Z2585,Z2585⟩,⟨Z3386,(R Z7511 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4759 u78 78) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R Z5687 u112 112),Z1787,Z1787⟩,⟨(R u117 Z2750 117),(R Z6789 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3637,(R Z7781 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3883,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1137,(R Z5137 u86 86),Z1137,Z1137⟩,⟨Z2010,Z5823,Z2010,Z2010⟩,⟨(R u121 Z2933 121),(R Z7108 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4238,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1329,(R Z5275 u106 106),Z1329,Z1329⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6206,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3206,(R Z7360 u30 30),Z3206,Z3206⟩⟩,⟨⟨Z605,Z4590,Z605,Z605⟩,⟨(R u32 Z1562 32),(R (R Z5544 u106 106) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2647,(R Z6538 u30 30),Z2647,Z2647⟩,⟨Z3451,(R Z7601 u46 46),Z3451,Z3451⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4839 u78 78) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u44 (R u4 Z1827 4) 44),(R Z5716 u106 106),(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨(R u117 Z2782 117),(R (R Z6844 u30 30) u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),(R Z4868 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1883 53),(R Z5759 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2844 117),(R Z6922 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4018 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1183,(R Z5171 u86 86),Z1183,Z1183⟩,⟨Z2066,Z5954,Z2066,Z2066⟩,⟨(R u57 Z2955 57),(R Z7159 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z440,(R Z4396 u112 112),Z440,Z440⟩,⟨(R u91 Z1378 91),(R Z5330 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6310 u30 30),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7433 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4657 u112 112),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5570 u112 112),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R Z2714 u124 124),(R Z6671 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3530,(R Z7674 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z4890 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1937,(R Z5778 u106 106),Z1937,Z1937⟩,⟨Z2896,(R Z6991 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4124 u86 86),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5223,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u121 Z2123 121),Z6030,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3039 121),(R Z7237 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4498,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z5383 u112 112),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6394,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3355,(R Z7464 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4693,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1736,(R Z5668 u106 106),Z1736,Z1736⟩,⟨(R u53 Z2735 53),(R Z6744 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3595,(R Z7732 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3866,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R (R Z5081 u86 86) u112 112),Z1088,Z1088⟩,⟨Z1972,(R Z5801 u112 112),Z1972,Z1972⟩,⟨(R u57 Z2918 57),(R Z7067 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4186 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,(R Z5258 u106 106),Z1302,Z1302⟩,⟨(R u111 Z2232 111),Z6126,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7310 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4561 u106 106) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1497,(R Z5522 u106 106),Z1497,Z1497⟩,⟨Z2606,Z6486,Z2606,Z2606⟩,⟨Z3415,(R (R Z7527 u30 30) u46 46),Z3415,Z3415⟩⟩,⟨⟨Z864,(R (R Z4766 u78 78) u86 86),Z864,Z864⟩,⟨Z1802,(R Z5692 u112 112),Z1802,Z1802⟩,⟨(R u53 Z2754 53),Z6798,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3645,(R Z7796 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3907,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1153,(R (R Z5141 u86 86) u112 112),Z1153,Z1153⟩,⟨(R u111 Z2020 111),Z5837,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u121 Z2938 121),(R Z7114 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4258,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1334,Z5281,Z1334,Z1334⟩,⟨(R u44 Z2264 44),(R Z6230 u64 64),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3211,(R Z7373 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z619,(R Z4596 u112 112),Z619,Z619⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5549 u106 106),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2660,(R Z6562 u30 30),Z2660,Z2660⟩,⟨Z3469,(R Z7639 u46 46),Z3469,Z3469⟩⟩,⟨⟨Z917,(R Z4848 u78 78),Z917,Z917⟩,⟨(R u4 Z1834 4),Z5723,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2806,(R Z6852 u46 46),Z2806,Z2806⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R Z4872 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1900 117),(R Z5763 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2848 117),(R Z6936 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4023 u78 78) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1191 32),(R (R Z5176 u86 86) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2078 u112 112),Z5970,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2981 121),(R Z7178 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z459,Z4414,Z459,Z459⟩,⟨(R u91 Z1388 91),Z5354,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6342,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3319,(R Z7444 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z737 79),(R Z4665 u112 112),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1689 65),Z5580,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2718 u124 124),(R Z6710 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3536,(R Z7687 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3832,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4897 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1952,(R Z5784 u106 106),Z1952,Z1952⟩,⟨Z2902,(R Z7005 u46 46),Z2902,Z2902⟩⟩,⟨⟨(R Z303 u15 15),(R Z4146 u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1253 57),Z5227,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2131 u106 106),Z6050,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R (R Z7253 u30 30) u46 46),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z523,(R Z4514 u106 106),Z523,Z523⟩,⟨Z1447,Z5389,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6442,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,(R Z7473 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u32 Z774 32),Z4702,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1750,(R Z5673 u112 112),Z1750,Z1750⟩,⟨(R u117 Z2740 117),(R Z6760 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3614,(R (R Z7747 u30 30) u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3875,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1100 u30 30),(R Z5107 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1976,Z5810,Z1976,Z1976⟩,⟨(R u57 Z2922 57),(R Z7078 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4208,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1314 u30 30),Z5264,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2239 u108 108),(R Z6154 u46 46),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3196,(R Z7342 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u44 (R u4 Z566 4) 44),(R Z4566 u106 106),(R u44 (R u4 Z566 4) 44),(R u44 (R u4 Z566 4) 44)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z5528,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2610,(R Z6494 u30 30),Z2610,Z2610⟩,⟨Z3424,Z7540,Z3424,Z3424⟩⟩,⟨⟨Z885,(R Z4776 u78 78),Z885,Z885⟩,⟨Z1813,Z5700,Z1813,Z1813⟩,⟨(R u53 Z2758 53),(R Z6819 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3672,(R (R Z7829 u46 46) u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3984 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1160,(R (R Z5151 u86 86) u106 106),Z1160,Z1160⟩,⟨Z2032,(R Z5843 u112 112),Z2032,Z2032⟩,⟨(R u121 Z2943 121),(R Z7127 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4282,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,Z5287,Z1338,Z1338⟩,⟨(R (R Z2319 u46 46) u47 47),Z6250,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7394 u46 46) u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z637 79),Z4617,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u79 Z1595 79),Z5553,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2667,(R Z6614 u46 46),Z2667,Z2667⟩,⟨Z3488,(R Z7644 u30 30),Z3488,Z3488⟩⟩,⟨⟨(R Z942 u27 27),(R Z4853 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1848 68),(R Z5734 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2810 53),(R Z6865 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z966,(R (R Z4860 u78 78) u106 106),Z966,Z966⟩,⟨(R u68 Z1863 68),Z5748,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2821 53),Z6888,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4002 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1174,(R (R Z5158 u86 86) u112 112),Z1174,Z1174⟩,⟨Z2046,Z5856,Z2046,Z2046⟩,⟨(R u60 (R u57 Z2948 57) 60),(R (R Z7136 u30 30) u64 64),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u65 Z422 65),Z4306,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1370 91),(R Z5293 u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u111 Z2325 111),(R Z6278 u46 46),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u111 Z3254 111),(R Z7410 u64 64),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z653,(R Z4623 u112 112),Z653,Z653⟩,⟨(R u32 Z1611 32),(R Z5559 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u60 Z2677 60),(R Z6650 u64 64),(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3496,(R (R Z7651 u30 30) u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R Z4882 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1911 117),(R (R Z5769 u106 106) u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2881 u64 64),(R Z6967 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z248,(R Z4031 u78 78),Z248,Z248⟩,⟨Z1205,(R Z5186 u86 86),Z1205,Z1205⟩,⟨Z2083,(R Z5990 u30 30),Z2083,Z2083⟩,⟨(R u60 (R u57 Z3002 57) 60),Z7193,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4474 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1393 91),(R Z5366 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z6362 u30 30),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3333,(R Z7451 u30 30),Z3333,Z3333⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4674,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1706,(R Z5656 u112 112),Z1706,Z1706⟩,⟨(R u53 Z2725 53),Z6722,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3564,(R Z7701 u46 46),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3841,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5063 u86 86) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1963,Z5792,Z1963,Z1963⟩,⟨Z2907,Z7038,Z2907,Z2907⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4162 u86 86) u112 112),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5248 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2161 u46 46),Z6078,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7277 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4534,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R Z1472 u30 30),(R Z5401 u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2576,(R Z6455 u30 30),Z2576,Z2576⟩,⟨Z3382,Z7501,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4756 u78 78) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u106 106),(R Z5680 u112 112),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2745 117),Z6781,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3620,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3880,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1132,(R (R Z5128 u86 86) u106 106),Z1132,Z1132⟩,⟨(R Z2001 u47 47),(R Z5819 u112 112),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2930 121),(R Z7094 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4224,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1326,(R Z5271 u106 106),Z1326,Z1326⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6178,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3203,(R Z7355 u30 30),Z3203,Z3203⟩⟩,⟨⟨(R u68 Z586 68),(R Z4586 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1553,Z5538,Z1553,Z1553⟩,⟨Z2635,(R Z6530 u64 64),Z2635,Z2635⟩,⟨Z3441,(R Z7577 u64 64),Z3441,Z3441⟩⟩,⟨⟨Z899,(R (R Z4816 u78 78) u106 106),Z899,Z899⟩,⟨Z1818,(R (R Z5710 u106 106) u112 112),Z1818,Z1818⟩,⟨(R u53 Z2763 53),(R Z6838 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R (R Z4864 u78 78) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1877 53),(R Z5755 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2835 117),Z6904,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z188 1),(R (R Z4011 u78 78) u106 106),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1180,(R (R Z5165 u86 86) u112 112),Z1180,Z1180⟩,⟨Z2056,Z5865,Z2056,Z2056⟩,⟨(R u57 Z2952 57),(R Z7148 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4388,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1375 91),Z5303,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2346,Z6298,Z2346,Z2346⟩,⟨Z3292,Z7428,Z3292,Z3292⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4646,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5566 u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2699,Z6666,Z2699,Z2699⟩,⟨Z3503,(R Z7666 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R (R Z4887 u78 78) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,(R Z5774 u106 106),Z1924,Z1924⟩,⟨Z2893,(R Z6978 u46 46),Z2893,Z2893⟩⟩,⟨⟨Z254,(R Z4046 u78 78),Z254,Z254⟩,⟨(R Z1231 u86 86),Z5199,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u57 Z2100 57),(R Z6014 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3036 121),(R Z7214 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4488 u112 112),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z5380 u106 106),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6378,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3351,(R Z7457 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z748 79),Z4690,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1729,(R (R Z5665 u106 106) u112 112),Z1729,Z1729⟩,⟨(R u53 Z2731 53),Z6734,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3591,(R Z7719 u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3860,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1077,(R Z5071 u86 86),Z1077,Z1077⟩,⟨Z1969,(R Z5797 u112 112),Z1969,Z1969⟩,⟨Z2911,Z7053,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z335 4),(R Z4176 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),Z5254,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2226 111),Z6106,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7297 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4554 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1490,Z5411,Z1490,Z1490⟩,⟨Z2600,Z6470,Z2600,Z2600⟩,⟨Z3390,(R Z7512 u30 30),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4760 u78 78) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,(R Z5688 u112 112),Z1789,Z1789⟩,⟨(R u117 Z2751 117),(R Z6792 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3641,(R Z7783 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3884,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1143,(R (R Z5138 u86 86) u106 106),Z1143,Z1143⟩,⟨(R u111 Z2011 111),Z5828,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u121 Z2934 121),Z7109,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4240,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1330,(R Z5276 u106 106),Z1330,Z1330⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6210,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3207,(R (R Z7361 u30 30) u64 64),Z3207,Z3207⟩⟩,⟨⟨Z606,Z4591,Z606,Z606⟩,⟨Z1568,(R Z5545 u106 106),Z1568,Z1568⟩,⟨Z2648,(R Z6546 u30 30),Z2648,Z2648⟩,⟨Z3452,(R Z7604 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z914,(R Z4841 u78 78),Z914,Z914⟩,⟨(R u4 Z1828 4),Z5717,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2784 117),(R Z6846 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z986 4),(R (R Z4869 u78 78) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),(R Z5760 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2845 117),(R Z6928 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4020 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1184 32),(R (R Z5172 u86 86) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2068,Z5958,Z2068,Z2068⟩,⟨(R u57 Z2956 57),(R Z7162 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z446,Z4398,Z446,Z446⟩,⟨(R u91 Z1384 91),Z5331,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6322,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7434 u30 30),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4658 u112 112),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1659,(R Z5571 u112 112),Z1659,Z1659⟩,⟨Z2715,(R Z6694 u46 46),Z2715,Z2715⟩,⟨Z3531,(R Z7677 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨(R u53 Z1030 53),(R Z4893 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1945 u46 46),(R Z5779 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2897,(R Z6995 u30 30),Z2897,Z2897⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4126 u86 86),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1235,Z5224,Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6034,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7244 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4506,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1422 91),Z5385,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2507,(R Z6398 u64 64),Z2507,Z2507⟩,⟨Z3357,(R Z7467 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z752 79),Z4694,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1738,(R Z5670 u106 106),Z1738,Z1738⟩,⟨(R u53 Z2736 53),(R Z6747 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3596,(R (R Z7737 u30 30) u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3868,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1095,(R Z5104 u86 86),Z1095,Z1095⟩,⟨Z1973,Z5806,Z1973,Z1973⟩,⟨(R u57 Z2919 57),Z7070,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4190,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1310 u30 30),Z5259,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u111 Z2233 111),(R Z6130 u30 30),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7316 u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u44 (R u4 Z561 4) 44),(R (R Z4562 u106 106) u112 112),(R u44 (R u4 Z561 4) 44),(R u44 (R u4 Z561 4) 44)⟩,⟨Z1498,Z5523,Z1498,Z1498⟩,⟨Z2607,(R Z6489 u64 64),Z2607,Z2607⟩,⟨Z3417,(R (R Z7530 u30 30) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z869,(R (R Z4767 u78 78) u86 86),Z869,Z869⟩,⟨Z1803,Z5693,Z1803,Z1803⟩,⟨(R u53 Z2755 53),(R Z6802 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3647,(R Z7802 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3978 u78 78) u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1156,(R (R Z5148 u86 86) u106 106),Z1156,Z1156⟩,⟨(R u111 Z2021 111),(R Z5838 u112 112),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z2939 121),(R Z7117 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z384,Z4266,Z384,Z384⟩,⟨Z1335,Z5283,Z1335,Z1335⟩,⟨Z2295,Z6234,Z2295,Z2295⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7379 u46 46),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z620 u15 15),Z4598,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u91 Z1592 91),(R Z5550 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2661,(R (R Z6566 u30 30) u64 64),Z2661,Z2661⟩,⟨Z3470,Z7641,Z3470,Z3470⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4849 u78 78) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u44 (R u4 Z1836 4) 44),Z5724,(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R u53 Z2807 53),(R Z6855 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R Z4874 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),(R Z5764 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2859,Z6940,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4024 u78 78) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1193 32),(R (R Z5177 u86 86) u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2079,Z5974,Z2079,Z2079⟩,⟨(R (R Z2998 u106 106) u124 124),Z7179,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z461,Z4415,Z461,Z461⟩,⟨(R u91 Z1389 91),(R Z5356 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u111 Z2438 111),(R Z6346 u64 64),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3321,(R Z7445 u30 30),Z3321,Z3321⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4666 u112 112),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u65 Z1694 65),Z5582,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2721 53),Z6716,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3540,(R Z7688 u30 30),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3835,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4899 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1954,(R Z5785 u106 106),Z1954,Z1954⟩,⟨Z2903,(R Z7008 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z304,(R (R Z4150 u86 86) u106 106),Z304,Z304⟩,⟨(R u57 Z1254 57),(R Z5228 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u44 Z2138 44),Z6054,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7256 u30 30) u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4515 u106 106),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1464,(R Z5390 u112 112),Z1464,Z1464⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6446 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,(R Z7475 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u32 Z777 32),Z4706,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1760 u106 106),Z5674,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2741 117),(R Z6763 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3615,(R (R Z7753 u30 30) u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3876,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1101 u30 30),(R (R Z5108 u86 86) u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,Z5812,Z1977,Z1977⟩,⟨(R u57 Z2926 57),(R Z7081 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4210,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1315,Z5266,Z1315,Z1315⟩,⟨(R u44 Z2243 44),Z6162,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3197,(R Z7343 u30 30),Z3197,Z3197⟩⟩,⟨⟨(R u68 Z574 68),(R Z4570 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5532 u106 106),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2611,Z6506,Z2611,Z2611⟩,⟨Z3425,(R Z7553 u46 46),Z3425,Z3425⟩⟩,⟨⟨Z887,(R (R Z4777 u78 78) u112 112),Z887,Z887⟩,⟨Z1814,Z5701,Z1814,Z1814⟩,⟨(R u53 Z2759 53),(R Z6825 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3674,(R Z7838 u46 46),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3986 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1161,(R (R Z5153 u86 86) u106 106),Z1161,Z1161⟩,⟨Z2033,(R Z5846 u112 112),Z2033,Z2033⟩,⟨(R u121 Z2944 121),(R Z7128 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4286 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1339,Z5288,Z1339,Z1339⟩,⟨(R Z2320 u46 46),(R Z6253 u30 30),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3237 u47 47),(R Z7397 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u79 Z639 79),Z4618,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5554,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u60 Z2668 60),(R Z6626 u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3489,(R Z7645 u30 30),Z3489,Z3489⟩⟩,⟨⟨(R u91 Z952 91),(R Z4854 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1851 68),(R Z5736 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2817 53),(R Z6870 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3741,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z970,(R (R (R Z4861 u78 78) u106 106) u112 112),Z970,Z970⟩,⟨(R Z1865 u108 108),Z5749,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u53 Z2822 53),(R Z6891 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4006 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1176,(R Z5161 u86 86),Z1176,Z1176⟩,⟨Z2050,Z5859,Z2050,Z2050⟩,⟨(R u60 (R u57 Z2949 57) 60),Z7139,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u65 Z424 65),Z4310,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1372 91),(R Z5294 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u111 Z2332 111),Z6286,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u111 Z3256 111),(R Z7413 u30 30),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z654,(R Z4624 u112 112),Z654,Z654⟩,⟨(R u32 Z1612 32),Z5561,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u60 Z2680 60),(R Z6657 u46 46),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3498,(R Z7656 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R (R Z4883 u78 78) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),(R (R Z5770 u106 106) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2883 u64 64),(R Z6970 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z249,(R Z4032 u78 78),Z249,Z249⟩,⟨Z1218,(R Z5188 u86 86),Z1218,Z1218⟩,⟨(R u57 Z2086 57),Z5998,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3010 57),(R Z7198 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4475 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1394,(R Z5373 u106 106),Z1394,Z1394⟩,⟨(R u111 Z2444 111),Z6370,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3337,(R (R Z7452 u30 30) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z745 79),Z4678,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,Z5662,Z1712,Z1712⟩,⟨(R u53 Z2726 53),Z6725,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3566,(R Z7704 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3854,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5064 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,Z5794,Z1965,Z1965⟩,⟨Z2908,(R Z7043 u30 30),Z2908,Z2908⟩⟩,⟨⟨(R u79 Z327 79),(R Z4166 u86 86),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5249,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2189,(R Z6086 u46 46),Z2189,Z2189⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7282 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z546,Z4538,Z546,Z546⟩,⟨Z1476,(R Z5402 u112 112),Z1476,Z1476⟩,⟨Z2581,(R Z6456 u30 30),Z2581,Z2581⟩,⟨Z3384,(R Z7502 u30 30),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4757 u78 78) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z5682,Z1765,Z1765⟩,⟨(R u117 Z2747 117),(R Z6783 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3632,(R (R Z7768 u30 30) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3881,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1134,(R Z5129 u86 86),Z1134,Z1134⟩,⟨(R u111 Z2005 111),(R Z5821 u112 112),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u121 Z2931 121),(R Z7097 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4230,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1327,(R Z5272 u106 106),Z1327,Z1327⟩,⟨(R u44 Z2253 44),Z6182,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3204,(R Z7356 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z589 68),(R Z4588 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1555 32),(R Z5542 u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2639,(R Z6534 u30 30),Z2639,Z2639⟩,⟨Z3443,(R Z7591 u30 30),Z3443,Z3443⟩⟩,⟨⟨Z905,(R (R Z4819 u78 78) u112 112),Z905,Z905⟩,⟨(R u4 Z1822 4),(R Z5711 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2780 117),(R Z6839 u30 30),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3761,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R (R Z4866 u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),(R Z5756 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2836 117),Z6910,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4012 u78 78) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,(R Z5167 u86 86),Z1181,Z1181⟩,⟨Z2059,Z5868,Z2059,Z2059⟩,⟨(R u57 Z2953 57),(R Z7151 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4394 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1376 91),Z5308,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2382,Z6302,Z2382,Z2382⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7430 u46 46),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4650 u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5567 u112 112),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2704,(R Z6669 u64 64),Z2704,Z2704⟩,⟨Z3505,(R Z7669 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R (R Z4888 u78 78) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1928,(R Z5775 u106 106),Z1928,Z1928⟩,⟨Z2894,(R Z6981 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4048 u78 78),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5201 u112 112),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u57 Z2102 57),Z6022,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3037 121),(R Z7228 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z493,Z4490,Z493,Z493⟩,⟨(R u60 Z1409 60),(R Z5381 u106 106),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R (R u111 Z2448 111) u112 112),Z6379,(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,⟨Z3352,Z7459,Z3352,Z3352⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4691,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1734,(R Z5666 u106 106),Z1734,Z1734⟩,⟨(R u53 Z2732 53),Z6736,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3593,(R Z7722 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3861,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,(R Z5072 u86 86),Z1079,Z1079⟩,⟨Z1970,(R Z5798 u112 112),Z1970,Z1970⟩,⟨(R u57 Z2914 57),(R Z7058 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4182 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,Z5256,Z1288,Z1288⟩,⟨(R u111 Z2228 111),Z6110,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3158,(R Z7303 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u44 (R u4 Z555 4) 44),(R Z4555 u106 106),(R u44 (R u4 Z555 4) 44),(R u44 (R u4 Z555 4) 44)⟩,⟨Z1495,Z5417,Z1495,Z1495⟩,⟨Z2601,(R Z6477 u46 46),Z2601,Z2601⟩,⟨Z3412,(R Z7518 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4761 u78 78) u86 86) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R Z5689 u112 112),Z1790,Z1790⟩,⟨(R u117 Z2752 117),Z6794,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3642,(R Z7786 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3885,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1146,(R Z5139 u86 86),Z1146,Z1146⟩,⟨(R u111 Z2012 111),Z5833,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u121 Z2936 121),Z7110,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4246,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1331,Z5277,Z1331,Z1331⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z6218 u46 46),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3208,(R Z7366 u46 46),Z3208,Z3208⟩⟩,⟨⟨Z608,Z4592,Z608,Z608⟩,⟨(R (R Z1579 u15 15) u27 27),(R Z5546 u106 106),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨Z2649,(R (R Z6553 u30 30) u46 46),Z2649,Z2649⟩,⟨Z3456,(R Z7633 u30 30),Z3456,Z3456⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4842 u78 78) u112 112),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1831 4),(R Z5718 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2785 117),(R (R Z6847 u30 30) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R Z4870 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1887 53),(R (R Z5761 u106 106) u112 112),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2846 117),Z6933,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4021 u78 78) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1186,(R (R Z5173 u86 86) u112 112),Z1186,Z1186⟩,⟨Z2072,Z5962,Z2072,Z2072⟩,⟨(R u121 Z2977 121),(R (R Z7169 u46 46) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z450,Z4406,Z450,Z450⟩,⟨(R u91 Z1385 91),(R Z5333 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6326,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7440 u46 46),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4659 u112 112),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u1 Z1663 1),Z5576,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2716 u124 124),(R (R Z6697 u46 46) u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3533,(R Z7683 u46 46),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3830,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4894 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1948 u46 46),(R Z5781 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2899,(R (R Z7000 u30 30) u64 64),Z2899,Z2899⟩⟩,⟨⟨Z281,(R Z4134 u86 86),Z281,Z281⟩,⟨(R u57 Z1242 57),(R Z5225 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6042,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7247 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4508,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 Z1423 91),Z5386,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6422,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3359,Z7468,Z3359,Z3359⟩⟩,⟨⟨Z758,Z4695,Z758,Z758⟩,⟨Z1741,(R Z5671 u106 106),Z1741,Z1741⟩,⟨(R u117 Z2737 117),(R Z6754 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3610,(R (R Z7740 u30 30) u64 64),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3873,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1097 u30 30),(R (R Z5105 u86 86) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1974,Z5807,Z1974,Z1974⟩,⟨(R u57 Z2920 57),Z7071,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4198,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1311 u30 30),Z5260,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u111 Z2234 111),Z6142,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7333 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4563 u106 106) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1499,Z5524,Z1499,Z1499⟩,⟨Z2608,(R Z6490 u64 64),Z2608,Z2608⟩,⟨Z3420,Z7533,Z3420,Z3420⟩⟩,⟨⟨Z879,(R (R Z4774 u78 78) u106 106),Z879,Z879⟩,⟨Z1805,Z5694,Z1805,Z1805⟩,⟨(R u53 Z2756 53),(R Z6808 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3651,Z7806,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3980 u78 78) u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1157,(R (R Z5149 u86 86) u106 106),Z1157,Z1157⟩,⟨Z2026,(R Z5839 u112 112),Z2026,Z2026⟩,⟨(R u121 Z2941 121),(R Z7118 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z387,(R Z4274 u106 106),Z387,Z387⟩,⟨Z1336,Z5284,Z1336,Z1336⟩,⟨(R (R Z2316 u46 46) u47 47),Z6238,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3233 u64 64),(R Z7384 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z621 u15 15),Z4602,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u79 Z1593 79),Z5551,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2665,(R (R Z6568 u30 30) u64 64),Z2665,Z2665⟩,⟨Z3471,(R Z7642 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z940,(R Z4850 u78 78),Z940,Z940⟩,⟨(R u4 Z1837 4),(R Z5725 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2808 53),(R Z6859 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R Z4875 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),(R Z5766 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2865,(R Z6942 u46 46),Z2865,Z2865⟩⟩,⟨⟨Z225,(R Z4026 u78 78),Z225,Z225⟩,⟨(R u32 Z1197 32),(R Z5179 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2080 u112 112),Z5978,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z2999,(R Z7184 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z462,Z4418,Z462,Z462⟩,⟨(R u91 Z1390 91),Z5357,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u111 Z2439 111),Z6350,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3322,(R Z7446 u30 30),Z3322,Z3322⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4667 u112 112),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u65 Z1698 65),Z5583,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2722 53),Z6718,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3547,(R Z7691 u30 30),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3837,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4900 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1957,(R Z5788 u106 106),Z1957,Z1957⟩,⟨Z2904,(R Z7015 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4151 u86 86) u106 106),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5231,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u44 Z2140 44),Z6058,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7261 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u91 Z529 91),Z4518,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1469 u30 30),(R Z5397 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6450,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3376,(R Z7478 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u32 Z778 32),Z4714,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1761,Z5675,Z1761,Z1761⟩,⟨(R u117 Z2742 117),(R Z6769 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3616,(R (R Z7755 u30 30) u46 46),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3877,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1102 u30 30),(R Z5111 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1984,Z5813,Z1984,Z1984⟩,⟨(R u57 Z2927 57),Z7083,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4214 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1316,(R Z5268 u106 106),Z1316,Z1316⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z6166 u64 64),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3199,(R Z7349 u46 46),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z577 68),(R Z4571 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5533,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2613,Z6510,Z2613,Z2613⟩,⟨Z3427,(R (R Z7563 u46 46) u64 64),Z3427,Z3427⟩⟩,⟨⟨Z888,(R Z4783 u78 78),Z888,Z888⟩,⟨Z1815,Z5704,Z1815,Z1815⟩,⟨(R u53 Z2760 53),(R Z6828 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3675,(R (R Z7839 u46 46) u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3988 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1163,(R (R Z5155 u86 86) u106 106),Z1163,Z1163⟩,⟨Z2035,(R Z5848 u112 112),Z2035,Z2035⟩,⟨(R u121 Z2945 121),(R Z7131 u30 30),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4290,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1340,Z5290,Z1340,Z1340⟩,⟨(R Z2321 u47 47),(R Z6254 u30 30),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u111 Z3243 111),(R Z7401 u30 30),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u79 Z641 79),Z4620,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u91 Z1597 91),Z5555,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u60 Z2671 60),Z6630,(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3491,(R Z7646 u30 30),Z3491,Z3491⟩⟩,⟨⟨(R u91 Z954 91),(R Z4855 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1854 68),(R Z5737 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2818 53),(R Z6873 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),(R (R Z4862 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,(R Z5753 u106 106),Z1871,Z1871⟩,⟨(R u117 Z2833 117),Z6892,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4008 u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1177,(R Z5163 u86 86),Z1177,Z1177⟩,⟨Z2052,Z5862,Z2052,Z2052⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7141 u46 46),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u65 Z427 65),Z4374,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1373 91),(R Z5296 u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u111 Z2334 111),(R Z6290 u64 64),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u111 Z3257 111),Z7414,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z657,Z4630,Z657,Z657⟩,⟨(R u32 Z1614 32),Z5562,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u60 Z2681 60),(R Z6658 u46 46),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3500,(R Z7659 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R (R Z4884 u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),(R (R Z5772 u106 106) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2885 u64 64),(R Z6972 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z250,(R Z4034 u78 78),Z250,Z250⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5189 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u57 Z2089 57),Z6002,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3011 57),(R Z7201 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4480,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1405 32),(R Z5374 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6374,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3339,Z7454,Z3339,Z3339⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4686,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1720,(R Z5663 u106 106),Z1720,Z1720⟩,⟨(R u53 Z2728 53),(R Z6727 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3568,(R Z7708 u46 46),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3858,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5065 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,Z5795,Z1966,Z1966⟩,⟨Z2909,(R Z7049 u46 46),Z2909,Z2909⟩⟩,⟨⟨Z330,(R Z4170 u86 86),Z330,Z330⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5250,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u44 Z2198 44),Z6094,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7289 u46 46) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4546,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1479,Z5407,Z1479,Z1479⟩,⟨Z2582,Z6462,Z2582,Z2582⟩,⟨Z3385,(R Z7508 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z5686,Z1782,Z1782⟩,⟨(R u117 Z2748 117),Z6787,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3633,(R Z7778 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3882,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1135,(R (R Z5131 u86 86) u112 112),Z1135,Z1135⟩,⟨(R u111 Z2008 111),(R Z5822 u112 112),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u121 Z2932 121),Z7098,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4234,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1328,(R Z5273 u106 106),Z1328,Z1328⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6186,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3205,(R (R Z7358 u30 30) u46 46),Z3205,Z3205⟩⟩,⟨⟨Z599,Z4589,Z599,Z599⟩,⟨(R u32 Z1557 32),(R Z5543 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2646,(R Z6536 u30 30),Z2646,Z2646⟩,⟨Z3445,(R (R Z7596 u30 30) u64 64),Z3445,Z3445⟩⟩,⟨⟨(R Z911 u86 86),(R Z4838 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1825 4),(R Z5715 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2781 117),(R Z6842 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R (R Z4867 u78 78) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1881 53),(R Z5757 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2843 117),(R Z6916 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4016 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,(R Z5168 u86 86),Z1182,Z1182⟩,⟨Z2062,Z5871,Z2062,Z2062⟩,⟨(R u57 Z2954 57),(R Z7154 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z436,(R Z4395 u112 112),Z436,Z436⟩,⟨(R u91 Z1377 91),Z5309,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6306,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7432,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4654 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5568 u112 112),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2713 u124 124),(R Z6670 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3527,(R Z7672 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3827,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z4889 u78 78),Z1023,Z1023⟩,⟨Z1931,(R Z5777 u106 106),Z1931,Z1931⟩,⟨Z2895,(R Z6988 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R Z277 u86 86),(R Z4122 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1233 u96 96),Z5207,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2121 121),(R Z6026 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7234 u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4494,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5382,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u44 Z2472 44),(R Z6386 u46 46),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3353,(R Z7460 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4692,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1735,(R Z5667 u106 106),Z1735,Z1735⟩,⟨(R u53 Z2734 53),(R Z6738 u30 30),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3594,(R (R Z7729 u46 46) u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3862,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,(R (R Z5078 u86 86) u106 106),Z1082,Z1082⟩,⟨Z1971,(R Z5800 u112 112),Z1971,Z1971⟩,⟨(R u57 Z2917 57),(R Z7064 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4184 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1296,Z5257,Z1296,Z1296⟩,⟨Z2230,Z6114,Z2230,Z2230⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7306 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4558 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1496,Z5521,Z1496,Z1496⟩,⟨Z2602,(R Z6478 u46 46),Z2602,Z2602⟩,⟨Z3413,(R Z7521 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z859,(R (R Z4764 u78 78) u86 86),Z859,Z859⟩,⟨Z1799,(R Z5691 u112 112),Z1799,Z1799⟩,⟨Z2753,(R Z6796 u30 30),Z2753,Z2753⟩,⟨Z3644,(R (R Z7793 u46 46) u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3886,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1151,(R Z5140 u86 86),Z1151,Z1151⟩,⟨(R u111 Z2014 111),Z5834,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 Z2937 121),Z7112,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4250,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1332,(R Z5278 u112 112),Z1332,Z1332⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6226,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3209,(R Z7369 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z609,(R Z4594 u112 112),Z609,Z609⟩,⟨(R u91 Z1590 91),(R Z5547 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2659,(R (R Z6554 u30 30) u46 46),Z2659,Z2659⟩,⟨Z3458,Z7637,Z3458,Z3458⟩⟩,⟨⟨(R Z916 u86 86),(R Z4845 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u44 (R u4 Z1833 4) 44),Z5721,(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨(R u117 Z2787 117),Z6850,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R Z4871 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1888 53),(R Z5762 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2847 117),Z6934,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4022 u78 78) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1190 32),(R (R Z5174 u86 86) u112 112),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2077 u112 112),Z5966,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2979 121),(R Z7172 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z453,Z4413,Z453,Z453⟩,⟨(R u91 Z1387 91),(R Z5353 u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6334 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3317,(R Z7443 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z736 79),(R Z4660 u112 112),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u1 Z1666 1),Z5577,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2717 u124 124),(R (R Z6698 u46 46) u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3534,(R (R Z7684 u46 46) u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3831,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1033 53),(R Z4896 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1949 u46 46),(R Z5782 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2900,Z7003,Z2900,Z2900⟩⟩,⟨⟨(R Z302 u15 15),(R Z4142 u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1244 57),Z5226,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),Z6046,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z7251 u30 30),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u91 Z522 91),Z4510,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5388,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6434 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3372,(R Z7470 u46 46),Z3372,Z3372⟩⟩,⟨⟨Z773,Z4696,Z773,Z773⟩,⟨Z1744,Z5672,Z1744,Z1744⟩,⟨(R u117 Z2738 117),Z6755,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3613,(R (R Z7744 u30 30) u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3874,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1098 u30 30),(R Z5106 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1975,Z5809,Z1975,Z1975⟩,⟨(R u57 Z2921 57),(R Z7072 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4206,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1313 u30 30),(R Z5261 u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2235,Z6146,Z2235,Z2235⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7339 u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u44 (R u4 Z564 4) 44),(R (R Z4564 u106 106) u112 112),(R u44 (R u4 Z564 4) 44),(R u44 (R u4 Z564 4) 44)⟩,⟨Z1533,(R Z5525 u112 112),Z1533,Z1533⟩,⟨Z2609,(R Z6492 u64 64),Z2609,Z2609⟩,⟨Z3422,(R Z7538 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z882,(R Z4775 u78 78),Z882,Z882⟩,⟨Z1808,Z5697,Z1808,Z1808⟩,⟨(R u53 Z2757 53),Z6809,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3671,(R (R Z7814 u46 46) u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3982 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1158,(R (R (R Z5150 u86 86) u106 106) u112 112),Z1158,Z1158⟩,⟨Z2030,(R Z5842 u112 112),Z2030,Z2030⟩,⟨(R u121 Z2942 121),(R Z7124 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4278,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1337,(R Z5285 u112 112),Z1337,Z1337⟩,⟨(R (R Z2318 u46 46) u47 47),Z6246,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7387 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z625 u15 15),Z4614,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1594,(R Z5552 u112 112),Z1594,Z1594⟩,⟨Z2666,Z6594,Z2666,Z2666⟩,⟨Z3472,(R Z7643 u30 30),Z3472,Z3472⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4852 u78 78) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u44 (R u4 Z1838 4) 44),(R Z5733 u112 112),(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨(R u53 Z2809 53),(R Z6862 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3787,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R (R Z4876 u78 78) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),(R Z5767 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2878,(R Z6945 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z228,(R Z4028 u78 78),Z228,Z228⟩,⟨(R u32 Z1200 32),(R Z5182 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2081 u112 112),Z5982,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7191,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z464,Z4470,Z464,Z464⟩,⟨(R u91 Z1391 91),(R Z5363 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6354,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3325,(R Z7447 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4670 u112 112),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u65 Z1700 65),(R Z5653 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2723 53),Z6719,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3550,(R (R Z7693 u30 30) u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3839,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4903 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1959,(R Z5789 u112 112),Z1959,Z1959⟩,⟨Z2905,(R Z7023 u46 46),Z2905,Z2905⟩⟩,⟨⟨(R Z307 u15 15),(R Z4154 u86 86),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u121 Z1268 121),Z5233,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 Z2151 44),Z6070,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7264 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4526 u112 112),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R Z1470 u30 30),(R Z5398 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6453 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3378,(R Z7484 u46 46),Z3378,Z3378⟩⟩,⟨⟨(R Z780 u15 15),Z4718,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1762 u106 106),Z5676,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2743 117),(R Z6775 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3617,(R (R Z7758 u30 30) u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3878,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1129,(R Z5113 u86 86),Z1129,Z1129⟩,⟨Z1996,(R Z5817 u112 112),Z1996,Z1996⟩,⟨(R u57 Z2928 57),(R Z7085 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4218,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1320,(R Z5269 u106 106),Z1320,Z1320⟩,⟨(R u44 Z2246 44),Z6170,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3200,(R Z7352 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u68 Z580 68),(R Z4574 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5535 u112 112),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2623,(R Z6518 u46 46),Z2623,Z2623⟩,⟨Z3428,(R Z7568 u30 30),Z3428,Z3428⟩⟩,⟨⟨Z890,(R (R Z4789 u78 78) u106 106),Z890,Z890⟩,⟨Z1816,(R Z5708 u106 106),Z1816,Z1816⟩,⟨(R u53 Z2761 53),(R Z6829 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3677,(R (R Z7851 u46 46) u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3994 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1164,(R (R Z5156 u86 86) u106 106),Z1164,Z1164⟩,⟨Z2038,(R Z5849 u112 112),Z2038,Z2038⟩,⟨Z2946,(R (R Z7133 u30 30) u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z418 65),Z4294,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1368 91),Z5291,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u111 Z2322 111),Z6266,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u111 Z3245 111),Z7403,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z645,(R Z4621 u112 112),Z645,Z645⟩,⟨(R u91 (R u79 Z1598 79) 91),Z5557,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u60 Z2674 60),(R Z6638 u46 46),(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3493,(R (R Z7648 u30 30) u46 46),Z3493,Z3493⟩⟩,⟨⟨(R u91 Z958 91),(R Z4858 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1857 68),Z5742,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2819 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34261 ok34261)
