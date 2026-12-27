import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s30973 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98964972404764) (lf 90117) (lf 90117)) (node (lf 15637749927) (lf 954857686519414828) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 140752723771472) (lf 15638077641) (lf 15638077641)) (node (lf 111225344864161882050265136) (lf 1044939579771912254) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7379454317793767374980) (lf 1144013270325116980) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155279) (lf 963872582355566650) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132995510293) (lf 6789077437138304417806) (lf 51132995510293) (lf 51132995510293)) (lf 17248886969)) (node (node (lf 1220629) (lf 86867861291036) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 1022398488668962828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701911) (lf 140750106034196) (lf 69825498701911) (lf 69825498701911)) (lf 3195157)) (node (node (lf 104464276177038) (lf 1035945568885194780) (lf 104464276177038) (lf 104464276177038)) (node (lf 140200551768223) (lf 140752723410980) (lf 140200551768223) (lf 140200551768223)) (node (lf 1908841) (lf 972868785286086694) (lf 1908841) (lf 1908841)) (lf 3342673))) (node (node (node (lf 1138823) (lf 9060614172) (lf 1138823) (lf 1138823)) (node (lf 11745452195) (lf 837765195719196718) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 639588119208902668) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 140751985410136) (lf 2023635) (lf 2023635))) (node (node (lf 11610988683) (lf 1026937272199315540) (lf 11610988683) (lf 11610988683)) (node (lf 3288719405) (lf 113257214640206) (lf 3288719405) (lf 3288719405)) (node (lf 9003002017000365523092) (lf 855787292823371790) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1711436586065690716)) (node (node (lf 118207768879251) (lf 1135001672419213340) (lf 118207768879251) (lf 118207768879251)) (node (lf 466969) (lf 1022399588314824718) (lf 466969) (lf 466969)) (node (lf 6510338129) (lf 1153012774138593302) (lf 6510338129) (lf 6510338129)) (lf 3195173)) (node (node (lf 11476983971) (lf 138546787516444) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1022421580829409328) (lf 1613893) (lf 1613893)) (node (lf 893003) (lf 1044938479454978096) (lf 893003) (lf 893003)) (lf 3490145))) (node (node (node (lf 1220741) (lf 810742499852582956) (lf 1220741) (lf 1220741)) (node (lf 95119232770189) (lf 9298185929530488422446) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416623758) (lf 7305703363693911605260) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007221) (lf 1153049061109858372) (lf 2007221) (lf 2007221))) (node (node (lf 7600770206283894702214) (lf 7516979205) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318323159184) (lf 1035944470044786772) (lf 97318323159184) (lf 97318323159184)) (node (lf 135804250415255) (lf 1153049057485979662) (lf 135804250415255) (lf 135804250415255)) (lf 115457101795695841518534718)) (node (node (lf 729113) (lf 963869282075574300) (lf 729113) (lf 729113)) (node (lf 855787295844221098) (lf 124807187431444) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 57731139018789) (lf 1153029266813255702) (lf 57731139018789) (lf 57731139018789)) (lf 3424565)) (node (node (lf 125906229502117) (lf 9371783745845017919518) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 1044959920468590648) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389533805) (lf 8560226095687728234544) (lf 8389533805) (lf 8389533805)) (lf 3457393))) (node (node (node (lf 598057) (lf 1035923580733145134) (lf 598057) (lf 598057)) (node (lf 8707709974640019669132) (lf 1135006070466150452) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 7674701295563557027852) (lf 14295916739) (lf 14295916739)) (lf 2023639)) (node (node (lf 14026940559) (lf 1135033558861054054) (lf 14026940559) (lf 14026940559)) (node (lf 11363716797751741530132) (lf 1135032458745249888) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564384969) (lf 1153018271562596372) (lf 14564384969) (lf 14564384969)) (lf 3211529)) (node (node (lf 1946329101) (lf 954876376337989660) (lf 1946329101) (lf 1946329101)) (node (lf 516127) (lf 1022425977131155478) (lf 516127) (lf 516127)) (node (lf 57731273252903) (lf 1153030367264423972) (lf 57731273252903) (lf 57731273252903)) (lf 3547567)) (node (node (lf 1035923583082487942) (lf 9371972897029367824414) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286983) (lf 1022431477776384068) (lf 5973286983) (lf 5973286983)) (node (lf 8523735143) (lf 7969876246530466807864) (lf 8523735143) (lf 8523735143)) (lf 3506557)))) (node (node (node (node (lf 155655) (lf 113258757996572) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 94565516967980) (lf 12416589993) (lf 12416589993)) (node (lf 14027366541) (lf 140752723837016) (lf 14027366541) (lf 14027366541)) (node (lf 974965) (lf 990899682778251332) (lf 974965) (lf 974965))) (node (node (lf 9597722763) (lf 102263507779642) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904783) (lf 1135009369001033786) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311307530437) (lf 1153003977508569102) (lf 119311307530437) (lf 119311307530437)) (lf 1153056760913526968)) (node (node (lf 83418980732527781374738436) (lf 1134993975837704220) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424645268) (lf 1022413881831981068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825498701855) (lf 855765299369590804) (lf 69825498701855) (lf 69825498701855)) (lf 3326229)) (node (node (lf 253969) (lf 125351037239324) (lf 253969) (lf 253969)) (node (lf 1144019321196232862) (lf 1022421580158320678) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 62129454243881) (lf 7010591507102250238000) (lf 62129454243881) (lf 62129454243881)) (lf 3490135))) (node (node (node (lf 1204363) (lf 774706006252159006) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 954858784957300782) (lf 1417261) (lf 1417261)) (node (lf 52232238784583) (lf 846758103201513484) (lf 52232238784583) (lf 52232238784583)) (node (lf 1728691) (lf 140753059151976) (lf 1728691) (lf 1728691))) (node (node (lf 43432789811215) (lf 116555749425159) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719377) (lf 9298194954321929224270) (lf 3288719377) (lf 3288719377)) (node (lf 52232775721031) (lf 103363623239694) (lf 52232775721031) (lf 52232775721031)) (lf 141304224653533)) (node (node (lf 7895918115861830975622) (lf 927837185984806940) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 1022425976594284558) (lf 1531963) (lf 1531963)) (node (lf 6510288977) (lf 792716004097916950) (lf 6510288977) (lf 6510288977)) (lf 3162407)) (node (node (lf 1351717) (lf 774706003769131038) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 1022435874480783408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811051) (lf 1153025970023153712) (lf 811051) (lf 811051)) (lf 3457381))) (node (node (node (lf 122887) (lf 94566926254124) (lf 122887) (lf 122887)) (node (lf 130304007577765) (lf 1144009971320356910) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192783) (lf 1153018271025725452) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443547861) (lf 8117540284307098763344) (lf 16443547861) (lf 16443547861))) (node (node (lf 1187857) (lf 138547391594592) (lf 1187857) (lf 1187857)) (node (lf 483379) (lf 9372081013107238862932) (lf 483379) (lf 483379)) (node (lf 972895731106496662) (lf 1153003977911222292) (lf 972895731106496662) (lf 972895731106496662)) (lf 140754603131118)) (node (node (lf 14563877015) (lf 98963563118620) (lf 14563877015) (lf 14563877015)) (node (lf 139100905971885) (lf 1022431474555158548) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076771388835266596) (lf 140747555454998) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424567)) (node (node (lf 8412526040113556504708) (lf 8486430102297896402974) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393151171) (lf 124807858847814) (lf 118211393151171) (lf 118211393151171)) (node (lf 8389500973) (lf 1153040263674527792) (lf 8389500973) (lf 8389500973)) (lf 3424627))) (node (node (node (lf 1384583) (lf 1144009971790233646) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 9371981916323250487348) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 1153030365653811212) (lf 14430134419) (lf 14430134419)) (lf 17249001689)) (node (node (lf 936845489248256140) (lf 138547391594608) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101716973740181) (lf 1144040757645852768) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810643) (lf 7674674278363839266836) (lf 1810643) (lf 1810643)) (lf 3326217)) (node (node (lf 1302559) (lf 113257214492700) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 124804636852246) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777095) (lf 6789194543922755797030) (lf 131407277777095) (lf 131407277777095)) (lf 3260741)) (node (node (lf 3288670247) (lf 1144001175227334686) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 1044959921273897028) (lf 7047028805) (lf 7047028805)) (node (lf 8523735087) (lf 936849883871707192) (lf 8523735087) (lf 8523735087)) (lf 3408255)))) (node (node (node (node (lf 548875) (lf 8926265372) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 1144008871808729132) (lf 1400875) (lf 1400875)) (node (lf 14832672909) (lf 127558583386206) (lf 14832672909) (lf 14832672909)) (node (lf 974899) (lf 108864268386374) (lf 974899) (lf 974899))) (node (node (lf 11476787339) (lf 954876379626373198) (lf 11476787339) (lf 11476787339)) (node (lf 131404458745999) (lf 1135009369001164858) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704738771141) (lf 7674638246268285353998) (lf 134704738771141) (lf 134704738771141)) (lf 1153055660596461752)) (node (node (lf 954846693886673028) (lf 837764092583575580) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825524759) (lf 1022425976460066828) (lf 3825524759) (lf 3825524759)) (node (lf 69825364353055) (lf 1153035863748902932) (lf 69825364353055) (lf 69825364353055)) (lf 3277079)) (node (node (lf 794653) (lf 139646433230876) (lf 794653) (lf 794653)) (node (lf 516145) (lf 1022435873809694758) (lf 516145) (lf 516145)) (node (lf 15638257865) (lf 1153022671488221232) (lf 15638257865) (lf 15638257865)) (lf 3277145))) (node (node (node (lf 1597587) (lf 954849991347306526) (lf 1597587) (lf 1597587)) (node (lf 11068262641749675245580) (lf 963865984212058158) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100949364644900102929465414) (lf 1153002877862707212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566549) (lf 1153040264614051902) (lf 8389566549) (lf 8389566549))) (node (node (lf 81605370723237347941498886) (lf 1144030862645379156) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703081) (lf 963886876006727764) (lf 7583703081) (lf 7583703081)) (node (lf 52232641372183) (lf 1153029266276384782) (lf 52232641372183) (lf 52232641372183)) (lf 1153060609204256988)) (node (node (lf 1253401) (lf 1026916379263352860) (lf 1253401) (lf 1253401)) (node (lf 1414197357163462698) (lf 124804099981326) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 843875) (lf 855787293360242710) (lf 843875) (lf 843875)) (lf 3440941)) (node (node (lf 88255274378863047984037892) (lf 783713203023888414) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182403) (lf 124807187726392) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941731) (lf 1153029268558086192) (lf 1941731) (lf 1941731)) (lf 3457383))) (node (node (node (lf 1171591) (lf 1144008872278605868) (lf 1171591) (lf 1171591)) (node (lf 103915460010125) (lf 9371783757939645825076) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461298454544) (lf 1153022669072302092) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523800679) (lf 1153042464845299792) (lf 8523800679) (lf 8523800679))) (node (node (lf 139277) (lf 139647037456480) (lf 139277) (lf 139277)) (node (lf 12550824099) (lf 1135024762163822678) (lf 12550824099) (lf 12550824099)) (node (lf 1108003719927611542) (lf 1153011674492731412) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140204243271870)) (node (node (lf 12550660243) (lf 954865381221548060) (lf 12550660243) (lf 12550660243)) (node (lf 1135011022429913260) (lf 1044959918052671508) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 128108474179749) (lf 7674638258362913259556) (lf 128108474179749) (lf 128108474179749)) (lf 3440955)) (node (node (lf 6912548903) (lf 963857188119035934) (lf 6912548903) (lf 6912548903)) (node (lf 7896134315035445444742) (lf 15235252318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2072813) (lf 1153049059767681072) (lf 2072813) (lf 2072813)) (lf 3449251))) (node (node (node (lf 1384581) (lf 954862085975212084) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 927843784262795322) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972369429) (lf 1153042460281896972) (lf 48933972369429) (lf 48933972369429)) (lf 16577667257)) (node (node (lf 1220755) (lf 1144052852743716988) (lf 1220755) (lf 1220755)) (node (lf 103916265447589) (lf 9371981942711529554020) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332555767837) (lf 1153022669609173012) (lf 53332555767837) (lf 53332555767837)) (lf 3260685)) (node (node (lf 4228112399) (lf 116554675683356) (lf 4228112399) (lf 4228112399)) (node (lf 34638576082975) (lf 1022413883442593828) (lf 34638576082975) (lf 34638576082975)) (node (lf 128108608413863) (lf 8560081975002093977638) (lf 128108608413863) (lf 128108608413863)) (lf 3211591)) (node (node (lf 3825541157) (lf 9297942734051098345516) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 1022438074980466758) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 1153042463234687032) (lf 16040911023) (lf 16040911023)) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 125353386082332) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 810743597954924590) (lf 11745468587) (lf 11745468587)) (node (lf 120960239304844) (lf 6789041407241773760524) (lf 120960239304844) (lf 120960239304844)) (node (lf 2007267) (lf 1044949475376562256) (lf 2007267) (lf 2007267))) (node (node (lf 9887580933094851559428) (lf 1135020364721520718) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8781505959783715651726) (lf 963883576398102606) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9003002018649834406084) (lf 846777894545326094) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2072701)) (node (node (lf 1237015) (lf 94564442800156) (lf 1237015) (lf 1237015)) (node (lf 11437512784544167936022) (lf 124803965763596) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 53332690051161) (lf 140747421237268) (lf 53332690051161) (lf 53332690051161)) (lf 3244321)) (node (node (lf 1335331) (lf 1144039658134208540) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1022418282294476848) (lf 13356277955) (lf 13356277955)) (node (lf 1049465172316979368) (lf 936852088397889584) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3277151))) (node (node (node (lf 172037) (lf 86870479208478) (lf 172037) (lf 172037)) (node (lf 97318390292645) (lf 1035923578652721198) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967695) (lf 1153003977374351372) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852433461) (lf 1153030369411907652) (lf 7852433461) (lf 7852433461))) (node (node (lf 113810124972175) (lf 125351037239303) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524526737) (lf 1135023662652194900) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311441748167) (lf 1153040261392826382) (lf 119311441748167) (lf 119311441748167)) (lf 14093884496544902529118)) (node (node (lf 204821) (lf 1144009971319816220) (lf 204821) (lf 204821)) (node (lf 12685107371) (lf 1022407285298987028) (lf 12685107371) (lf 12685107371)) (node (lf 1859747) (lf 103364160110614) (lf 1859747) (lf 1859747)) (lf 3440943)) (node (node (lf 99517413499043) (lf 810734801861902366) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 1022431476971077688) (lf 1630279) (lf 1630279)) (node (lf 1859755) (lf 8560181059691454447664) (lf 1859755) (lf 1859755)) (lf 3285391))) (node (node (node (lf 335889) (lf 927837189676056622) (lf 335889) (lf 335889)) (node (lf 6936768500368374268044) (lf 963869282746941492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 990895281510514700) (lf 1728595) (lf 1728595)) (node (lf 974951) (lf 1153042465382170712) (lf 974951) (lf 974951))) (node (node (lf 663569) (lf 1135032459349426276) (lf 663569) (lf 663569)) (node (lf 31339638579221) (lf 1135024762163953750) (lf 31339638579221) (lf 31339638579221)) (node (lf 12691760790363645214744) (lf 7010555462912068419604) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3514795)) (node (node (lf 1532063) (lf 1035930175722176540) (lf 1532063) (lf 1532063)) (node (lf 4228341807) (lf 1022413882503069718) (lf 4228341807) (lf 4228341807)) (node (lf 8707908163813707907236) (lf 936852087592583204) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3375425)) (node (node (lf 127005338427555) (lf 86868935573534) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489704943750) (lf 104460249186366) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211047) (lf 1044938479991849016) (lf 7584211047) (lf 7584211047)) (lf 3391869))) (node (node (node (lf 1646737) (lf 1026919680147488820) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 8412670162993851039802) (lf 97318524510351) (lf 97318524510351)) (node (lf 51133264076869) (lf 6493920524759159963662) (lf 51133264076869) (lf 51133264076869)) (lf 16443580633)) (node (node (lf 12013723795) (lf 837756396002066460) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 1144040757645934694) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353237) (lf 972880883537870868) (lf 16980353237) (lf 16980353237)) (lf 3211535)) (node (node (lf 10671546511) (lf 1135023662652096540) (lf 10671546511) (lf 10671546511)) (node (lf 8523341855) (lf 1022425978070679588) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266394278) (lf 855787294433984550) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457359)) (node (node (lf 7046897705) (lf 837764095133827116) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 1022435876628267088) (lf 14027399365) (lf 14027399365)) (node (lf 1144045712428351662) (lf 882809993186279486) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 94566925828124))))) (node (node (node (node (node (lf 155653) (lf 98965106622492) (lf 155653) (lf 155653)) (node (lf 11879653541) (lf 963864884700430380) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 1022438076188426328) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510795824) (lf 140750240579646) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1138699) (lf 954865384510095418) (lf 1138699) (lf 1138699)) (node (lf 131404458762415) (lf 1026922976333529146) (lf 131404458762415) (lf 131404458762415)) (node (lf 102762974726248130400632900) (lf 846759202847375374) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17248755897)) (node (node (lf 46732801155093) (lf 1026907583170199580) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 1022399588180606988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332690001951) (lf 7305766418486741418004) (lf 53332690001951) (lf 53332690001951)) (lf 3227925)) (node (node (lf 253981) (lf 117655261069340) (lf 253981) (lf 253981)) (node (lf 105015844126878) (lf 1022413883576811558) (lf 105015844126878) (lf 105015844126878)) (node (lf 62129454243941) (lf 140748629196838) (lf 62129454243941) (lf 62129454243941)) (lf 3424597))) (node (node (node (lf 1204359) (lf 138547525812252) (lf 1204359) (lf 1204359)) (node (lf 12550791339) (lf 9371783754641110941742) (lf 12550791339) (lf 12550791339)) (node (lf 44535523139655) (lf 1152999579327774732) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023603) (lf 120958896291932) (lf 2023603) (lf 2023603))) (node (node (lf 11611021453) (lf 1035944471454072916) (lf 11611021453) (lf 11611021453)) (node (lf 62125695688749) (lf 1135020364117311566) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834291348) (lf 891816089842401294) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 14020088513050675347548)) (node (node (lf 118208171548823) (lf 1144008871808172060) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622761) (lf 1022408384407977998) (lf 12416622761) (lf 12416622761)) (node (lf 53332555800657) (lf 846773497035620374) (lf 53332555800657) (lf 53332555800657)) (lf 3227941)) (node (node (lf 12013854883) (lf 139646433361948) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021443) (lf 1022424879364341808) (lf 55531042021443) (lf 55531042021443)) (node (lf 892971) (lf 140750106263600) (lf 892971) (lf 892971)) (lf 3514795))) (node (node (node (lf 1351813) (lf 837764097616855084) (lf 1351813) (lf 1351813)) (node (lf 103915460059277) (lf 9371972905825460846638) (lf 103915460059277) (lf 103915460059277)) (node (lf 130855844044942) (lf 7674638245168773726220) (lf 130855844044942) (lf 130855844044942)) (node (lf 16980549861) (lf 1153035867104346182) (lf 16980549861) (lf 16980549861))) (node (node (lf 7600842263877932630150) (lf 8926396512) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 9371981933915436531796) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 6789077440436839301140) (lf 118211661586583) (lf 118211661586583)) (lf 141304358953199)) (node (node (lf 5973155865) (lf 98962489376796) (lf 5973155865) (lf 5973155865)) (node (lf 103916399665325) (lf 1022421578950361108) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076773038304280644) (lf 1153035863883120662) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473717)) (node (node (lf 6641602578041397330052) (lf 7896134291938117009438) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 140752723574840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194605) (lf 1153035865627951152) (lf 7584194605) (lf 7584194605)) (lf 3482023))) (node (node (node (lf 79791760605869320014184452) (lf 1035923578652311559) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488437388) (lf 1144013269855109172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 8117423153333391573004) (lf 14295916691) (lf 14295916691)) (lf 17114783975)) (node (node (lf 11879456909) (lf 1144040758115811430) (lf 11879456909) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 1144039658134208608) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564384921) (lf 846777894947979284) (lf 14564384921) (lf 14564384921)) (lf 3227913)) (node (node (lf 6241361941) (lf 963883575726948380) (lf 6241361941) (lf 6241361941)) (node (lf 1040447) (lf 1022431474689376278) (lf 1040447) (lf 1040447)) (node (lf 108203214782563847118798918) (lf 1153035864822644772) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178821)) (node (node (lf 1035923583015338118) (lf 1035914783230836766) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028807) (lf 1022435875822960708) (lf 7047028807) (lf 7047028807)) (node (lf 7449927759) (lf 8117450199120411656248) (lf 7449927759) (lf 7449927759)) (lf 3539325)))) (node (node (node (node (lf 548871) (lf 116557292929052) (lf 548871) (lf 548871)) (node (lf 15637815465) (lf 1144008871808598060) (lf 15637815465) (lf 15637815465)) (node (lf 15906611409) (lf 124809334472796) (lf 15906611409) (lf 15906611409)) (node (lf 958547) (lf 140750643232836) (lf 958547) (lf 958547))) (node (node (lf 1155211) (lf 102263641997370) (lf 1155211) (lf 1155211)) (node (lf 105015105872015) (lf 1144016568389992506) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311307530389) (lf 846767998940528654) (lf 119311307530389) (lf 119311307530389)) (lf 1153056760913395896)) (node (node (lf 83418980840614172431630340) (lf 1144001175226662940) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825623063) (lf 1022418279878557708) (lf 3825623063) (lf 3825623063)) (node (lf 69825364418639) (lf 1153025968144105492) (lf 69825364418639) (lf 69825364418639)) (lf 3162391)) (node (node (lf 794655) (lf 126450683084828) (lf 794655) (lf 794655)) (node (lf 139650795946142) (lf 1022424878693253158) (lf 139650795946142) (lf 139650795946142)) (node (lf 62129454227529) (lf 7674674293757002055728) (lf 62129454227529) (lf 62129454227529)) (lf 3178841))) (node (node (node (lf 1335435) (lf 783713205506916382) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 8412670156396781273134) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523106831) (lf 7010429357724455305228) (lf 44535523106831) (lf 44535523106831)) (node (lf 1108019663920054450) (lf 891817186132803646) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 43433863667727) (lf 116557293158484) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703087) (lf 9371981930616901648462) (lf 7583703087) (lf 7583703087)) (node (lf 52232775720983) (lf 140750105985038) (lf 52232775720983) (lf 52232775720983)) (lf 141304224653501)) (node (node (lf 963853893275631750) (lf 954858784151683100) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11585104751532957909034) (lf 1022431474152505358) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12986944728738600517712) (lf 1153018271696814102) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227943)) (node (node (lf 55528894308389) (lf 774706004842872862) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940565910847266820) (lf 1022438073504071728) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 614443) (lf 7305793455477668479024) (lf 614443) (lf 614443)) (lf 3359079))) (node (node (node (lf 188423) (lf 1026915281966759980) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 9372080992216517935150) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192777) (lf 846777894411108364) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443547829) (lf 972891875030270032) (lf 16443547829) (lf 16443547829))) (node (node (lf 1140973581) (lf 139646433230853) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 1026938369496318038) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270019068054) (lf 6789140490831622602772) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1153061708850118846)) (node (node (lf 12416393365) (lf 1135006070465789980) (lf 12416393365) (lf 12416393365)) (node (lf 103916332548268) (lf 1022435872601735188) (lf 103916332548268) (lf 103916332548268)) (node (lf 130307766132901) (lf 1153049058022850582) (lf 130307766132901) (lf 130307766132901)) (lf 3473719)) (node (node (lf 8412526040113757855876) (lf 927828392173748254) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007486173379) (lf 124808529936464) (lf 127007486173379) (lf 127007486173379)) (node (lf 16980484325) (lf 990888681353740336) (lf 16980484325) (lf 16980484325)) (lf 3473779))) (node (node (node (lf 1646727) (lf 1144009971924451374) (lf 1646727) (lf 1646727)) (node (lf 34637904994319) (lf 1135006070466281524) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728707) (lf 1153035863212032012) (lf 1728707) (lf 1728707)) (lf 17249001657)) (node (node (lf 1204243) (lf 138546787516423) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 138546787516512) (lf 103915996995749) (lf 103915996995749)) (node (lf 1802450) (lf 7969822183543728963604) (lf 1802450) (lf 1802450)) (lf 3178765)) (node (node (lf 2080563215) (lf 1135020364117164060) (lf 2080563215) (lf 2080563215)) (node (lf 4228341807) (lf 1044959918186889238) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777063) (lf 846773498109362214) (lf 131407277777063) (lf 131407277777063)) (lf 3293509)) (node (node (lf 3825541159) (lf 7822203208151649861676) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 140752723673156) (lf 5973352521) (lf 5973352521)) (node (lf 7449731119) (lf 1153035866164822072) (lf 7449731119) (lf 7449731119)) (lf 3441023)))) (node (node (node (node (lf 286739) (lf 6442680327) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 7600869301964008489006) (lf 3154485291) (lf 3154485291)) (node (lf 15906414733) (lf 17181728862) (lf 15906414733) (lf 15906414733)) (node (lf 811059) (lf 140750777450566) (lf 811059) (lf 811059))) (node (node (lf 1400971) (lf 963883579015348302) (lf 1400971) (lf 1400971)) (node (lf 7010555477762724118670) (lf 1144016568390123578) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311307415701) (lf 7969786151448175050766) (lf 119311307415701) (lf 119311307415701)) (lf 1024123)) (node (node (lf 7822230218758660702340) (lf 927836086473162780) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228177943) (lf 1022431474018287628) (lf 4228177943) (lf 4228177943)) (node (lf 12913153249393488019486) (lf 990873288190951444) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3326231)) (node (node (lf 794649) (lf 1035953265466703900) (lf 794649) (lf 794649)) (node (lf 466993) (lf 1022438072832983078) (lf 466993) (lf 466993)) (node (lf 15638257833) (lf 855787295105073200) (lf 15638257833) (lf 15638257833)) (lf 3342681))) (node (node (node (lf 1597603) (lf 86870344859678) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786292772) (lf 963865985285799982) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100949364644900102929465358) (lf 6493929530858903093260) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566517) (lf 140750239809598) (lf 8389566517) (lf 8389566517))) (node (node (lf 81605370723245044590043142) (lf 117656804655190) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7583703057) (lf 1026937269984690260) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215151174) (lf 1153030365788028942) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153060609204256956)) (node (node (lf 1677910037) (lf 1035923578652311580) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751532957909034) (lf 1044959917650018318) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876195) (lf 891816090379272214) (lf 1876195) (lf 1876195)) (lf 3457325)) (node (node (lf 88255274414891845003001860) (lf 783713204097630238) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369576645) (lf 1022421581366280248) (lf 15369576645) (lf 15369576645)) (node (lf 1941675) (lf 7674737344151785357360) (lf 1941675) (lf 1941675)) (lf 3506535))) (node (node (node (lf 1237127) (lf 1144008872412823596) (lf 1237127) (lf 1237127)) (node (lf 130304812884133) (lf 927840485727911988) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396716473473078722576) (lf 855787292689154060) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523800663) (lf 140751447769168) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 1035953267547095140) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 1144031961552781398) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1153012774004375572) (lf 1777753) (lf 1777753)) (lf 17249067261)) (node (node (lf 1302675) (lf 963872580610506780) (lf 1302675) (lf 1302675)) (node (lf 138551150149804) (lf 140752723279892) (lf 138551150149804) (lf 138551150149804)) (node (lf 130307497435301) (lf 1153018272636338212) (lf 130307497435301) (lf 130307497435301)) (lf 3473723)) (node (node (lf 6912598055) (lf 963857189192777758) (lf 6912598055) (lf 6912598055)) (node (lf 8486430125394151096454) (lf 127558584074344) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484269) (lf 936852088934760504) (lf 16980484269) (lf 16980484269)) (lf 3187075))) (node (node (node (lf 1646725) (lf 963869285229969460) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169870) (lf 927843785336537146) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995625029) (lf 140746884366348) (lf 51132995625029) (lf 51132995625029)) (lf 17248985321)) (node (node (lf 12013707411) (lf 774706000279355420) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 1135032458745348196) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725987057693) (lf 855787293226024980) (lf 68725987057693) (lf 68725987057693)) (lf 3293453)) (node (node (lf 6375596047) (lf 1026937269984591900) (lf 6375596047) (lf 6375596047)) (node (lf 69823216705583) (lf 1022418281489170468) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407143297191) (lf 1153018272770555942) (lf 131407143297191) (lf 131407143297191)) (lf 3227975)) (node (node (lf 7046766629) (lf 9371729710346070769708) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 124807858077766) (lf 14027399367) (lf 14027399367)) (node (lf 17114718415) (lf 1044936275599802424) (lf 17114718415) (lf 17114718415)) (lf 86870344319004)))) (node (node (node (node (lf 1204357) (lf 126452763508764) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 9371756733043346669614) (lf 11611234467) (lf 11611234467)) (node (lf 129756332327052) (lf 7305550241306580729868) (lf 129756332327052) (lf 129756332327052)) (node (lf 2007251) (lf 140751448539216) (lf 2007251) (lf 2007251))) (node (node (lf 9887652990688889487364) (lf 963886877416013908) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715618958) (lf 963883577471844430) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8117540287063797563540) (lf 7674674275065304383502) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 14020088513050675347548)) (node (node (lf 5838675991) (lf 1026915279751708700) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 1044959917515800588) (lf 1515577) (lf 1515577)) (node (lf 6510338141) (lf 1153049057888632852) (lf 6510338141) (lf 6510338141)) (lf 3277089)) (node (node (lf 2617548835) (lf 126451354222620) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 103365904982064) (lf 14161584323) (lf 14161584323)) (node (lf 909421) (lf 972880885416919088) (lf 909421) (lf 909421)) (lf 3318163))) (node (node (node (lf 303109) (lf 1134993976442454046) (lf 303109) (lf 303109)) (node (lf 103915728511147) (lf 95665028595758) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405532684431) (lf 6494001588452941152268) (lf 131405532684431) (lf 131405532684431)) (node (lf 2072821) (lf 8560226106682844512324) (lf 2072821) (lf 2072821))) (node (node (lf 113810124955787) (lf 126452763508832) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318457409704) (lf 1144030862041153620) (lf 97318457409704) (lf 97318457409704)) (node (lf 119311441748119) (lf 990869989656068110) (lf 119311441748119) (lf 119311441748119)) (lf 14093884496544902529086)) (node (node (lf 3825410069) (lf 837768490630152220) (lf 3825410069) (lf 3825410069)) (node (lf 12819325107) (lf 1022408384810631188) (lf 12819325107) (lf 12819325107)) (node (lf 1876069) (lf 140750106050582) (lf 1876069) (lf 1876069)) (lf 3457327)) (node (node (lf 125905692565667) (lf 9371756724247253647390) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151028807) (lf 1022435875017654328) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857723248810) (lf 1153030368069730352) (lf 130857723248810) (lf 130857723248810)) (lf 3375473))) (node (node (node (lf 598033) (lf 954858787440328750) (lf 598033) (lf 598033)) (node (lf 8707709976289488486564) (lf 1026919677798645812) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 103363489021964) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 140751984640088) (lf 974935) (lf 974935))) (node (node (lf 5436219409) (lf 1144039658604183652) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 1144031961552912470) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691792317210438467608) (lf 7305703368091958116372) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3547567)) (node (node (lf 1532051) (lf 102262098051100) (lf 1532051) (lf 1532051)) (node (lf 4228341791) (lf 1022418280549646358) (lf 4228341791) (lf 4228341791)) (node (lf 9003056068993060733092) (lf 972880884611612708) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408193)) (node (node (lf 783718705347707014) (lf 1134993975838244894) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1646665) (lf 1044959920871243838) (lf 1646665) (lf 1646665)) (node (lf 8523751535) (lf 140750106329144) (lf 8523751535) (lf 8523751535)) (lf 3416479))) (node (node (node (lf 1384601) (lf 1035926879268028468) (lf 1384601) (lf 1384601)) (node (lf 105015240155303) (lf 954865383100809274) (lf 105015240155303) (lf 105015240155303)) (node (lf 51133264076821) (lf 7010429358823966933006) (lf 51133264076821) (lf 51133264076821)) (lf 16443580601)) (node (node (lf 14161207443) (lf 927828389891653660) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 9372081023002843512934) (lf 103915996881045) (lf 103915996881045)) (node (lf 2072797) (lf 990895282047385620) (lf 2072797) (lf 2072797)) (lf 3244303)) (node (node (lf 12819095703) (lf 1144030862041055260) (lf 12819095703) (lf 12819095703)) (node (lf 105015911243935) (lf 1022435873675477028) (lf 105015911243935) (lf 105015911243935)) (node (lf 8781695141208057757862) (lf 140750106181670) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3211601)) (node (node (lf 11342766245) (lf 9371783753541599313964) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 1022438075651555408) (lf 14564270277) (lf 14564270277)) (node (lf 62129454063665) (lf 936853188714823742) (lf 62129454063665) (lf 62129454063665)) (lf 94567060045852))))) (node (node (node (node (node (lf 548869) (lf 102263507337244) (lf 548869) (lf 548869)) (node (lf 12416524453) (lf 963864885774172204) (lf 12416524453) (lf 12416524453)) (node (lf 14832771269) (lf 124809066037336) (lf 14832771269) (lf 14832771269)) (node (lf 13577312605488242360368) (lf 936856487249707076) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1006739467) (lf 102263507648570) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 1035930175722487866) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762974726246480931749908) (lf 7969669057857863204878) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 15638143161)) (node (node (lf 46732801187861) (lf 1035914782559158300) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 1022407284762116108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825498701903) (lf 7674701299961603538964) (lf 69825498701903) (lf 69825498701903)) (lf 3277077)) (node (node (lf 6509813789) (lf 1135024762163740700) (lf 6509813789) (lf 6509813789)) (node (lf 139650796044462) (lf 1022418281623388198) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731273498665) (lf 1153049059096592422) (lf 57731273498665) (lf 57731273498665)) (lf 3408215))) (node (node (node (lf 1335431) (lf 139646903238684) (lf 1335431) (lf 1335431)) (node (lf 12550758563) (lf 927837187193028654) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784587) (lf 6051198665889813790732) (lf 52232238784587) (lf 52232238784587)) (node (lf 1859795) (lf 140752253845596) (lf 1859795) (lf 1859795))) (node (node (lf 774698310208405636) (lf 116555749425157) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719401) (lf 1144027563506270286) (lf 3288719401) (lf 3288719401)) (node (lf 1761367) (lf 936852086116188174) (lf 1761367) (lf 1761367)) (lf 1711436585663037532)) (node (node (lf 118208171532435) (lf 810743593928343580) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622745) (lf 124807187382286) (lf 12416622745) (lf 12416622745)) (node (lf 6510321753) (lf 7010555464011580047382) (lf 6510321753) (lf 6510321753)) (lf 3260709)) (node (node (lf 12013887651) (lf 1144052852273938460) (lf 12013887651) (lf 12013887651)) (node (lf 11953868501719538221060) (lf 1022425978875985968) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 909411) (lf 7674701315354766327856) (lf 909411) (lf 909411)) (lf 3391845))) (node (node (node (lf 1613957) (lf 927836090164428844) (lf 1613957) (lf 1613957)) (node (lf 103915728511141) (lf 9371981913024715604014) (lf 103915728511141) (lf 103915728511141)) (node (lf 130855776862350) (lf 7969786150348663422988) (lf 130855776862350) (lf 130855776862350)) (node (lf 16980549845) (lf 140750776680518) (lf 16980549845) (lf 16980549845))) (node (node (lf 7600842271574581174406) (lf 7516979207) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 434227) (lf 1135023662652325972) (lf 434227) (lf 434227)) (node (lf 135804116066455) (lf 7969669061156398088212) (lf 135804116066455) (lf 135804116066455)) (lf 141304358953151)) (node (node (lf 10268893333) (lf 1026919677798285340) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021045) (lf 1022424877485293588) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280612) (lf 972859989193064470) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522869)) (node (node (lf 8412490009117514285188) (lf 927828391100006430) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 124807321976894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501029) (lf 8117540266714912718896) (lf 8389501029) (lf 8389501029)) (lf 3359091))) (node (node (node (lf 1187975) (lf 95666438012974) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 1026919678603984948) (lf 1433647) (lf 1433647)) (node (lf 1761491) (lf 1153025967607234572) (lf 1761491) (lf 1761491)) (lf 17114783959)) (node (node (lf 14026940557) (lf 1144040758250029158) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447603) (lf 126451354222688) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564368585) (lf 7010591491709087449108) (lf 14564368585) (lf 14564368585)) (lf 3260681)) (node (node (lf 6241361933) (lf 113256140750876) (lf 6241361933) (lf 6241361933)) (node (lf 4228243487) (lf 1022435872735952918) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563847118798886) (lf 140748494979108) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195205)) (node (node (lf 1384489) (lf 9371981904228622581790) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 1022438074846249028) (lf 5436416069) (lf 5436416069)) (node (lf 7449927727) (lf 8560172056890246201400) (lf 7449927727) (lf 7449927727)) (lf 3359103)))) (node (node (node (node (lf 155659) (lf 117653515763717) (lf 155659) (lf 155659)) (node (lf 15637881001) (lf 9371972904725949218860) (lf 15637881001) (lf 15637881001)) (node (lf 14832771213) (lf 1044959922884509788) (lf 14832771213) (lf 14832771213)) (node (lf 958515) (lf 936857586761334854) (lf 958515) (lf 958515))) (node (node (lf 11476770955) (lf 1135009369605242938) (lf 11476770955) (lf 11476770955)) (node (lf 131404458746023) (lf 1026922977138868282) (lf 131404458746023) (lf 131404458746023)) (node (lf 121510599237829) (lf 846773496498749454) (lf 121510599237829) (lf 121510599237829)) (lf 1108019664322756792)) (node (node (lf 83418980840616371656237060) (lf 783720896249823260) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4228325415) (lf 124807187365900) (lf 4228325415) (lf 4228325415)) (node (lf 52232641437727) (lf 1153029266679037972) (lf 52232641437727) (lf 52232641437727)) (lf 3211543)) (node (node (lf 237593) (lf 7516979228) (lf 237593) (lf 237593)) (node (lf 4228325425) (lf 1022425978204897318) (lf 4228325425) (lf 4228325425)) (node (lf 13282160193960214593576) (lf 828759094768107568) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3211609))) (node (node (node (lf 1597579) (lf 810734803271188510) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 954858786031042606) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232238784527) (lf 7231790286609372577804) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007157) (lf 1153030369009254462) (lf 2007157) (lf 2007157))) (node (node (lf 81604190059559036492267526) (lf 1135023663256404052) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62125695672361) (lf 1144027563506401358) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 855762000834707470) (lf 48934106488855) (lf 48934106488855)) (lf 141304224522429)) (node (node (lf 963857191877664902) (lf 963865983540641820) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1414197357364863026) (lf 1022435872199081998) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 1859683) (lf 828744801116946454) (lf 1859683) (lf 1859683)) (lf 3309863)) (node (node (lf 55528894341157) (lf 9371720695450234617886) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295802051) (lf 1044959919931719728) (lf 14295802051) (lf 14295802051)) (node (lf 109412288176133264657432618) (lf 7674728336952530599984) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408231))) (node (node (node (lf 319495) (lf 94566926385196) (lf 319495) (lf 319495)) (node (lf 130304812916909) (lf 837768493180338228) (lf 130304812916909) (lf 130304812916909)) (node (lf 62128917192721) (lf 7231952416195958210572) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443416757) (lf 1153040265822011472) (lf 16443416757) (lf 16443416757))) (node (node (lf 139279) (lf 139646903238752) (lf 139279) (lf 139279)) (node (lf 12148170915) (lf 1035945568885276758) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 7231862348601457147924) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140754603131070)) (node (node (lf 14563877013) (lf 1144013269854748700) (lf 14563877013) (lf 14563877013)) (node (lf 138551150198964) (lf 1022438071625023508) (lf 138551150198964) (lf 138551150198964)) (node (lf 134705812644037) (lf 1153012775078117412) (lf 134705812644037) (lf 134705812644037)) (lf 3359035)) (node (node (lf 1368103) (lf 954849988864278558) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 124809066807384) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941733) (lf 1153042462697816112) (lf 1941733) (lf 1941733)) (lf 3539315))) (node (node (node (lf 1187973) (lf 837768495663366196) (lf 1187973) (lf 1187973)) (node (lf 34637770711055) (lf 1144013269855240244) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728659) (lf 1153040261258608652) (lf 1728659) (lf 1728659)) (lf 16577798361)) (node (node (lf 1543675923) (lf 139646903238768) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 139646433362016) (lf 103915996995733) (lf 103915996995733)) (node (lf 1810525) (lf 8117396136133673811988) (lf 1810525) (lf 1810525)) (lf 3195149)) (node (node (lf 4228112407) (lf 1144027563506122780) (lf 4228112407) (lf 4228112407)) (node (lf 4228341791) (lf 140752723296278) (lf 4228341791) (lf 4228341791)) (node (lf 135805324288199) (lf 7010555472807673069606) (lf 135805324288199) (lf 135805324288199)) (lf 3342661)) (node (node (lf 7046766631) (lf 7895990184446622285868) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 1022431477910601798) (lf 7047094345) (lf 7047094345)) (node (lf 17114718439) (lf 8117540271112959230008) (lf 17114718439) (lf 17114718439)) (lf 3473791)))) (node (node (node (node (lf 548883) (lf 9060483100) (lf 548883) (lf 548883)) (node (lf 3959791659) (lf 7822230230848925761582) (lf 3959791659) (lf 3959791659)) (node (lf 15906611341) (lf 140753059471464) (lf 15906611341) (lf 15906611341)) (node (lf 111830139851395718072385586) (lf 972891881338503248) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1155085) (lf 113258758144078) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 954876377143345230) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704738771093) (lf 792711606051405838) (lf 134704738771093) (lf 134704738771093)) (lf 1040507)) (node (node (lf 954862087049461892) (lf 954857684640038940) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544570687526) (lf 1022435872064864268) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 12913288357932668993566) (lf 8560280123490093989908) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3178785)) (node (node (lf 794641) (lf 125351842578460) (lf 794641) (lf 794641)) (node (lf 175926021652528) (lf 1044959919260631078) (lf 175926021652528) (lf 175926021652528)) (node (lf 15638241481) (lf 882808892869345328) (lf 15638241481) (lf 15638241481)) (lf 3162463))) (node (node (node (lf 7158066364012550996100) (lf 86870479077406) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292748) (lf 9298122879135705120814) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 131405666967751) (lf 6789077436038792790028) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852564565) (lf 1153049060707205182) (lf 7852564565) (lf 7852564565))) (node (node (lf 113809185431691) (lf 117656670568534) (lf 113809185431691) (lf 113809185431691)) (node (lf 91882494582086001678942224) (lf 1035944469373648980) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151126) (lf 1153035863346249742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1139544861982818492)) (node (node (lf 204823) (lf 95665028186140) (lf 204823) (lf 204823)) (node (lf 12819341499) (lf 140752723230734) (lf 12819341499) (lf 12819341499)) (node (lf 1892579) (lf 936852086653059094) (lf 1892579) (lf 1892579)) (lf 3522861)) (node (node (lf 88255274414894044026257412) (lf 9371729702649489375262) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369674949) (lf 1022424879901212728) (lf 15369674949) (lf 15369674949)) (node (lf 1958115) (lf 7969885249331675054128) (lf 1958115) (lf 1958115)) (lf 3309929))) (node (node (node (lf 1368199) (lf 810743599364210734) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 954862083492184116) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448465) (lf 936852085981970444) (lf 14027448465) (lf 14027448465)) (node (lf 1040503) (lf 1153049061915164752) (lf 1040503) (lf 1040503))) (node (node (lf 5435957261) (lf 1035953267681312868) (lf 5435957261) (lf 5435957261)) (node (lf 837768498751226002) (lf 1026938370301657174) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332287348821) (lf 6789194534027151147028) (lf 53332287348821) (lf 53332287348821)) (lf 17249059068)) (node (node (lf 12550660235) (lf 102261024309276) (lf 12550660235) (lf 12550660235)) (node (lf 1564735) (lf 1022407285433204758) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 7231952429390097743908) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522875)) (node (node (lf 88859811084653856798556166) (lf 1026907583170740254) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 17181728956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941677) (lf 972880885953790008) (lf 1941677) (lf 1941677)) (lf 3219847))) (node (node (node (lf 1253521) (lf 98964972765236) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122137102) (lf 9298086856935755857978) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995624981) (lf 1153049057351761932) (lf 51132995624981) (lf 51132995624981)) (lf 17248985305)) (node (node (lf 14161191059) (lf 783713199668314140) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 1144039658134306916) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718556701) (lf 882808890990297108) (lf 68725718556701) (lf 68725718556701)) (lf 3326221)) (node (node (lf 6375858207) (lf 1035944469373550620) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705567) (lf 124807187562532) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805189808295) (lf 828753597209968678) (lf 135805189808295) (lf 135805189808295)) (lf 3260743)) (node (node (lf 3825606697) (lf 9371756731943835041836) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 1044959921408114758) (lf 14564270279) (lf 14564270279)) (node (lf 17114718383) (lf 140749837156408) (lf 17114718383) (lf 17114718383)) (lf 86870478536732)))) (node (node (node (node (lf 1335429) (lf 126452897726492) (lf 1335429) (lf 1335429)) (node (lf 12550774955) (lf 837765194645454894) (lf 12550774955) (lf 12550774955)) (node (lf 129757137731724) (lf 7674485122781442850828) (lf 129757137731724) (lf 129757137731724)) (node (lf 2007219) (lf 990910677894529112) (lf 2007219) (lf 2007219))) (node (node (lf 9887652997286160605188) (lf 116557158809684) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8781505959233624260750) (lf 9298122896727891165262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834406036) (lf 828740403070435342) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1711436586065756268)) (node (node (lf 5838725143) (lf 1035922479140667420) (lf 5838725143) (lf 5838725143)) (node (lf 466997) (lf 140752723214348) (lf 466997) (lf 466997)) (node (lf 53332690018385) (lf 1153011674626949142) (lf 53332690018385) (lf 53332690018385)) (lf 3326241)) (node (node (lf 11208532131) (lf 1135033558256893980) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 124807187660848) (lf 14161600707) (lf 14161600707)) (node (lf 893027) (lf 990895283926433840) (lf 893027) (lf 893027)) (lf 3375457))) (node (node (node (lf 565253) (lf 1144001175697211422) (lf 565253) (lf 565253)) (node (lf 97318390292621) (lf 1135002771931267118) (lf 97318390292621) (lf 97318390292621)) (node (lf 130855844044998) (lf 6789194529629104635916) (lf 130855844044998) (lf 130855844044998)) (node (lf 2007269) (lf 1153035866970128452) (lf 2007269) (lf 2007269))) (node (node (lf 113811198828687) (lf 126450683084807) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318457409680) (lf 1026937270790029396) (lf 97318457409680) (lf 97318457409680)) (node (lf 135804250415303) (lf 1153042460416114702) (lf 135804250415303) (lf 135804250415303)) (lf 14093884496544902398014)) (node (node (lf 5972893717) (lf 927840484519739420) (lf 5972893717) (lf 5972893717)) (node (lf 12819325099) (lf 1022413882368851988) (lf 12819325099) (lf 12819325099)) (node (lf 64328477483077) (lf 855766398881218582) (lf 64328477483077) (lf 64328477483077)) (lf 3309873)) (node (node (lf 125906229436579) (lf 837756398552432670) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 1022438074040942648) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941613) (lf 7969930285327948841008) (lf 1941613) (lf 1941613)) (lf 3408241))) (node (node (node (lf 335897) (lf 95666437881902) (lf 335897) (lf 335897)) (node (lf 8707655931444491223180) (lf 1035926877187604532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430150867) (lf 1044938477039058956) (lf 14430150867) (lf 14430150867)) (node (lf 2089207) (lf 140752253075548) (lf 2089207) (lf 2089207))) (node (node (lf 9731956877) (lf 1144039658738401380) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 1035953265466703968) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691792317210304249880) (lf 7674638249566820237332) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3383707)) (node (node (lf 1532043) (lf 1135009369000722460) (lf 1532043) (lf 1532043)) (node (lf 8523341883) (lf 124807187447830) (lf 8523341883) (lf 8523341883)) (node (lf 9003074083391570215076) (lf 103365099634724) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473729)) (node (node (lf 8486285992611741450374) (lf 1144001175227203614) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 140752723623998) (lf 4899528773) (lf 4899528773)) (node (lf 7584211023) (lf 7674701319752812838968) (lf 7584211023) (lf 7584211023)) (lf 3441021))) (node (node (node (lf 1646745) (lf 98964972896308) (lf 1646745) (lf 1646745)) (node (lf 97318524477583) (lf 9371900854828492554298) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972254741) (lf 6124994650483552600078) (lf 48933972254741) (lf 48933972254741)) (lf 16443449529)) (node (node (lf 1466515) (lf 954849988058529820) (lf 1466515) (lf 1466515)) (node (lf 134702322458773) (lf 1144052852273938544) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353237) (lf 103364025892884) (lf 16980353237) (lf 16980353237)) (lf 3260687)) (node (node (lf 12819095695) (lf 117654187327516) (lf 12819095695) (lf 12819095695)) (node (lf 140200551866543) (lf 1022438072698765348) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076843046387410583718) (lf 7674701309857208188966) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244369)) (node (node (lf 11879653543) (lf 927836088755142700) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 124808529166416) (lf 15638012101) (lf 15638012101)) (node (lf 13577312605488510992464) (lf 972881985733853246) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 95666437472284))))) (node (node (node (node (node (lf 90119) (lf 102263641554972) (lf 90119) (lf 90119)) (node (lf 15637749925) (lf 1026915279752134700) (lf 15637749925) (lf 15637749925)) (node (lf 15906513093) (lf 1044959922616074328) (lf 15906513093) (lf 15906513093)) (node (lf 13577312604388730732592) (lf 972885284268736580) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5033271307) (lf 1026922978548154426) (lf 5033271307) (lf 5033271307)) (node (lf 105015105904807) (lf 102262098362426) (lf 105015105904807) (lf 105015105904807)) (node (lf 121510599237843) (lf 8117243010447808053262) (lf 121510599237843) (lf 121510599237843)) (lf 1153056760913527000)) (node (node (lf 83417800140907063963435012) (lf 86868935032860) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 1022408384273760268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332689936415) (lf 8117423157731438084116) (lf 53332689936415) (lf 53332689936415)) (lf 3293461)) (node (node (lf 253977) (lf 1144031961552699420) (lf 253977) (lf 253977)) (node (lf 139650796044446) (lf 124807187578918) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454243913) (lf 846777896827027504) (lf 62129454243913) (lf 62129454243913)) (lf 3424599))) (node (node (node (lf 1597575) (lf 139647037456412) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 9298086850338686091310) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535523139599) (lf 6493920523659648335884) (lf 44535523139599) (lf 44535523139599)) (node (lf 1859763) (lf 17181409374) (lf 1859763) (lf 1859763))) (node (node (lf 1171471) (lf 116557158940756) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 1035941171509903438) (lf 62125695688745) (lf 62125695688745)) (node (lf 52232775721043) (lf 972880883135217678) (lf 52232775721043) (lf 52232775721043)) (lf 141304224719037)) (node (node (lf 711652314142883974) (lf 837765192095219740) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716906541208) (lf 1022424877082640398) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510321745) (lf 7674638250666331865110) (lf 6510321745) (lf 6510321745)) (lf 3309861)) (node (node (lf 8338730055520019054755) (lf 6420241643651337650206) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 1022431476434206768) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909355) (lf 855780692532379696) (lf 909355) (lf 909355)) (lf 3424613))) (node (node (node (lf 1105927) (lf 954857687928700972) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 1135002771931398190) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 792710506539778060) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 1153049061244076102) (lf 16980549813) (lf 16980549813))) (node (node (lf 7600842271574514024582) (lf 9060614240) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3959857203) (lf 1144030862041284692) (lf 3959857203) (lf 3959857203)) (node (lf 1108004270019068102) (lf 8117243013746342936596) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 141304358887615)) (node (node (lf 12416393367) (lf 1035926877187244060) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021037) (lf 1022425976996937748) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598382910851810972958756) (lf 990874387702579222) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3408183)) (node (node (lf 8412526037914533249156) (lf 8412643126002923978782) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848774) (lf 124807724630084) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315693613) (lf 972874282844225584) (lf 7315693613) (lf 7315693613)) (lf 3391859))) (node (node (node (lf 1253511) (lf 1135002772535476270) (lf 1253511) (lf 1253511)) (node (lf 34637904994343) (lf 9371972909123995729972) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 1153029266142167052) (lf 14430134467) (lf 14430134467)) (lf 16577781975)) (node (node (lf 14027202705) (lf 138546787516421) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 1135033558256894048) (lf 101716973740197) (lf 101716973740197)) (node (lf 977398781112287384) (lf 7231952420594004721684) (lf 977398781112287384) (lf 977398781112287384)) (lf 3293449)) (node (node (lf 51129237020685) (lf 1035941170838618140) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341871) (lf 1022438071759241238) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563297027211302) (lf 1153049058962374692) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227973)) (node (node (lf 2751782949) (lf 1134993975838375966) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 124807723860036) (lf 5973286981) (lf 5973286981)) (node (lf 8523735119) (lf 1153030368606601272) (lf 8523735119) (lf 8523735119)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 117653515763719) (lf 286731) (lf 286731)) (node (lf 8560118009301034123428) (lf 9371981911925203976236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906513037) (lf 140752723869788) (lf 15906513037) (lf 15906513037)) (node (lf 974947) (lf 972886383780364358) (lf 974947) (lf 974947))) (node (node (lf 1171595) (lf 1144016568860000314) (lf 1171595) (lf 1171595)) (node (lf 131403384938639) (lf 9371972912422530613306) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510599237781) (lf 7010555459613533536270) (lf 121510599237781) (lf 121510599237781)) (lf 1153056760108089528)) (node (node (lf 810731505810817156) (lf 810742494416699420) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228325399) (lf 1022424876948422668) (lf 4228325399) (lf 4228325399)) (node (lf 69825364418591) (lf 1153030366190682132) (lf 69825364418591) (lf 69825364418591)) (lf 3227927)) (node (node (lf 6509797401) (lf 138546787385372) (lf 6509797401) (lf 6509797401)) (node (lf 516153) (lf 1022431475763118118) (lf 516153) (lf 516153)) (node (lf 15638257893) (lf 8560118009296671146032) (lf 15638257893) (lf 15638257893)) (lf 3227993))) (node (node (node (lf 1335443) (lf 927828393717252126) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 9298113871936450363438) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232104501263) (lf 666609716973174796) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389566565) (lf 936853182406590526) (lf 8389566565) (lf 8389566565))) (node (node (lf 81605370651179753903570950) (lf 1144030862511161428) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7583703085) (lf 963886874932985940) (lf 7583703085) (lf 7583703085)) (node (lf 47834326425623) (lf 1153025967741452302) (lf 47834326425623) (lf 47834326425623)) (lf 139104664395965)) (node (node (lf 963857191810515078) (lf 95663954444316) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1414197357364863018) (lf 1022438071222370318) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 827491) (lf 1153022669743390742) (lf 827491) (lf 827491)) (lf 3375405)) (node (node (lf 88253503491431971867082756) (lf 7895990176750040891422) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369543875) (lf 140752723509296) (lf 15369543875) (lf 15369543875)) (node (lf 1958125) (lf 8560172052492199690288) (lf 1958125) (lf 1958125)) (lf 3424615))) (node (node (node (lf 581639) (lf 1135001673023848492) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 837768494254080052) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644407632502259728) (lf 7674674273965792755724) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023543) (lf 990906273539784784) (lf 2023543) (lf 2023543))) (node (node (lf 5435957263) (lf 139646433230855) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 117655261151318) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270018969750) (lf 8117306064141126238228) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 140754603065534)) (node (node (lf 14564139161) (lf 927843783054671900) (lf 14564139161) (lf 14564139161)) (node (lf 138551150198956) (lf 124804502634516) (lf 138551150198956) (lf 138551150198956)) (node (lf 134705812644005) (lf 846773497975144484) (lf 134705812644005) (lf 134705812644005)) (lf 3391803)) (node (node (lf 3154452519) (lf 954849989938020382) (lf 3154452519) (lf 3154452519)) (node (lf 127008023109831) (lf 124809335242844) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676909) (lf 140749300285488) (lf 15906676909) (lf 15906676909)) (lf 3252619))) (node (node (node (lf 1253509) (lf 927840488210939956) (lf 1253509) (lf 1253509)) (node (lf 91276186993368266130636814) (lf 9372080995515052818484) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1744981) (lf 990868890144440332) (lf 1744981) (lf 1744981)) (lf 16577798329)) (node (node (lf 10134659219) (lf 139647037456496) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 1144052852273938528) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725987057749) (lf 8560117993903508357140) (lf 68725987057749) (lf 68725987057749)) (lf 3244301)) (node (node (lf 6375596055) (lf 963886874261880860) (lf 6375596055) (lf 6375596055)) (node (lf 8523341883) (lf 1022408385884373028) (lf 8523341883) (lf 8523341883)) (node (lf 135805324288167) (lf 792724800190939174) (lf 135805324288167) (lf 135805324288167)) (lf 3162439)) (node (node (lf 3288670245) (lf 783720899605282860) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 1022435875957178438) (lf 7047159881) (lf 7047159881)) (node (lf 16040911055) (lf 8560280143281303289912) (lf 16040911055) (lf 16040911055)) (lf 3506559)))) (node (node (node (node (lf 548899) (lf 125351036682247) (lf 548899) (lf 548899)) (node (lf 3959808043) (lf 810743596881182766) (lf 3959808043) (lf 3959808043)) (node (lf 129757137731780) (lf 5534662810227242549260) (lf 129757137731780) (lf 129757137731780)) (node (lf 2023669) (lf 114361826525264) (lf 2023669) (lf 2023669))) (node (node (lf 80999653353768227677749252) (lf 1026933973664432206) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781442908838841073806) (lf 954876378217087054) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510330671253) (lf 1153018271159943182) (lf 121510330671253) (lf 121510330671253)) (lf 1007675)) (node (node (lf 954862087250813060) (lf 963864884028997660) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11437512784544570687510) (lf 1022438071088152588) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 105785658228184424395685918) (lf 1153042460818767892) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211553)) (node (node (lf 10625756948515482959888) (lf 1135032458745249820) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 4765294659) (lf 140752723427366) (lf 4765294659) (lf 4765294659)) (node (lf 15638241449) (lf 891816092124102704) (lf 15638241449) (lf 15638241449)) (lf 3244383))) (node (node (node (lf 106501) (lf 86870344990750) (lf 106501) (lf 106501)) (node (lf 11068532859376786243596) (lf 1026916379263762478) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912858267791) (lf 8117243009348296425484) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852564533) (lf 8560181070686570725444) (lf 7852564533) (lf 7852564533))) (node (node (lf 96217938927759) (lf 125353251864672) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524526761) (lf 116555749523540) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511432038389123694614) (lf 972855591146553358) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2089087)) (node (node (lf 5972893719) (lf 1135002771930857500) (lf 5972893719) (lf 5972893719)) (node (lf 12685107379) (lf 1022399588717477908) (lf 12685107379) (lf 12685107379)) (node (lf 1859779) (lf 972880883672088598) (lf 1859779) (lf 1859779)) (lf 3359023)) (node (node (lf 88255274414894044227608580) (lf 810734800788160542) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412670170696942895236) (lf 1022425979412856888) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958059) (lf 891809489551409200) (lf 1958059) (lf 1958059)) (lf 3457387))) (node (node (node (lf 1630343) (lf 837765197128482862) (lf 1630343) (lf 1630343)) (node (lf 130304812884109) (lf 954862084565925940) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912791167120) (lf 972880883000999948) (lf 114912791167120) (lf 114912791167120)) (node (lf 7986798679) (lf 990910671586295896) (lf 7986798679) (lf 7986798679))) (node (node (lf 401425) (lf 125353251962980) (lf 401425) (lf 401425)) (node (lf 1482805) (lf 1035945569556414550) (lf 1482805) (lf 1482805)) (node (lf 103971162662587912732344344) (lf 846773496901402644) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3416479)) (node (node (lf 1302667) (lf 1026922976333217820) (lf 1302667) (lf 1302667)) (node (lf 516155) (lf 1022408384944848918) (lf 516155) (lf 516155)) (node (lf 9003074085041039229092) (lf 855787294299766820) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3350935)) (node (node (lf 127005338443943) (lf 1035914782559698974) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466157489772093574) (lf 1022424880303865918) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1957999) (lf 103366441812024) (lf 1957999) (lf 1957999)) (lf 3375485))) (node (node (node (lf 1384593) (lf 1026919680013271092) (lf 1384593) (lf 1384593)) (node (lf 105015240155307) (lf 954865382027067450) (lf 105015240155307) (lf 105015240155307)) (node (lf 46734814781461) (lf 5534689832924518449166) (lf 46734814781461) (lf 46734814781461)) (lf 17248985273)) (node (node (lf 1237139) (lf 810734797835190300) (lf 1237139) (lf 1237139)) (node (lf 134702591025317) (lf 1135033558256975974) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810645) (lf 936852086518841364) (lf 1810645) (lf 1810645)) (lf 3162383)) (node (node (lf 52228882882575) (lf 116555749425180) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 1022424878559035428) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394310) (lf 8560118003799113007142) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342663)) (node (node (lf 7046832169) (lf 7822257251347178405932) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 140752723689542) (lf 15638012103) (lf 15638012103)) (node (lf 16040714415) (lf 1153049060304551992) (lf 16040714415) (lf 16040714415)) (lf 94560953008133)))) (node (node (node (node (lf 1597573) (lf 8926396444) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 8412553062806469427246) (lf 11611234443) (lf 11611234443)) (node (lf 129757137633420) (lf 7969633027961332547596) (lf 129757137633420) (lf 129757137633420)) (node (lf 2023651) (lf 118759873036376) (lf 2023651) (lf 2023651))) (node (node (lf 9731940491) (lf 116554675683335) (lf 9731940491) (lf 9731940491)) (node (lf 1450033) (lf 1035941170838765646) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 1153022669206519822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1711436586065756252)) (node (node (lf 84023517438318590189256710) (lf 94565516541980) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 466985) (lf 1022398488803180558) (lf 466985) (lf 466985)) (node (lf 6510338137) (lf 7305658333195195957270) (lf 6510338137) (lf 6510338137)) (lf 3178789)) (node (node (lf 12013838499) (lf 1144040757645852700) (lf 12013838499) (lf 12013838499)) (node (lf 1017928977795809475) (lf 103365905178672) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 1007725) (lf 103365904941104) (lf 1007725) (lf 1007725)) (lf 3408225))) (node (node (node (lf 1155205) (lf 783720902088310828) (lf 1155205) (lf 1155205)) (node (lf 103915460059301) (lf 1144009971320225838) (lf 103915460059301) (lf 103915460059301)) (node (lf 114363102445710) (lf 846773496364531724) (lf 114363102445710) (lf 114363102445710)) (node (lf 2007253) (lf 140750642462788) (lf 2007253) (lf 2007253))) (node (node (lf 6420178585566483398790) (lf 126452897726560) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318457376912) (lf 9371972926716181774420) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311441649815) (lf 140747018584078) (lf 119311441649815) (lf 119311441649815)) (lf 14093884496544365527102)) (node (node (lf 466969) (lf 954862082686615580) (lf 466969) (lf 466969)) (node (lf 12550824107) (lf 1022418280415428628) (lf 12550824107) (lf 12550824107)) (node (lf 64328477483045) (lf 1153025968278323222) (lf 64328477483045) (lf 64328477483045)) (lf 3375413)) (node (node (lf 99517413531813) (lf 837756399626174494) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687948871) (lf 124806918553656) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194661) (lf 936845485825196080) (lf 7584194661) (lf 7584194661)) (lf 3441009))) (node (node (node (lf 598041) (lf 1026916381478387758) (lf 598041) (lf 598041)) (node (lf 8707709976289488486540) (lf 98963563479092) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1745107) (lf 140750105968652) (lf 1745107) (lf 1745107)) (node (lf 2023655) (lf 140753058463838) (lf 2023655) (lf 2023655))) (node (node (lf 11879456911) (lf 126452763590758) (lf 11879456911) (lf 11879456911)) (node (lf 11363716797751741530148) (lf 125351842578528) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564384981) (lf 792714904586289172) (lf 14564384981) (lf 14564384981)) (lf 3178761)) (node (node (lf 102265185779850) (lf 1144016568389681180) (lf 102265185779850) (lf 102265185779850)) (node (lf 516143) (lf 1022424877619511318) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 140750106165284) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 1035920284480454790) (lf 1026907583976079390) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416071) (lf 1022425980218163268) (lf 5436416071) (lf 5436416071)) (node (lf 7584210991) (lf 1153025970560024632) (lf 7584210991) (lf 7584210991)) (lf 3473789))) (node (node (node (lf 1646761) (lf 1135006071070359604) (lf 1646761) (lf 1646761)) (node (lf 131403519221927) (lf 963872581281824826) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327403610133) (lf 6493929531958414721038) (lf 64327403610133) (lf 64327403610133)) (lf 17248887001)) (node (node (lf 1728659) (lf 963857187447488540) (lf 1728659) (lf 1728659)) (node (lf 6936804533563976614036) (lf 1022395190134030348) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332690001999) (lf 1044938477575929876) (lf 53332690001999) (lf 53332690001999)) (lf 3178773)) (node (node (lf 105014031999119) (lf 1026938369496236060) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866527) (lf 1044959919126413348) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870067985174806694) (lf 1153035864956862502) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260753)) (node (node (lf 12416524455) (lf 954857685445673004) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 1044959922079203408) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510992432) (lf 104466221875262) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 95666571690012))))))
set_option maxRecDepth 524288 in
private def p30973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d9e10b8e0186e638023eccf670fb13f560e985649c0317a43a6c6931c011b7636e874c9fa718bc2e2869d8d261a7279cc65d1e713cf61b48f3c8e671f0c3994fd18e921f727e7c3bf17e53f3602080430c823a3a7e5c2171e011a7e349869e9ceb085c73a4ef9847616ea700c69d0fcb3be43f24df99bf238023bcc7c30ef137e62a08df89e9f3d3c3a64fc98fc61b6c1ca4f3d8d263cf434e4f9f88fa3e7a7e3c1cd05291ea60d687a88e6306b43984fc585aa18aa7e1c2cb05862234195c697042e0dac19547a98b8e14bc31b82c5063a151416f87438f521f0c3a14fc1842a3c02398c6370a5e171c15082130a8a08cc3d387d10e613ece1508fb29f7f0b1418e83149f7b1cec3a94ea79d4e18527ddc54118293ee60f38b949f3b3e740314fb780c63e7404e4fb59d321d627d9c21304e13ec626f84c69f5f1f0c3d44fad8bc2158a371c7cf0dc6018a38ec781032e1d5c38e4fab88a23e167c280629f1b018c7c681ae9f5318bc2e2852f060a06a42a2869d1f4f1e9c3e887dc84f709ec0ee4fa5897e06027d1c78b0e171f4c38547c78fb61f1c30a4f9f9f3e04247d0c78d0e031f543804f9f87ce13727cec6ed0dc13e6e076811e9f3305240934f9787aa11127cac3170fd61d263e887488f931f443e486148f1f1f3c3c746f78fa61bda7c9c1970f1e1f3c38c46ed8faa1bb27c8c3ff0d0d3e3e03181b11f1b1c843704f8b9cf21d1a7c4c4dd0dcb018c37287909f0b3e143714f878f1e3e163e7877c9f07014414e47238f9e1c8a7c0c8db11ba02027bfc0e1010139ae73583949efb053c04044a383de06ba24dc49b0c36128a7bdc5f30da23de631084ea9eef17243504f398bea3ce27bac6630bda1b2a7b9c69706de1e8277ec4f91df91e1e3e887869ee3039c04047558ec21d523d8c7c30f613dbe15082729edb1a5c164836d06551f963f2874d0d771a5435d861106553dae74c87d69e031a5c1ab8f009ed33ca42dd4f158b863c527b3c7db0f3d3c162988f049ecb19442f086b89ec7037c0604f61877e158a7afc61d05a212641d680349ebb160c2ff4f5b87fa02027acc6e500c51b7636e872e8f6f176c35c45ad8f6e16b27abc61b09d53d5633286c89ea71a4c32986bc9ea3117c27546d78dae1f627a7c6dd0fae1a727a6c0bd08853cfe79f87869e97088c1be85f50682188c36846bf8d2a1afa7a4c37d05753d1e2f386be9e8b1f643ed875a8f43195435e46d98db21e827a1c5f50da1118e07b812e88c311842318034857b0dfc36842bb857a01dc15d44cf814e110a264c4cf0c4213227a0c5e90d2a19541bb86ba9e7f1f443f5469b8d2a1a6c79ecf0b1e771a5432885e10d75159e29885668d4b18c43524f3986fa1b2a79bc20103f6155a79ac5350a720772799c3470ba6096a798c27b057d3cbe15785fe9e5b160c2b24f2b8f5e1faa794c5370a7200d2793c6530a161ae2792c15102aa00d2791c5ff1e431f643ed87bc9e3f39a43dd47378b863c1c2ff87370fce1eea78ec5d51dc13c6e22384429e33176c78bc6950d753c5615786029e2717342dd4f118a66190c2e585569e1f14cc2e78ee09e1b0a8c3014f0b9df21f9239cc7390f5f1f443d74f09842e09c2783c213054609c2782c3bf0acd3c0e07182be9e030b2419944b388b612ca731c45f1cc51ae634a86b89dff13b42754efd8c8a1ac277dc217055609c277cc7e70fad1cee3e1873a9def1cec3e187ec9deb076c2f881de8dcb1ee4372456b87320f4a13fc0550ad609fc0ee4309808607ec0ce81c685ff0bfc30e8308814b00fc12580a49de71c043ea871681e703d4079862a9de30b2c1a04eef808218fc32081169ddb188c31484c69da315c41fb8ed08ae714d42b985ba9dd706740e24ee98c820c0a773c3030c9a15341db4ee583fa07ec12d4ee3850e0cf40d082269dc308742dd4edf8bde16ea768c0551da13b7602a81ff01013b6e078810e9db30e0c2fa83869daf03c40a5810e9dab3ad4769c2190baa16ea768c1df00660f52767c05707ee0202766c58f038d3b2e12582c09d9300fc75e4ec78a6a198c3154ec584a23ad2761c3271d8319041834ebf85e20c9a75ec0f105ea043a75dceb51d73175412d4eb7866a057a75ac03f01491c863ea8720800f07ec02a819d03bd000600880070002018c1e086df0edf1f4c3b74eb38b96190c3594eb18d2a19541bc86c09d5f10040404ead8b3a1a8c755c7d71d531b743a687c5065616a430a459d8b3a168c30a832b1d4f1f243e887509d4b03bc08a4ea380ea139a750c45b09aa12ca74fc5f708893a7633084e1098d3a6e0a9815700693a663f3874c9d2f1a541648655066639ec35d4e879d0e14aa74ac19113353a4e1e480349d2313ec3584e738a5e18dc2e38e729d1f0b2c1834e8d89aa14aa2aac5330aa93a2e38787cf0df53a2634a83750ebf085419746db8db61d7a743ce690f393a1631d85d10d693a0e35085a306553a061d780349cff070473ec533076a157273bc6330b921a723a7c6951cee1b743eb8e710e9e1b5c3f486bd0d7e18242cd869c9ce30cb43068e709cf71fa473cc7db0e9d39de34a874d0fca0cb430886bc9ceb0b1c1954e73835a1522738c32f0b461a72737c2d103bd39b61cc83f10c7a18fc1db4e6b8eb239a63f387e49ccf191435a4e6588ca13aa731c4f909d5398603a807b0581) (ReplayFast.packedGroup 6 0x41ae0e98270a0d33cac7ea50678b0215e273fc6491cfd4196319869ea0c71ba43eb506185920cb282fc14902591d163a28614a0bb07fc0f04f6982ba056c19e8f68a0b718fc24e505985960c0a81ec6650da13516288903c996f35140b58cb684a7094c2dd5057814e3c6a82ac1c120a7173c2ae5051868a1ad2827c5f70b75413619a838685a7117c27b815d05a5412e10e8340a0930b2c31550478fd21b5c35150458b8a18bc3515043843a3bc2820c08d1d6940c632f9030a07f17bc30d8617079e15dc33c84c69fc7163c7f1503d86d23d1a81dc6630bda1b2281cc5c90d393cfe79f84b48f3f1d843be479d8f3e1e7436b8e690d46166c35c50318b1e15dc2be85af0be23cdc81881daa06f3c2c34e50358be215da819c19f038540c60ce8556a05f0e641e8502d8d3a40ae7b5832ca05317b433183f5080615da813c45d0931409610081daa04703cc174810ea0430e943ab8062a03f172c32186b0a03b0fd41fb8686876717341d98554a0371f1c3f44fff8b963ffa80cc08f017d405e31d8f6108061a2a80ac0f72027051c0935011841a1662807c209064d403614c829b0442077a805c14b021d402611183409fc717347f150079bea373a802c1c10601400e2e486a2a003117c27b83b509313ffe32185549ffb17443584f63811e3d8a7fdc08f01813fe62fa8ff09fef13dc7a84fef8bea3d527f2c5cd0c923f8e1da85549f6f18ec748c5d11d213eb610b86a31ed60cba7d4c5f31ea93e6e2e884fd0d613a362778e8c9eef13f41db40c7811e031a0b6c16d19113d8631d86889ebf082c2cc4f0781ee049a773c65d1d95031606f80c49d9b0e641ea4ecb8be61b22169c2d31ebd3afe0278fee9d7b00dc7db4ead8d263ea274bc0451dcd3a0e1028ecc9ceb1a4c7564e718d263a0a048c05101211cde15c8fe28d230084348459f85461cda2cec59f0b391f9e3498e708fb7195c7b047d586de3a5a3e9c5311fc91f4634b8e748f9f012c7cd47cd8a623eb213dc05504f51d7e34b875e894700ec25147cb8d263dda3e1c147064d1f062ef8f068f431a543d047b982963af23dac2051d7d1eae0458eb68f4b038c765432f8d2e0cba2a1c52f0a85041e01c81068ac714c42b141b5807606d20d8c03b036106ce01d81b2835f00ec0d743a7807a0e9a1d2c03d07490ea601e83a8813700dc04d4097806e025a04cc0370131027601b809c823f012c08f410b8072042a056c049015902c602480b0815f012405740b3809202ca0eac04d03a9043601c810c875700f41d541b7807606da084c03902110f0e02783c2878b013c1e243c1809e0f021e3c04f078d1af634a86bc8acb14c42b247a38fb61e92374c7e70dd11dfe3f387aa8ed31ee43b447258f721c92378c7b90de11bf63dc86fc8eeb1ee43bf47738f721dd23b3c7cf0ecd1cae3e7872a8e1f1f3c38747038f9e1c0a3b0c7cf0ee51d163b087448e6b1d8439a47898f461e222d6c7c30b591e9e3e187c08e831f443a047838fa21e0a3b6c7d10f4d1d5e3ab876c8f271d5c3c947818eae1e023bbc7570eed1e6e3cd87b48e7b1e6c39e472d8f361cb2393c79b0e4d1d963ea87648f2b1f4c3ca47298fa61ca230ac7cd0c291f163e586148dd31f1430a40638dd2018a373c6e700c51b8637080628dbf1b7c0314f2d8bb214c47964f478d2a3d1a199c69706650cb634b832c86631a5c19846a38d261a8a350c6930d411b0634a86c08a8b14bc2a245478a5e151a2a4c52f0a913f6e29b8fda9f33014c7cc4f6380a23d8a13fc1fd04fd3bd602a8ef4814b038c0524f378a663cda2b5c0570ad53cce10e8f3288c7014c2314f278bce3c9a775c1fb1dd53b8e0498ee29daf010476b4ed184023b4276dc0411db53b260a58ec89feb022c76241db80aa076a0eec05503b9077e02a81de83c701540f143d580ae0f521ecc05707b10f4e02b83d287a3015c1e843d780ae0f5a0f0c05503c1071602181c49cdf015473741a78a72069a1cfc537073d0456020811482230104088410f8082043a061c0510185031e02880c68aff14d42bf4ea580823a92094c053025104ae029812a825f014c097412d80a604b2062c051018902fe02880be8183014406041138082044a093c053024d045e02081168aaf14cc2ab455b8a66156a2bec5350af915ee29a857a8af314d42bc45778a6a15da0e1c0430385072e02181ca838f010c0e341c9808607221dbc045076d39de3498e768ab314cc2ac455d8a661572681c0431a053cd602a8f349cdb01147364ff389da105a7f7c0db1fdd3fc632e86c89fdf0f7c7d54091817e02442dd4fed9b220c446954d859b0a17ec6bf4feb87aa14dc1ce862a88d3119c23480349f3f04f401e8f9e9fd335ac6c383111a453f9e6ed83931b453f962f085649fc7086407080e5052e001c12e4fe18c32187c3434fdf8c7a14cc2ab8689040a3f627eec5c7035a08ca6fac3931be92a767ee85050a022a727eecaa30a162b427cbc6610996186c3454d078cc218fc26f868a8d2300b47cb468f8d1e185c3484c6398c605846834fdb87ea0fec1cf4fd98d0e1a24689c14f064d31be31f845f0c5530be637816302ca30ba637cd1302c231ba681c069004a071a63dcc7b1a0a10ac6814e2b995a38bc2158e2a9faf3f5c0c1818b131d3f5e4ed819112113d3e3498f4e9fab14c42f286591fa9)) (q (ReplayFast.packedGroup 6 0x39741598dcf05763fbc11484e708de18fc24690a71c7e31cc1cb809d074a1d5c37a42b3a24a1a146fa424f849e0e4c0c8819303161a3c15782b305620aac14f903b0cba3b9c7fc86c90b5e16dc658800b08ad32c628f85210322064c15782b305620aac6588e1b1c9a053c342905d1ac51a3e12782af05660ac4155903b00fa01fc34781930322148428f8cb11c3639342018ff903c2358e3da91211afd31b620083ff00fe01f4636468f88020ffc03f807d0cba1a3c636c3270c821a1a127cc6d0892093c7fc9126849f31b421081cf20760f5c127845701ce0384391cdbb085e325a127cc6d089210840e78dc31c8606440ca851f0a3610bc65a80df2252030c15f82bb049e020c0f2820303fa08241148c6b012e358c6bf8deb0e461bba893c07900fe0afc6e1851f07fe3722636c1cf18da148428f851b1ff2093e127912700f201fc1ff82bf1b85449e893807b00ea0afc6e6840d1b85093e6e48e4d1812093a893c4e70c7e197477390a71b8644760728456a14f038c15f820b04121a22127c2bb222e093c11e911c98db065463691269fdf01ec8534c6da256062c0c885210a3e31b265ccff9057d31b663690e9196a3fbc65c4c6d98d631b47f7c0e707fe3fba88ec5f30b751c8e391819b223944ae06f9129057e0824105807b00fe073c290851f1dce445c72684e70c7e197434451298bea0a0436751279892062c0c885210a3e370c6e483ff21d2325c0708fef9dce115a6c2c5f3088532f62fa83810d9d1bae2d7841c839f073c15782b305620aac7f7903b0dd632f40c98191196207fc10682051b0a4484892ce53224717ec72f5121809a148472a8d63033624cc7c7c03b0b0e160c7c74cbd8dd6073c15782ab1eaa16d47f78fa92076062c0c981911962448465e8e52a243199425285210a3e386c726814f0f6a358c0f083271afe19f416b82f305ca066c31584a31a2212ec38f8d430e161f3a65ec449125132c61c98deb0a4237d2611c465098d218e03f807708ad1bae0e783930322064c0c58fa9055e0acc15882ab053e3d542db85af0cca3fbc005845708020fcc1ff84c70c361a1a005d03b00ea039400586eb010a314462f890d0f6a0972005c0e501c232fc6118c9f0a3e146c04e8cb9197a1bbc202876719621a1466083e91d7a002c4318e518b060e9a375c0e5009202b437d86f90dda02746398c510a3e146c6368c71080a319c01e86e307d21a1463a41cf9fde3ea481d8e51222e373c28f8dc907fe115c03b80c901c2039464b8c490316064404280990dd61bdc05780ad085e36ec1e9803303ba073a728cfef1f5240ec728511f81ee3e6288ec31d035d446e24790eda16e044432080f29e4717047914e519ca23fb66e785211b8539460ca81910326062c15d82291fda0afc03f807b03ca082c10181fd21da148472a8d631afe00ec0268e1b0496394463580c3005a020c1e980971c861bbc88cc3e30dc543b611481950322064c7298d830896013475e8e27049631ca7f6c07900ea038c06f8e511ca631cc65f8449010a43b40574e51894a148428d851f18d632d47288e4d010a025c37786eb0e1e1bdc057842f1c860f4c25f80311a861f3c8708d10839f0aac88b8d73009a073c28f8dc907fe115c06480e101ca325c62481930322146c04280370132373437784050dc636c41f483dd1ba236ec25f86851fd9445e0738457222b01fc15f51138b824446319869ca21f174c32386b4a21b103c2dd510b89ce18fc32f862aa20704cc07681770212440c0575109886e030a883c7b10f894416247848b09d5440e38186faa20315441db50ff81fa18aa87ec0ed021143ee0cf81c685fb081c01780f305fa1c9e2a781c68e0f07ec0ed46f38926044202fc05f00b601840d787270e0e1bcc87cc107001a025a87bc4bf025543d62e690f38c7a155a336c66d0c5543c625284e6a1df03c408850eda1ce026a875c6fd0f3143a604280af0132439e37686f8a1cb041c85a811ea1c70e6426840b1810a02c2870c48f0221437e27b84e68923153424883b6a1bb022406e80c08d7739a474c86ba8c1f183c30990db9e2e436673d8332a1af080c0e34f239e461a8a86ac2050389434e16282df863a0b7a868c63109de1a7a7adc0451eb53eae1f5852901b23eaa70ace1f0a423852867cfa70a8543363088332a19700e401e803b199943261f58bfe97232fbc5c88561180d1e6e06f828101211636373879b0b19431e5b184ab17f9431623284caa1871724318869ca18311a426550bf8ca23cec79587cca17b085c1394ecd87e23b3285dc247038942e62aa83b31d9942de0a68116a16b1c0438650b38e820b82858c639063a0b14857c10505c142761b0909ca15b07cc7ac50ab8c62400a854c2c70659429e03a82bea1473d6485150a58bd228ea84ec11d0cb64272851c79109b142862e983470d65427e0e68274a13b0c741628316a137174c35950998c9a18aa84bc5ef0cce0f3c2bb5095835a18dc2a2509386f21e82848c6310d3d423e32386b2a11b18ec345508b8432097a844c2190531421e325862aa10b08642dd50838bea0df4368508183820c1a83fc18b0306263283ec3370c5540163259004a0f71a8c78586bca0f3192c2aa50778c7a40c283ac633200541ce32e86cca0e318cc3514ad78cb2196c56b506f828a049a836c1c10aad) (ReplayFast.packedGroup 6 0xe9a8f7c5330a6e12341db4b358ba60d243e191c50d5a2cd48f68f91080647a28f6c5330a6a40447af91cc966b187c29985390c321a1c8e18191032a064c59a807f07b640741fd81c7219630545fb8beb1702013c1cb81f30a821b843b283a6966b062c0ca85350a6e47b45fb83d30842304c2908c01081a10dc58e90e9166947b630f86190d121a1c7ec85b90a6a01a403881ff04123f3c2068c15172e30045d785610bf6266a8f5ce79066520064008803010147a660485291801472602091c8a3cf2dfc5a882dd178147960a58116a3c314cc29a91e112ed478e0318757075547864ba858312e52b0e2998535120a160c4814abf8a6614d455f8ac70b062b0a8efc7e91cf20cb28eec5330a6a01ac0348598a3b730340b191cb16a245ae0338eda8f8745ac3e186ad238947668ec8b1702c22d328ecc16302ca2c028ebcbc107262eb28dfcb730a822ed274ecbbd07262eaa45ec98b0b06263245cc5330a6a22e445e858311891f0e74e87c3237d3f3e0a7808104123f3a8dfc35d17b93f3e102825c8f870d2430f85b5112a46fc039807f202e1f0c8eb901d1f2210f47e74f918c3e18642008f90a03b187c30c901ca3af187c31284e109953f3e60988951f9e473c4e891d38a1627128e7c15723a53f3e28788bf8a222a6244ac61f0b6a189429a805300a2015c45f84d1088a22cc7e78894a37f1adc1a38387069214cc29c91bf239e475610281c6a39f473c2e985b904ba00fc04591d382a63ca28e7d1bf0c320d2430f8209239e3f628e8c13903da32e28e7c5330a6a40428dfc61f0a6614d47b085990c3e473c7b04e9d868e187c8df8e9d1ec2405c8e091cf841647365e18393175d470629985350b313a761aa8e9ca17f2fcc60284ad16d13a762998a830a6a2a143128a870b06305460990bf0d0a40441dc8c091d3a12a453f51bf86c62f728b5c3470c3e16d48df916b151546fe8e091bf1321470630f85b522d647048e251cb981a058c0b28b5116364726078808b1e51471e299853500fa01ec2cc51c58c4a13aa8e0c6ad0692298c16385d3238242a41c8838f175e2f0c1258ed7163a05845a951c18a662b8c53186370c3e18643a8874123820b8418d868b16a6470e24790b6a383041477e8abaa37f187c2da916a9f9f142c7e751bd8d5a13aa8ddc4012373039c22b51b78c861ad2836c64b20d91b9637284d6a36b16bc2d98298a367068c16a51b18b9e155287bc14921ed46be077810ea35b19348d482e91a0d46ae1cc83b6a353130c262862a993f325c1c98c9ea34f07fc0ef51a581de051409545758ae215d434351a3833a070a7cdc6451f3546861368d6aa33f0b441128340a04b15fc812857685a713dc169519d8b9a0ebc2ae43ad8baa0982169c01f059618a430e82d3075a12848cdc14d1db5466633586770c55465e32a8f16a32b08140e550a18c7642828c9c49f0822127284cc45d21311f6e29887daa32317cc15e518fa0723c84797518d855e2eba0e7c1f3039d462e31d86d31d2146261dc84470879461e0a3812ca30b1f7c3d385fc91eb24bc0ac818b11e9460e81b8f16a2bf06e48af5181879e199c263517fa06e1ae28bec5d122f713ec35a4e6789f2399a76fc5351dbd39f63248e7ca2f30d8c78b51778b06176479751759e2e45ce2d38332a2e30abc119516f8cce15da797c5c31e5d45b62d687c48e8b434c162874489fb13f449751698b1e1a32498c3bf1e4e142c3f68779086113f63169169126e18c4317892b126213f48b38938a2d71b4c364516989fa24e43699167801624d28b1c6d31dcd3ed67da8394a2af0abc1ca5151842a0cca27ec4fd0fd2182449a85db22a113f63168e790dae459c4959145126e3e6c27e89250c6e24c649891570cfe3f9227ec5d109fa458a8b3ce790c6218e449b89250ba213ec8b1c62d0d6a458c1a28349124e085448651658b020a7c2ff51638c1a18b435a8345124e45861ae8332a28b451449a51519e2e1ae428488f502b2454273fc5d51cfd45662c08f17055e45643f6515f85963a3c180814b022145762e086a08f471e8c3de515b9cd23c5a8acc7a70bfd455e8008930a2ab1884346515382b20e2a8a8c35d124d453e27986a0a29b13b47a8514b9e3e1ae28a2d1451ea2170427686a0a2930ed425051458b821a8489d9144a28f1194315506d8b9e41b28a2c4f31255450e2e091418d4244fe2768e64a27b3c7c2fe513b89de1a9274ace9515c944e67cc913781f203ec336c6790cd9048601780290242430289ac3d51dbe0f42899c12b226303ec07c862aa25f022406e8eb521ba02fc896c5f71da544ae23e80ed021544a62d7841aa24f10542dd471d81b21c742275125859a0c9a147c28f1da544862b081d4a14f173c2ab4f1381b21c643be8197089e05a421090dc9beb3c4c1db4d638ada12f41ea4cb981a200dc02580ed0dc21c0437a4cb18b66107239ec4fb06a11c7e0b0809c8deb058408442b585ea044a0d5c1ab07510ace3bb8712856317b4368424f8dce1cf415a400b849e002c1588dcf1bea19746368e5305661a3e2948e5a8563002c03f80791971073e026803b03363e3c0ea87290e3e1b7c2c581b08017093c0ca81910326062c0e7903b0cba3b9c7fc86c907ae16bc2db8e450d1e115c88b8dcf05560ac4157839300151a3e0ca81911ca614a422585271cb6))) (q (q (ReplayFast.packedGroup 6 0x3d6120912680bb3fdc2a78d23006215cc6cb81ab05ae0b3c0e880f519ae430418391011b2a01743428d9a81eb07440d582cf03ca00bc5ce80f505f20bd43158d6b0adf15bc0ef405d895a018402e912b08fa1dc6384879309b107462b981e5005e368474181ed1ad6197c0ef41ab8ae6079401790c1035636840f981ed1a9e35ac0e3903103bd06ae86085731b2e153c691806103ca00bc0188b9d0d0a366c25681ab0a7640c40ef8d6b03ce353c8808d95072e1dc466b847d07521d8c3b781d107891dc633780f28357153c69181e5005e00c45ce81c71a9e079c6b581df0abe15bc0798cd725660e5c03084ad078a1dc43808765035543062b9802f0c2e19ec741c1e51b4207b46b581df1dea15da2b9c1e5005e3a0c6d081f31a9e15cc31e8641038d15ce0f2802f1d0636840f68d6b03b607cc6a785732182070c0e391b10b9e08641f8825f01464a02860c1e5005e3a0c6d081ed1ad6077c32f81f31a9e2e7407f82e68e4f1c9c6ce4e838a9e348c030805d03ca006c0178031173a19bc1fb867b0d0a4aec0798d9b1ad6335c0f38d4f2202365423e90c11d060b5c89587090f264ae426c50c18a9e00a4011801b005e00c486083d48ae715cc95ec6811b454aee2b881de8ae70c940f2802f1b4207cc0f68d4f1ad6070c0e381df03b6173c10c8572a573153c69192b78956367a95ac51f1b3d06ae030805d225611f40d552b39b2a4ac61fe83b6a55b0fdc1ea51b1838646c40e34727882230fa2a7c1e50a9e361c0a38727064d153e0f88d4f03f236845ce81e5005e07ac6b581df0ade44c4320854ea55719c433e91308e4f4aac07d8b9d0e4e35ac0f392ad1a9d1c9e0a392b11b424aac07780f903ca2e742b787271d854a6694c8c8ca5634aac07d8b9d03e607e46a78d87255b197c17352ab83ca00bc9568da103da4aaa956cb9d255a190489852af81823232956c0ef01f2185c33783028e4f03ec017913105ce1c9a955c1df1ad54aa60b592a781ee348a952c3fb09cd4a8e06a8098a49704e40b7924aa50f199492c477b8efa1dec3b086ed250e4a861ef83c0a53f07fc193529d810a4a6e06580aea5330a2c6c95297a26204a294ac14f1db94a4e1fa83d0a5232e740b4816b225e3232925c0ed24954a3e07b812aa51b108421b8d97072e4a2e25883c0a51303bc87b46cf8be61b3a943c01101310bd60f581e71b0e0bd46a7528581163aea870c0f121c14a0e0279118a503006c0118080a4ff067c16a4019803200840404eef9dde044217bc0f302210b9e17b82e70c5549f61ef8429089d43e637690f8a4f7003404c4eef9dde03ca810c04f072e408293cce6104323fba93bc2e7038d49d608982e905f218aa939c16f240149c61cc8ecd07a249be2f78578a4db0bcc805526b85e63b5a046c08d0b7500263718009021149a62168173015d44061fe9100a4cf09b405651a383f6468a91cc0392471499601c813d07d648e2931c3970ac20f0a930c17d2031497e12682ba8de703c4379525d81ba3ad292dc4390b750e961ee839707820e943b28770a4b317cc368525786b21f4292ac38103b51aee1ae82150d75494e32a8363063a39ac78b510f8692443a21dc43b0b7509e613c82850b754946256811e846f08b404d41dd80660f2c0ee42318462168c11b454f8a9e0c227d0c1091f42135a870c14d21c13a8e03c8ea28367079c0cd81b2a49f117426f863f093d493685a8108800b1dcc7ac80050781492e0b18ef3832e3bcc0844eaf81ce3aba924cc4b071e314a923c38f178945ee2568b6a8e3f034438f47578ba618643ab917aa48b47cc0c58ac2a487023c79448bd917a262291ec5b9247949060288065053a0afa915d22b17612a9e2da843d24262e645e08bb9176e2efc2fd8521154d48fe0668b2aa47b098486b825ea3c3189430c83a108fa127c8f05227891e48ba912d22517d20f945ff4fb9a44e3ee45bf523b828204e45a552399eb21c14084523781ba022405f5235808600fc13052318b72189c29985390c32097c12d91c9246148ce5d883931739435e299853921ad48c618181c6a45f05140778110a45b0e04368522b96820b745ba5229979614a45e6522783e607b45b7522587da0fa45f04f8d83363e32911c0d101b22c4a87cc70121f1488601c803d1689487e06f921d85020afa90dcb0d02c22d02907c5b5087a483c5a7521985ea481a7e7c0570b7214d429b83f307aa1034130825f008608140738fcf23f6020290bc04d1647012459152158112030a909d213175a07a45ca521383ee07b45c14c05980a2fe428f8bfc980b14a42908c04a4231c4408f4aa7885200e429a8aa7170604e475f520f8a6a2d445a48b3d167617ec5a38aa788521584553520d8bf62eaa905c11f1f46135a904c0f1022946be0a291aea40f14cc29c91d4a40b3a6439f5203886e0f4a900c135023d47fe027804b16c147f61c98ba2a3f7051c8fb51f98a4a2ef28fbc61f0c4a132a8fac0b9088547ce0c591f18322241a865c5350a72077a7cdc393174d3e3e7c785290a4e300a7c7cbfb0a4a2fe259ac5330a72081c0e3481797d611f460447c38a6614dc7cd83b68eaf471435687c30692187c29985390c3208a459a807900ee03248f681c70d0e470c0c891ef2196064c5c08c1517d614cc29a83e90a8207cc4ca8993102e018c7c78757002e) (ReplayFast.packedGroup 6 0x8ac07592b7023d006e11580871b42335c01c805d01d600bc0188b9d0152365c1fa801b1b3203641f681ab01ee05846918c3f00964a4436f86f70e16047c25283d107aa10842f783ab03b609940598c8d017a44ba1d5cfe90ce215e20d5c0871b42006c6cc83ed0456335c953803900ba367c06c8521009605bc07acf590e36065a00dc0a91b2e0fd404380290046006c01880f501c210dc04083d107a6030c0a784bd0be2361c2bc828b071e364a07accd705fa02a46cb803107ea08ac0438da10072017407580230036323402492a9019a03d4040814f1b0e138c1e8842101f636541f48f590e0a0c7408340fb881243a461f40f5973a03d469180e5187e021406692a90062367c17e83f501d603ec21083d1094a49cc1d5870c81f702bc88186fb08de1c3c75184a50f9d03d603a83f5006203ec07c84bf035502a695380a91b320ffc2b780a91b32335c07a82fd82c2058c61f840d1b3902a60548b9d05fa348c6d183a98cea19a489842fd82d2013c0438da107c6335c01c822b00ba036436f870b05f903d6027805d010e36841f1822b19ae00e47ac870501d6041c16b831d1a26361a054c04f00ba021c6d083e30456335c01c80d91eb21c1494186ef0e3202a40a4814f1a46361c07a8d95075205840b18726875303641158cd701d600bc08382d705ba353c0e18229013a30fc20892911b3a149c0cb40f599ae00e402780871b420f8c02e822b01b21b843b280f48153335c01c804f010e36841f1805d04560364370876501524a041fd8d9501eb0e5c1d3804f00ba021c6d083e30456335c01c80d91eb21c1436f876f01d600bc5ce853b0a82353c0e381c505ae041c0b08163187e367489780f5191a10ac77a92631ad502a603c80a885fb0bf43e742f582de367a054c0a9254d0b6e23790f0815303f407f808702320ee40178b9d01523fa477a81df22de442a054cec301520c9a131cc3f0f9e32340b4912e845f03547ce92a28457335c099813d0276348c6cd8d87173a4aaa054c67105cd021e0438cd701520bd474140a981520bd46cd40a98152098c11584d3010e4af466b8d4f0052008c00d802f1b0e0bfc16e893f08c2464a043c087045719cc6d1408799ae2e740438133027a0ea46914087987e034461f808704c6335c2a580eb02121c143788b9d013200440428c8d01ee03fc07e8d230c5615cc075805d24720f6c0848039006249942a78d991b2e10dc2b683d2810f152c13180a91a9e335c01c805d01d600c45cf8b9b173a11bc17a8d9b027a11f423f847b08e236546ce83fd076e15342028d9901aa0fac7ac86e10dc63af438286ed0efa08bc115810701320b6c04380ff01fa18ac327852922da114c2ee844e85eb1a1417a4769a4e6367a131ccd70ed2098a741cd9b08fa11ec6ca84111b391da65ce816102c630fc6ce80ff01fa15cc326c47d08223652131ccd701ee348c0b08163187e367407f80fd0c9a366c337876907d60f9c13147698266012c01c805d1eb21e4495a84dc8cdf03642068d988c9b2e7433645738cda366a2a7c3e10ae5098e6ca84051b31096612c85b304c5152e017854a815302a4953454b809e01346cb92bb1ad50ea689b8d9a8357442c1ea40a999ae03ac00d8031173a04640548d9707ee06ac6ca83a907ce0f946cd8d991b3e1934767814f0a96323421b83d30ae23fa22a5c3e71b36006c075803107ca36646cf83f70c9a3b3c2a7870d1ac600bc5ce854b187e103c33784350b76090407f80fd0386421c0e2466f87ee115a2a5c0850a9519360b783e51b32016c09980e101ca323461f8161010a152c38b86f90e1a065c05784ff24e5152e0b0805b07571bb404c43a98152365c66b8133009600e402e83a90756032436f870b0d0a152a1d5c133009600e402e801b1d9e153c38883ab1eb1153e0a7854b81d6367c08c9273094a3b447f443ab87ee03640668d99191a10dc22b43a9973a02a46cb81ab1b2a335c0178d9b075214ec2a781c30c9a152c29d847d07ee04cc025803900ba00a40188b9d07561d943c686e10cde090489a84a509b119be61f825f01aa032c10c8d9922123232326c47d0266012c01c805d0192478a2a7c3a90a76335c5ce80a91b2e06ac6ca847d02660b5c89587050ed20eaa1d4cb9d0152365c0d58d9519ae04cc025803900ba00bc0e382d7059e44ac3828f591dd2006c0648ecf005e0c940e341ab87ee00a4011801b005e00c4880855108c2071c167864d1d2e042e337862a8153335c099804b0072017407580290046006c01780310356153c6cd80a91b2a44042a8846f08c2071c16b864d021612748c98705080a30fc7ac80d51b3102a62568133009600e402e80eb005200bc1cb847d0ae644ac16b81c70a760ea43b187650ede1c2c05486e08ae712b4025805d01d600a437f87050ede1c2c7ac80a9878249440648421015205a4957454f805e153c0e382cf0d0a3ba22b7c1190046006c01780c90102053c6c38fe9061e076c06692988a9f0464017858f03be1a147f441ab87c20f746cd81ab1b290bf62588d9e85eb19fc7f341d185660f120d5c403005e00c42a881c7059e1a1474b405d80ba361c0fc8da103e2353c0f58d6b03ca00bc5ce81ab0ade0bf20d5c05d1b0e07ac6b581e5005e077c02e8d8703e2353c0fc8da1005e07940d5858f038d06ae02e82cf1dd1)) (q (ReplayFast.packedGroup 6 0x43ba821c34320853a063258e808827104c2dd52e58a6219640e982f8a5c7120467752e18b5e105a96fc3fb076d4b761fd92b5076d4b6e2ef85fea5b3163c965c65f0af13a062e685551d02155a95dc37b2575318e0318781089d30ae631816302ca30aa6f1cde32596284296bc057079a00d296ac0e50ae54b4e22384188eff1dfc3dd52d1852a0a4c2fb8ffa9bdb082c1604de3855e0a845244ced9bda33b423e8de2a59f014c0288180a59b039c16052cb855627ca964ceed1f333e6426852c78b8608d2962c07b03fe044418252c381be0b02740c1bd1d013d4e1b4850f1ea53d362fb8f4ca5830d8c8cb52bf842e0b240e9874b862a09c439d874a94fb0d5c1b18a7ca2cb17c414a91650af14af62c085fea577088c77840b9817210fa094c0ef02514ae68c3812d028a0c0a308c6551cd23a6478b85a71e010cbe7e987d71d3239a431785c5205a0cbc30885a71e2d4ade2e2862f0a891dee2ef877aa56b11ac27552b38baa107a957c1b9034d4aae34e8f6b1ed94aa610e825aa54f176c15792529fbb0a841098fdca547085c7e98f6b1e014a8634e87d71d320d7432a8f010b4e460a7aec2ab1eb939de10982a31cee3f7439ac7350fc54a668888f6b0fa14a462c18fd4a2a30b1c8a84fcf8b623f3a8f0c4d323c1411e2e09046a06f170481b429b82e20a6a779c1391de5124606a8490a0430f748105275829649d2920c069248148c62d89230800b013c002528d87e6115a7d5c1411f553fae02b8fea973717045cd477b8b821dea925c51b249504860378120997304d465c50b981de41ba498c5e71261183e2e690b88b4b1694307459f8bbe167a8b0c2c922c1465e2ed9196a0f30f8483c528b89f63a1211bc0d3046d49a60679268a4c70fa4931527187e249c2928c13724a11bd609c86f4a1d3032c874512b826e44aa890c1ed2241424e2849092a1ff038c87f4d9587ee365293bc20524ed1bce0a686f2a4cb080495d523d8b6248f215ac14b05691f6e2f187da8163032c05850ab89ea42aa85dc20321753f8e31e8fe2a003192480047d38ca21f4a3e7c1330f9d1f3632887cc84f707f413d47b980821ee23d2c2090f49249e47a8926a4bb022492e51ab87e246aa90ac0dd242947be1fd91ee8563198c15850558c964152902c5d11ccd40be1f8902e8ad70fc42b54eeb80863baa8dbc5f7017a0a728b0c21522c1464e1559134993b05ac0b78c9ca2df0aac7e49112a08f411c8cb4d63859e358a81bd037232d45b60b08ce2a03f2adc2e08ab909f62adc2e08ab90b7e2acc80f916d0da62aea8b6cab70b822ae42e189ff221e29542df8ab30e1e0d1c53b82c706ba442432991379cca2aba7d0c13d1f4144d61ac8fb524ad423e1a4908ea21713ec88751098b36168c86d4f7d84123df287fc203048e0b0217cc7c70e8e0c5217bc14b022e0be417b50fd83620eda860c6490ab5421e0bc8ffaa0f312a421483c0a063070c83c81c4888317dc2204f9d81c615ca790c0df20313abe03a84569d2f0a242dd4e838b5e16dc12d4227834a089a73ec66109a1367607080c29b2f082c7574093812616ea6cac569086a0f4a6b1c2cd00691c1e0ce87069a270b1c92b920505c12e7e0ad80348d9717d41c086ca97370abc81c8a9d9e42180a3bdc2ab0bfd1dc629b85350c4a187c263876987e60f4a14dc0cd0df60d9c0594293853616dc14942738bbe09ca393c4eb0c361ad2387c5cb236d1bfe3f886be8cdf1fa473c90608a9f153c20b464d8a6e14cc1db457381163ad22b7c2170fa915b654e8aee8a9f175475a84188a9b06b46a7454b87ca0e5c214928a89b304cc87e4491a4fa10a43bd401ba54e006c6cd84910cd2368a248c01b1b362e7423886751b4511fe1e8926f07a911c607f90fe80374adc00d4241810a090217ac5cd1cf909060658098836317342ab40fb848216ea054c017036101761cb92a08037012c02e80eb006204d407f80fd01e2335c01c801b1b3203640548f590e221da200dc0f119ae03f407f80eb05ea480407d886300350bf61f48f5881f704d417e870b0e2a1c443b982f50072012c02e8b9d084211c464680cd01f63d646ca83e707d2366c3368da088e30bd409a84371b3e365c23f8d9507ba11c223fc409080a30fc6ce80d10a36065a238d28d1b3d0eae01e83e51eb1006e078801a84570fd404040a987b60fb41ef8da11b2e2e741f283eb1b2a366c2488d630c55021e338867d01e5006e07b80871b42006c6cd822b19ae03ac69180a908e2365423e92b707de0eaa238c0a91a46021c6d0801b1b3608ac66b80eb256e11c408486ff0e160bd43e74471a56e012c23d8d9d07de00e402e864d080a30fc6cc80d10a520ff67ac879109b50eae3b8810884c7197c2bb41ab810a0262054cd230096021c00d8d9b0456335c0548d97095a36846cd83ef035502a669180871b42006c6cd83ef0456335c02e80a907e60fc46cc8d9508fa4adc0258039173a367c28e84d70dca1e2c06a80cf0e16098a054cd230096021c6d0801b1b360fbc1158cd7015212940d5c03900ba05840b182fd187e36746cc866f0c9a14a437240a99a4606ac17a80a8835700c41e8804b010e368400d8d9b07de08ac66b803900ba1c443898f590f26367c25581ab1b3210dc64680cb187e1364206847b1b3906ae1f7851d09b502a6691801b1b36) (ReplayFast.packedGroup 6 0x1e82866c5c5227537e635f86bd0b4e4332241c45b0905355e6fc8d56a81f186c30b84d0890713542414f998c36185c7cc84c6a7230dbc9c8479f80ba1e7c93e432f86ba0cbaa06c5db0d7d502e2c187daa813112489d87d91d194ede2c193b6a80f13546e4540588924c7a9cdc65527354d662e0913aa1874d64861540387921342a00c35d1e2e3c2c86853ff877207349b54a858fbe1e9c3bd495992b22a129fec6d31f514fee2f9843ca7f310f49fbc3f507a94fd6047815ea7e71984346513d8bb644f43db53f18a223d1a9f7c62f2071352665f816b1a914fb628086530f6d4fae22485c10a561f6435153e98442413a9f3c2c50c721f1a9f2c3ff087d45e632a9178a7c71b4c00553e188ba137c26553df863a45ba9eec0bd1d360f2474f4959832225629edc65d0da13e360f38f8ca7b302140564f9d84963e729ebc4e90c554f5609681270cc244c29e9c3fb008a014406f8f7ca7a319f425d862aa79f3724670847d1b614f361b089ba9bbf0e446ef53cb81c60b0295bd2b71f4e41129e4c4f9221d482e3d387528dcb482c00186e4a78f03b491c52ffa5fe3f029b3c62726cd4c26318917485a70fa49844027804e0b4a090c06702414e76329939c8c9714cc325536b8ca24daa84ac5c7212949de0cf92769d9f3b3c0408051087d4e469c89060a7070b249c18fca8aef198c2bb4ffd888e1072323c6471ff94f162c093b88d9b1b2476c86cca7871c1c0d853c18b964c729dfc0bd1d3d4ef63d393b8a7773dac7e553b98bba11242fe53b78bb217f29dac1492262049a872c0ed21c94ece10b8332a05740ac34f539f8cce4e7a9d8cfa70d454ebe10d81da9e1b112478653ad8892180a9d5c5db0bf9482e09b920aa753013402583188b5b1a5c2f482170b594e9e1d084a0a11f174c84753a18bee4e829d2c3ef0dc54e8e10887d4a74302f414b539f879e13429cec5e70a161b029cdc2c926970dbc9a5447588ea11cc686539984320a5a124cd2d07a508e611c82490b75441e29891071fa94e5e2f4856e8b3f074c2cf5395842e4e4a842c5f721091ac67ab86b0825f13d44c640f981f204ba9c9c33327233dac35150378bb640da9c7c5c10d454e360e989d6a71714bc8319044a7130f241cf53878bb6179c55050b3a1661f729c2c2150fa94e0e0e987510e920c529c0c02f02bd4dfe2329180a6fb44c409741d9844207629bdc4f526e94de627a8e74a6ef051c09553758bb6411a9b9c21521863dac1995371a55e3f528c0c667079e460488f84d0a6df13ec73250db86e617a410b90daa6db16dc12f536b8bc2159a700c2150b9238029b4c5bf0b590dc61b89298a6cf18642998eeb06014d964c8818313b94d8e2f68ae48e9f0d743a75361866a4cca9afc6650c554d769998ed91ea94d6e35d872ea6b33dac3af5357808a010464e535585d618aa835c213054241aa0a2c46502f6132a094c14502514d4e1af8a3ca6a302f41495329a65228241508a3aa69f074c2b3534d9cf61d0a2d2c6950b494d2e88492a08c271a5c73c8612a65f17a478b51d3a65e274245fc8bf0a1e474a45fc8bf13a14d262ed85c123054d1e8968388a2b7456c3eb517589ea1a7a30ac98f208a26222d4c7510b5116962d286150f921d542d4c7eb22e916962d485a4a68b0d9c50e534383024d0604780c2a67f05cc655533d9c42382c23e8d00a67717248c1533986b228fa99bc15d02b63ca299ac09323d54cce33286cca22b01e488a4d178bea3b4a638cd1702c231c2998c6471d214cbe0c1897ca65b389c65581771a75184e30987c6a6570d6c19942bd8cca0af2994c2af055627ba993c38124b14c9696b9024a0970d1c825532386fa40222bbc5ed0aed42162e9875721094b6e15592daa6431994916531f8556177c301531d808a010c2ae531b8cca131a916c5f52459044e0a58112a5eb172481c82a104264bd43ef4eab88b6167634983570592196c2ce8eab0d3939d616486311ce94c661f783fca62f1f5c98ace990e854c4e31885c126230b24816530f8c621a4c22d87388c2716a430983329ceb116c73a530d8b024c2a0ecc1d922c94c2e18d868ca61315041d3530787da03d28aac61b22a94c162fb8442a60728342c18a0ea6031874311868ca5ff3dac81c4e758cb639d22bfc05500ae15fa4d9c1a9034d26ae4d582a11365192e3259048a2af074c3e04c238cca308a7a2d0391e8a455a97ec5f520794bee8968926a13f17b433182b10af20d5484f52f98b9a1562869c5350be23b4a39cc5310e7115262a490d29f8b00c40198fc4a3d711c40af4ea78d2e0b247e0865b1d4d1d0e1ab90608a931d0c2a451738a62178c2d6475b872a45cc3ad85a323d545ce1ca875d0eb61e9c73c91730bfd4bde3be927ca5eb1ccc11a52f3a56a3a6a3d1c7a30bf94bc610a875f055e1d4c3998165258d4bbe1ac8d92a5db177c39d87a70f82419c79747398cae1f222b2c2710e721592975c73b0f4e09c42ff9067839a419a7dac21705563ed419952af8b0241b2676c2cd255d32a62f686630af132766548c9d19d94abe10d92aea5d314cc7695081808600fc12c4de18eb60e52696c02d0062057a647c173191d339e325908098b333ec0b08c58995333b423d84811bc1320e6548d3902e6320a654c16f02d632a264ecce708f233aa640cc9d1a5a05cc64052e78296)))) (q (q (q (ReplayFast.packedGroup 6 0x2f4c45788b10d5a472a733c7370b623fcc73386d50e6d3fce7f9901d8d5a1b527f9c6250c321a0c24c4b7f8e6e1ed45f48c6d16fe1894299861912f63fcc36a87570d5a515c25082f312993fce39b87b517d231b44bd86d50b62399a636c7b517a611bc6048b5108fa1a0c6034c0985e6479257ac47d16a1237657681911345234660a8beb0a822e0239bc7370a6a14e410481df0f6a14cc29b8c1517d62e045cb854115e22b8c0e985610316290c5fb89e1203a23747a683d28e6f1ed430f85b50b7214cc2d885350a6e30545f58b81175e150446d8af515e217ec15782ab1fc230045068a43029e31b439b8edd172e0a5c2b0920317ed05460a881551e51233ea278ba891972bd49218a6c8f6b47a47cc820d15da1a043da8a0b058246323dac20d238e0c9c16b91e90a6a2ba457685d90a66404420083db11a23e647ad8ae3119e232c34086850a72077c2c082290eae2bbc6048b9718023fcc06d81411f1a2f543da8b809fe718bc7f98f22a8d3051c9409012936b0d844da4f258a7214dc434886b06ae3c9451151e98d021a148f485330a6a1004808546780323ad2964c5330a724b22a32c5b10835205e40b8b52a8c70714178825ea8c32e645b9822d1615506ea0d8ae8a8bf2e142b08bb6a8bb2dc42a08ba2a8b72fc42938beca8b314d429b84bf07a92dbe5b7854117153fce2d88ff2a3f7124c9ff48dd8a66237446d80e70412187c31385350c320fcc7c08f7d23f63faa7e4cfc91fa5515e49181ad1331515605d8442a8a714cc29a899f0b0626629d8d3b10a852aae2ec85dd1555514692e8296a89f2cf423e8ba2a41b4834606544d97022ebc1168b1c9f3314cc29a80791f31512e2d885350b7e105c22385fd0c0e17641578a0ea88717648c7541f8a6a14dca0f53038a6614d498153ff87f619329dec5fb175d4dfe36a8688a6d714cc29c82452593080c0e25243835a28428f8c61f0c321a228c0c00d0de942ce34584031ebd41c607b92429f7f100c2cc4f9980ee16627bfc3ff08ad3dbe0c5819112153a4e0b18165186139f61ff8f7e983f0d9c1558da89837173c2c790f2982f0a8415788648d4742cc3514afd89be1a1a556ccb5085e390a549c05700a250ca4f4ce531c8a10ac65f49e380ae014c4e949cb80ae014c4e589d388ca39f24e5c06700d63fdc27349bf8cca11944dc49b38b8a3d942c193bd0fd923be2f686630afd230e1fa83ff0879222e1fa90f7097e00c41e848399836307c87b8c1685c7084c7b742218caa0d8c7df415ba3e20884171815b107205644e9483982b62b6c0ac8a9313d1056e41c8afd02b218ec33089e911da23bc2328aed0a0e2ab40ad815d1e5226cc315483988ca26fc0ac815b02ba230c28489e70cc205640ad883702ba20e479484650c76222a461c8c3118e2bac794863b0cc2222e445862a937f05644df89d90a0a272a4dfc5090a222a824dcc05300ae1342445d2c900ae26ca171d3ff23e208844458465137e0b8c4ec8505139626e48c089e2937326fc1718e6509da119433089b90fae39a41b18f3a93670b4474992c885c726fc28485111186231c5508e6502b60574276898d1e52510c52f8ff7156e0454082866126fe3a541bc82e3228e0cec19b8cf285c70b1431988c7118618747cc863d07720f2456f80350b8a089483887df0fba1ec43a0936b05c607344d9544388ca50fe320866120914ffe8f8888b137e274e9ff89d30a122b3a9ffc5010a1e2762964c62325912a4e2818aec937f27a40c189a291170564110d1f1152650fc5488a870a0214242828a81137e29cc11090d128850886232939f12b2222c44487df0fae1ec47348f3b1e820d5451093ff04424f72a1fd1f115262a1c280936f150147c68f8944106fe50fa833c63d0b1e419aa23c9bf03162a1aa20d07f13bd457e79486410c5611ac22f915f006947c6a209447250e51244ef8507030a25a24efd1f1289126e6822906513be192c4dc5449a0fe2762a23d4472892512c2868acea897511c4ec94498a0e13fc4e95447a88e51144e585031535511e55094458be64f6aa21cff714f551060ac943f950e50f60c8895aa8770e44701422b80ae08aa3d6c1d30bc61eb4a1cce791f951ad62e986b4a2a305ec88f4e0988ca4e7c9bf4cfb9c1233ec23e8e1c84eb0d748a8426f84ea169c13742718bca09c2a1bc5e90c1150d61b78e7498a7058462954338be61112a18c3f307a950be163863327251b06329850f0d81178e32b85e2a85b116c32985a4a70719649c153698a5e4da27a7cf4f066150ae3aa87e30d4150a692b920b25b5436631792a08e9b0d74304c74d0c12183486c46099e2e18243a653ffa77e4ffc8db542786de465a8b7c35b215141be2e0869c9fd30d746fc427186d63f2c0e98fbd04e13c1610381c4811b0234052401b803641bc7f445e38bc63c12802c35f22dd339e1a182cb19ce401473f92e6a787022c01a52c58c82010c0208304a3eb11548fa43078c820c0417b8306934f0abc4d341fb83f64b12833c6630bda4f0c2bc4f6b9ed64eca3e0c5df0b821a8c3ef873b05461f048338f22a84b33e42408e069d7308741a18eb8a84701347c654218ebe3dac7e9541f87ee0f4aa0ecdb10a82354aa0dc191133d506627f896ca73f17bc1e7939f02f21112a0bc35d230550561e4843ca82717c4523541186c6) (ReplayFast.packedGroup 6 0x14d429c875b000e0a5414e92c9056e0ae485d80511196471c6cb8f5b28c91d6e1fc86270c320c140c283550b6a16e43ad805503be27cc14c475b87f2189c30c8305030a0d542da85b9053a0a5e02889f283931d5c0c2835507f214cc29a875b0f6a07241a28959151e27ec1b0835f1382288c14b87a926d622c23d4c5b90a6a1ea40ef87c3236e2f04a2f856b237d1ea62da85b914220a620e4c757039206141af87a883931d6c0c283f90c4e07244fa8a510a464f320e4c5390eae14cc0e4875b141a06141fc836111b6238c42989ad10a2054246dc53311b6148c4f04a0d87f214cc54788e313f51ed60c2835507f216e431385330a720d0454789fb06be288c3da81c911c629423dac5b50b72189c30c936706024b2414a475b86ae061214bc38f030b061414b83f90c3e14cc29a861921661a220efc5350a7207f40ef452382a201542da85b906f63e0c0a842978a461b520c2c5b50b721d6c50687b5030a0e1c50d817d052d286e1fc853f23ad06160c2875b141a0cd43da4a11a4ba51824ccc9991705283e7b79364941b148c2c088cb8daa232a4fad2c5110122c62dc85b50a6a001c45849f3808214e429b808f01e200d2435c33506991ed62da85b9052a14fc5ed475b8f6a1d6c4f9852310d6292a4ccc31116b121ae2998a430a6a29147e987df0f4e45dc52447a993e614cc52183f90a7207244718a1a8eb71d6c3da818507f20d0c50d831d066a2eca3adc7b50a46292c2998a430b8a18bc9888a228a4706143ab87a9068a148c1c28de315e1148e29181850f520d141fc861f0c4e14d430c875b10d62664003853f060a1a348fd91d70a660e4c0c8945d15c526662da85b911630a5414b817d070d21ae0c287a90eb60d143ab85b90a6614d44cf89231162268c4af89990cb2176410a8fc1055e170c34b875317422eb43d887a726d20e1c29f85630c024e84211896c8eb70d143ab83f90c3e189c299861926d60c143e18f610d1a1d6c35691fb124622c44d1895f1332512c9058fc08eb71d5c435875b0322282a435c19115151d6e29985351f821d4c0c8941b0f4e2b8c8bb8aec8a4706143d483f90a46187c30c875b178222c4346886b03222bb2435c3f90c4e14cc30c82af17324dac18291fb032246fc571475b830a1ea41a283f917660e14291886b0d5a160433f8bbb23f22a2c57682c9055e1d6a435c3f9119614fc43548cb87f247c2435c7570c3e16d42dc85330a6a14e478290171ebe27d2291c75707f214cc29a8a0f141a28442c18bc10a463d7c53391cc8f5306143d4886b0eae14cc5068535141e0fe429c81c916e6232c2c18bc11786299e3ab83f90d5a19fc5dd91f91415148e3ab83f90c3e405c20084030d5a2ee45dd8bbd0a46282a435c7a910d606124fad45128c121ae299875707f214e40e48b7311960abc5cc87c307f2187c31291bd1ec11f0e7cc8dec8f531d5c18e8a6303221ea229fc5350a7208040ef418594d22f1429f8185219218643ab83f90c4e14cc3e18b8906011f0e52889f514ce3f043a98a6d0f4e45da0c2cbc50a7e1d5c1fc8bb10f8621ac18e88810f5205445318185137514fe1fc8bb10a7e0c741fc886b17621f0c2da85b111023da2435c62717621f0c29a8619258a0c041818151000e21aa29fc53f16ba05ec1c3453fa1920fe45d885b90c4e14cc2d885350a7218641888b8703be001c1008ee506022dd45e989f514ce29bc528853f25fd43261fc831d17611f0e02980550f853dde5ab8b6b0ac22d825c4d2c9246529a629a83f90c4e18645d88bc5063a29a41808303000e2e1c1888b5d15f705ec85c486ba1721f0a3dac5350a7209940f1886b070a2e240e987b515f61d5c50782a115e30aec5d047b58a6a14e413281e310d60e145c4853303a62bc495187b491c70c740d68b7290d714d429c826503c621ac5c48335170d21ae132853510d6074c471815113ca060c4cf4af9a39201942b947c396ba0c445c347b592b2074c51147378cb217941b592be8b8f01f403f83268a932d3c58c8cb916d10fe639b83f907e215221fccaf90eae1cdc63687b50a6614d42a4807900fe0fe41fd82c1283643245c8852915c6282c5768583055e2eb22a4caf90eae1cdc02287b50a6614dc7bb85490b8e1ea429991db03222b8c2c18aec8f5314cc4588923129a1ea44cc45c78e6e19343e18af88a931cdc2998757074214d45788a0f0b8e46345348637035a15228c6c7370c9a1f0e2998537240a3ddc3e186250c320bcc341849ca1932e3c5f64af995f22bbc0c889a495f31cdc86483fb27fe47bc63687b50c3e189c29a86190daa305460784df1fd62afc5748af909e6514a864c7b50daa3f827f9cff307de0fb45fc4ff3a192301a5c7cbff0ac22e3a55fcabf1829399e1f483ef17c531b629a8539234d2b26564897b134a13bc4c84ac995922aec27a8aee959313cc2788ac898130f4c5ef4b9797be15045bc4b7b8a822dec23e8b3896ff2c3c58a847d16012afe5cb856117ed2396356835290d723940e9886a8e6f14e42998737040a07143ab920705e21b545ea48b1a8a6268a457c20925991cde39b86d50e6e22bc7f99204915f1cdc46e88af0d06514c2998abf0daa1d5c98182af11622dd45e38b9d0a82082416080e724522b8a458cc090d5a233c3d291d8915f1cdc3da8be918da2dfc73386d50f6a)) (q (ReplayFast.packedGroup 6 0x488c0a084d714861e4c5898b49006e0584409806294df43bc5a44a6d80be47142028c0494d30e4c5854a678a6614d445e4a4b960a48645854a4989522ff2522cbfb02c62d22521c3eb089e3e1c26b4a239f362ee250dcba907262eea508c0d701a22c22506c04f009a2e324fdc13f177527d606c923e93e714d429c86e11f720a5413d923293c300e401d8b389383301c8bd8bf49377189430c84f709390bee17d8b34936b4ef460a49b3886e15aa471c13321c9236e2da844290a7187c30c868c907b04cc9e347b58a6614d47af47a9982a4ef460047719d161f3a3adc62500be1044275434186822ff42158bf28df318bc2e293b08a4742fc29184a909562d82291cbef09622d92251c05301ee04b21fcc6251dfd0d06216842f17d90c36873809684fb0fd4a2c424f8c3e18940298057099904ee12e835280bf189402f84ea824f146c0b28135032d017e5f3805f168a049c870851f17c5049e5f3812702762f8c13e805f168a10345878297049e2c9a13ec4a50952077c5ef424f97ce14d429b824f0ee22a641ec842f17bd093e5f3842102e6148c875851283bf14d429b94308277017c8708b44824f09f45f08be700be2d1402080f121c22f8c0a0813b049e1e2c37b870b024e014c8388f29164e020c934412797ce049c30f862516be132c0ef920084fb2f845f3805f168a14748708be283bf077c4e8424f97c22f9c02f8b4507d6136c41e813b01de2d7a09dcbe700be2d1402085b50a6a14dc252883d09522d7c5ef805302520f64a2a8f28824f017c5a2804102de05cc5af8b270163014c838405f81622ed48fe805f024e0584587412d8a7214dc01f93c281ab07f413e8f3480bf02c45da813b0202017c06b80d1019a2e8c5878b27060600fc7ce805120e248ac5f38b5f107a05bc872405f81622ed409d80390a6a14e41c78393178e2f5c5d1936b1f3a09ec5bb8b0f17160b740cd830d04ca0aec114805f284503262008598816302c437680c901aa2e8c12780d707f204e4390870107222f5c5e38335025a15cc7fa82290eae2ddc1a682d70946004c083412d81aa2e8c5e3839117ae0cd406b824f027202c438086ed0b7216c4587812d012e43e400682d7068209741a546c983ee4a0a1fcc0e501c22c3c593812d010a025a06ac0d5049f03240b08163161e10345f240d581aa049c58740d581a202c437680d50139036e140926081ab032411488ae8193036c5d18c6d171600e402680d503d204e45f0839117ae03241348b2704ca0fe40be80c708423eac5f1868317d503265f083f9019216c4127822917d62f1c19a84170a7f1ab41a743f991c62faa096c5330a7208a411690d516ed036e06d8b27024e2c3c05886ed02c20902093cf9d178d036e093946481ab2f8406d80cf01aa0fe45d14127814a2f1a058cc6d0161005e8908561002e0f12064c7a917c102c60588b5f026603b438680c902de2f9a064c11f107a2f9a058c6f9028e236c5eb80c90a7e2e8c05886c9161e04b4593817f050202fc01481268d9314fc5d18209028e040431385330a7242ec3d28ec2825b1be446d8bd7019214fc5d186c907b6051c5c5804d0072032c9ec8169025a13845f1813d10a51b260588209028e014ca34808102d205fc01f8b27161e1ed49ec40b18a6a14dc03c80df01ce038c5938be1161e02c4210842b181114fe06b8b8b007214fc5f4875b02721f0a064c8db17ae051c5c5804d007209943648ba303d209a4593817f024e00a405f80c901c22f8409c86e10f530fac912868517c51b2613288db17ae26cc1048b8b0072187c2da86c90d021ea434182bf17d22f8c064813d0f8526ce13289ad82f60e2a471c5fb0d022fa246dcbeb1716236c5d181e9009a00e43408be90eb604e406b86e091b70d5430f85b511b61b440c248db91b62faa429c8530dc1236e1048355028e2e2c02680390a6a1a043d48be9064e1a0c0f68be3027a1b8406480d917c222bc15f88db20862f7c2b0836f12b1236e2dc85350a6e0fcc94083d3236e049a465c0d9032d214e0f6853f17d120f625285350a6e12ac2588be327ee2f7a3e1c04d03da1b8229fc68117d50c3629f8311061a2d7c57d8bd68f6b03340688b27161e05fc1408089019202fa29fc31b06060c445af8b4516ee0b740cd8619027648840f5804d0c3e14fc3d486df1f1a1ca411481d50f862fa42b08bdf0f6a0fd434647b58a6a14dc1ea9459094a2f8c5f3851f07f91ea6299853507b61d6c7af8be88eb70f6c73383e328b22f7a181c6270c324dac18190d68a7f035c5d180cd01a20fe65e38b27161e029604480a4868348649038b4505ae058409c810683bf0d040bd8b5f01da2d141fc81df1715148e04285350a6e49a494d8be1084210bc3b48bde87f30c445da926b178d077e63681df23fa2ed21a0cbd70c3e16d4368836303090a569238bb0839314144d941858392061429f88ca830b06141aa85b50b721d6c1a089b5053a148c14a83f906c220f44dd831d20e22d6c1898b848a4716d42dc805100aa0a721a0c18506820a540e483f906ae294418e834d17610d063ad818506aa3c940b4829503920fe42dc86270a6616c429a83410a46236c0398045008600fc4408353063a09748df8f5f17811d6e1af8184852b06141af8295030a3c944da429587f2189c96281c9030a0d542da85b90a66) (ReplayFast.packedGroup 6 0x65c0b4854900724ffc29a87c309be3b3482f91ff11ca07e41c986e107c62e92472c1e701b6017c00293ff08de2e645db8b5b03ee0f8c65c47c381b629a45844549800a036c2a487c3117319fc8e647c38a92036c8eb4549800a1a143418c1488a71bb438091810131002606d805f000a47bc2d8841d052a23944d9800917fe2eb43e181f5178100264d980db08a600240fc81f71731114e4d983ed0a91002645c845303ce017c00293ff08de0a542d891ef083a04e406d89b5107a0024511445391ca0a542d8805f000a47bc8fd841d03ce04e401c80db148a058c25183ed175648345b381f708a6012c7c247c383ce017c00291ef181a1f0c0b1804f07be079c02f800527fe11bc41e84a316d5288e2518b588f87079c02f800527fe11bc8f783fb181a2fd4a2c87c2801300e41f685fb08a61df43818008936b017c00291ef23f6291414a85b1083a079c9ff846f107a128c5b149b3800a1a0c600853500be00149ff84df1d9a1a0c06d88e5136a2b3c57288c7131a079c09c803901b6017c00291ef008a058c8e58bab17e207dc1df8ebe91cb017c00283fb0cfe47b22a4c0db14450a5606d80d901ae2e9a0f3c05f000a47ec06d8b3d07262cfc3418b5281b7017c00291ef23f60fec02285b103ce107407387b5052a2d444f98b4701b607e40f68b3f252a2cea06dc29500be00148fd8549167e04fc0f38b0101a200dc1fd85b123de10743da8b5101ce239494186ef071e09045a180db163d15260f3805f000a47ec14a8b0101a200dc1fd85b123de10743da8b5101ce239402293d31efa2c7c029804700ae090459b8b470dde04d488c4295852a017c00283fb0b6247bc8fd81e7083a1ed431385350c32152406880cd16362bfc4d980d527a62c445838303060a2c2c2b08b0505ba29722a4c13900be00141fd85b123de47ec0f3841d0f6a039c47293ff08de01142a486ef0e06043426c82d721ae29248f38b6b00a63df2524c8e5052a299a4f9c05f000a4ffc29a84df1d99152614a88e514ce1522409c05f166214d44d98bf28a93152402f800507f6079c3da88e527fe11bc0228b1b04822ccc02890710f8730449258b6a8a93017c00283fb23de47ec0f387b511ca4ffc2378b4d162e30344f9813901a22fc402783e30a92090404c871f165e003411480d524724b247dc454980be00148f783fb23f6079c3da8c0d13e62fc41f18b1701a22d3409c80390dde1bb494187c303f2204c5de429580be00148f7854913e60a545f849f380be00148f781e7162e16c420e88e507f614d42b589b328b210845978c0b16ce05dc874429580be00148f781e70a922c5c06883fb0f6a303414a8139007223941f189f3165e090437786ed25061f0c0fc8b9318da2ef24f9c05f000a47bc1fd81e70f6a15246068b17052a4ffc237804500a203548388b9323a22d9a2a4c05f000a0fec2d891ef23f6079c20e87b527fe11bc02285350a3627cc02889b301aa4f4c1818fb920e230445f983e30a9127ce28d82950b62017c00291ef03ce107407388e527fe11bc1fd85b516622c6412084570dde1114381945909b22da214ac05f000a47bc8fd8b4d0a362d3a0f3cf9d01c614e429990bb00be1024472800507f60114524829527a63df44fa805303ce2d7402f800527fe11bc0768ef302d62c920f3c05700aa011c02989f500be00148f7945b1796017c00293ff08de47bc29383df16fa2d9c5c981e710790a5602f800523de0a544f985270a42302a4f9c05f000a0a5420491ef17f6146c5fe49e187c63d6214ac05f08120a5406c8bca852b017c00293ff08de292447281390a7214cc85d91fb24560434380870308120fec29a829504f62f2c7af8bd300be00148fd89e107da1f0c4f98f131645292602f800523f62d02472c05f000a47bc8fd91d91f3a2d0402f800523de058c5e7400580be47142998537000a13dc95844d78a6614e490990bb1f71001600284d703da23944294a0d8b7214cc2d8853916e2518c90348e598da484c409cc6d1f724dac5c344d7800a214c26b920705e22f4a3c0c0df01b51bd6636921289af31b47dc400590a6017c8e28a49000a135c5f7885309ba29b402f91c5080a2fe406c8c071fe648ec5a5803925061b8438c86ef0efa1c04208844f162a108437a44d794da017c8e28405000a2fe406c885306363fcc29985350ad646ac2108497082248ec5a5844f162a28340b0877d10261b8a002ca6d00be471420284d7238a017c2028ff310a62a3c002878111ca29245a348e5880a2394524c49725cd23965a48429169d1e068e2805f080a3fcc4298a8f000a108426e814100721b8403186e30dda1c043c087190dea104402f840516262c4493e8b188deb471402f861f0c32058438f81970132090411481690106003437a810708de0b5c32680790d0e03044728b24800b13740a0831b00be1014022800508de1934035807d0822488c50686e100c61bb43c0844f17da2c4c5378161013209040008b2b095a41c45b14a0d807200ec01b8a4b160113766368a0c800b050402f8405000a2bc4524844f0efa1e3c26e4a4980be10145248bec95e3017c20284d78822488a002c14109ae1e2c3b7800501b2035c4fa8bed174e0f1c06a8b8e800b135c3c88a43000a2fb2547c05f238a101429985350ad63b348d58421094a11bc24b841114da))) (q (q (ReplayFast.packedGroup 6 0x1914412865105be1a6c31a80410bc223a444685bf0b060d7416385a50b521db42a1847708e634522f0c8250bc21d1434d806f007e010c03883271136160c42682191419226e020889b063a33ba44dc2df008a0c746f784811bc919163a2869b05be01bc020804500e20ca41938a1111361912508c041008a23a444dc583063a37bc9718de48e8b226c34d81ad05be18d429788250d2a01bc0208043008a01c41938655063a1d1466584771aa9237e734873e9137226c533887e91371a6c43e82df0c6a40e43eb8e6910974b04412469b85be20940218045109621dc34d863d0ab620c443f887d0b02210431885db231d212e412803f0086226c3ad884b11ae08642ed88df11b228362e9889d04b9237e06a8824908f209402180450d3618f42ad88e90b02211a44dc043008a226c31e88a38b9a157244dc825254e235a423c5db1e5d20c60218045141913e683a8fa71ce50b7e42384f9108e18fc16f8831113623a446b88250caa18fc0228041008614cc860858f11be0d8c2f0933b270a18cc444887d0596117c336849e906318fc0218045114620c446c9053109d20c631f8825008201142e092c10fd21b5c41886a09147209445192c10b8620942ed8043008a1fb43f487a70dae1f2c15788910c06160429390c1116d228e2e185db0caa010c02288d921820d8c8ac489b8086011446b855d0b9e213241ec04b1079211e16f882500860114450863d114e156c2ae85810b9e211c448c5db1e5e220e78f92c085bf284416f483189da291216fc82505be20c444d42df91221fac3f487411cf20b7c4238a6d1146220a16fc2df27de22b216fcfc114d206b4162863705bd29b64698fd31159228e412803f00863f044238219114e176c2df90d9115a15c42e9834904ba21c444ec29f24a5226ea088824912320943eb8e691fee5044418c89d0a0a14042848891113620c42328159273e220c451836f1e7529a6438888314d23f32533c5d1007e01145334a6990e20d144414a6789f6107a322c88911a6213214cc2991dea0a4a27cc041008a191422f84f90941292e2de85c50b824c7446b4a498082011432092c50c521282522c45f0941284602280410c7e117c27b84a09023062c0c18810904b28444124a238c623aaa4d9c5c113652846508865d102248b40c587f29423197491688338322060c4194a0d8c7a414a466c5d504b920964668191104927d61a28fcc93e704fc67549b58cca43124d9c4ff281123961df84b2910f221c34d888c91a70d1c2b848138b8a172442547c386863f323dac08501960c349ec476987a613423adc5cd0c7a4c7234dc643278115c610c85d3246915261cb806320421ddc23790f1078102a62a080a905a5120e10083f70ae216621fcc48b092a18aa14ac48312a60fe44a78295207e256214ac62d0c8224ec14a895f07f2253c31f89510c7a255c31d895d12b6176c4aa90cd0fbe1ec47d784ef0b8a1864328869b0b063cb484a8f231222099c97d4483852a257c4aa895b27da1fa436b89550c7618fc31e895d12a243344ab4453847a41021fcc955052a257c28285e70c7618fc31e895d12a2255c86687d71cd2195435c429592b6255431686190c7618fc31e895d12a2255c2e090cd0fbe1e9c14a894f0892177498f8b9b124e345c48842958c7e25444aa863d12ae18ec4ae90cd0fba1e0c277864112760d3430b85f31d9619dc339867524120a5495b8dd905ba33fa14ac9550c7e254431d895d09de18f44ab86410c5a185c2c18959207e15e44a9830909aa120c2a08d5a83a3196488340d5a22602c63eb8e692581029600283a10a822dbc8df831116a9016e00283a128c9002602d80d1019a0024052922315fe036c06a8b1b160e0fe4588856101622c0c00283f916220e5c14b8b01163205bc25881d10f9d02c606880a50012488c06d8b1b019a2bfc06a8b0707f22c442b080b1000a14cc29a804311a6150458240a58012036414a89f5014a2f2a1fcc43702110a5620691c483cf00141d08b970ac22dba084c5350a6e1da206dc4010f69017e1cb83c08013035c06c8a11174e0fe42068baa800b017c06d80051422102414a400581b6017c00291ef00123a743418c0e8013017c00291fb23de1d6c8ec800903ce04e406d93ff08de14cc29c851b021215240f286c908a61bbc381810d05ae304c0e3867f1f7231b48f346c983ca07dc0fc81f3141a2e62084c05f000a47ec8f7875b23b2042438685b1083a079c9ff846f0a6a204c36480ed09b205ac38292010de212941208ecd16211b2602f800507f62fcca2c8b688a93002428d805f000a47ec8f7875b23b204240f381390072013c37083e3182619fc6084453800a079c00484530a36036c29985390e3e08a4608867f1e0a5132229cb1d0cfe2c6a084c05f000a4ffc23781e70e0200248f7845309b2042420484a316c6149c5b341098012017c00291ef162e146c58c400983ce04e401c80db00be00148f791fb27fe11bc0048409142247642a489f302121c5c38c845316121b24588410980be00148fd91ef001210248ec80db1422079c09c93ff08de065c0b488e50e02114c08484d90f8603ac8098b0291cb079c09c805f000a002420480db142227cc2a4858100722394636921309ba1b841f1868317ed23960f3813900be00148fd91ef001210248ec80db1422) (ReplayFast.packedGroup 6 0x299c01f864105c223a453380b110ce0aac058806d00e20afc53381ad11e2197446c85bf01620074038807300de16642f690250b02299c0588867035a23c400f92db0f7a39e402086811dcd010653380b110ce00fc7e192c4803f299c0368041003e0114039889907a2493c4568457119211246d68cdd1b8611f433f8dbc80df299c03880b1003a076c43381ad11e232a4470858303a635c201fca6701620074038806f039e160401f88e90eda23642c187f911c100fe0e78581016200fc412876d0cde204c2a6884d107e211488987df0f4e5014424454d904a18cc058803f0a9a219442c85dd1736112442e454d839e16043b688250a9a177c319803f173639dc44b8449116d153633781cf0b021db4058806d00e20afc4128a670086235c60b83530a99073e41287450eb619bc4268731039d1d6e3a2882514ce20ac337884f0e621d6a337c0b100da01c415f8a670cde207a415ca8522251d16058803f104a299c433886510b218cc2ee918f107e19bc1a68744905318cc9ca43658baa106a01fc03f00df06b441280b110d2299c47888ed22261f5c74c9257111e1f7c3d3877b0b021ccc037806d00e201cc3b6866f1f023f74428403f81620d9401f882b031621721b2c365055620a201fc82906ca299c058803f0556219a01fc0b110520d9414f8825007e010c0ac82ab10ae1ff488987d71d323c0410888cc90531974414865d14ce23a4058886506ca209460b884d1062235c2e2929911124644408883686cb209453380b100de01b403882bf06ca219c474882d064e0c741af8d8906fe464c446482d86ca299c41d818b11910d96412836522261f8c36d882d063a0e52416c65d10530d5492c43658cba20940588865105a44d4414888906ca464441b482d863a2092414cfc9039d20960588855104a06b4440882900e200740ed85f310fa0aac533887f0cba464443692a304e221dc96c887a905321f40588855055601b403882bf14ce21fc2e08041008a01cc437887508ae112498f87bd0dae4d64438924f10e613fc6df4825905a062c43a481f869a420240dc35727051ff60588c17055620fa3fcc1db195109c610b82708f87074c2f141ad94ce06b22b8c5bf06ce17a47ae8f1f1e7506b60d680b100da010c0388571057e1fe46a945718ae223a415587c2835b15c447487c305561fe42b888e90f8602c403680410086011403882bf06ce33843fe887f035a0b74427839510621d7446c87a70b7e507423a47fd816201b403882bf00821f0c2b888e9183e1adc0218641070a0cd474741ad8ae206b43adc75b11b116f60218045263a156c2de92bc8ff31adc36a47c3816215c453388668edb010c02292f88e8b17542e0803f0086011412c829f083e106c2768447153a4e3a2b8c7451fee1f0c2b880b10eda216c42b836f26f61ff23b6cff70f861db42b847459fee1f0c2b887450edb0aac3b647c38c5a18c431782e111411db62b885c10bb600fc0228f4106ee1fb49ba87a709da4b4c30147458ae219bc7fb85db0162216c41f86310caa0d8c99d469b8c624dea337c0b100da00fc02180710baa087415f825c8c8b0dcc33745718ae219140208043008a229c43e82f511ae17143a2869b0ca6493c45a474581620ddc432469b8c6602c443285e9230519be10b94368ae315c4058806d00e2213415f8645114e010c17a88d70c5e190452580b110ca3ae47b388888ae3191405880430cde229c43282f511ae18bc700888905964b1415083670ae119be32280b11fee216c43885e90542494a322c0b110ca18c47a087e90dae45d440f45e183a608822d4c7b70b4b3c2c9c74473885e43a21bcc5db06f2411a0e7c75b11ad034e3f687a7275502c641280d3039e1f0c2398363016223a444682df8cde4b02058c0d3039e1f0c32082df104a18c452580b125422222058c82505be02c429d457186363f2229dc63120dd11ce0e780d3069215c20e7c1cf01a60b7c41284730c6a18c429d888713ea0b2c47492c50a870c6c23b453b904a0d8c9c286110bb61eec42388d688e7073c29d80d30596299c2398825111a4e142ed88e88a7720940e780d3258a0c6c239847714ce23a223bc363055e39ac9604473a0721f5c73488250caa0d8c97f903702b61af2170c043008a228a0e7c82514ce213c16f86312736210c3fc8159030620a2069c7450a76034c533884e820739ac35f40d38a7611cc3a2869b00de01c419385a510961fb43f587e91f5e1d043a48e79104a0d8c069887f11a6418443640d3904a19542df85db05be18d4297869504ca00fc0218045058a0c7411093e705c211dc0818d550a8631340e780d324a5169616f804110fa23a418e8571103e1ab40828cf08a7711cc27682df0d3618d441285c5208a1f5c73492c1104a19541b1861102b641ea239c74508e6209429d884101aa213229dc03f008a4aca23ac5db0bfd11ce037806d00e201cc2d284730e8a11d4869884e88eb0b7c02080450a7611d42e986b10cfe1a0418e8c9c88eb14ec3a2884d05be1a6c31a852f104a1a540378041008a01c4193865506c60b1418e8f1926ae1fac33f87c908ea37c229dc63b08e6197c16f846f00de01b401f804500e201cc193868d09ce425c22b841888e71a6c29d807100e61664239881b032222ea239c06f00da01c403984730b4b20040c8887488e7)) (q (ReplayFast.packedGroup 6 0xb2c4ad86290596255477f85f30ec2188c1d889110f961f7c39d818b11f24c9c49392ed22ae25621d8c5f30596201c21d862f0c62255c4a890550de20ec410f8888887718a41658eff0c4e4bec15585df0b8217cc791938f0b021f7c836873b0f621e9c4ab843b263e256422384cf213d2e261328382970f188c7a189270596188c92c894f0ec20b34158895903c6074c4ad8955055611246b691171af92e0e990895f100e1414451894e8ec30b2c1ab87610c460d7c1b18927245a257a3b3c0cd19491d861ab82cb06c223e2394c39f00691c961748ed68de314cc2e785ba8877176432c85830bfa46242b143c3842a18220dbc64126a906d68348f40803b014400e4097819605da02cc3970ec21d9c72883c2801f147438286f10e4a06dc0da8059001e025a159c23b049a10ea00bc7290ede005a13fc4ad20f20acc9394239833a09fc2a882391dd52dee0769272906f0b1c319883696ef19048284931926217ec45b4b738be24b6256dc4d527da14047434a05940a458456d47858a62195c26a845b077e1f1c3c284b296d700ac5b54b71805e043a5b7c0df01012dae01482d484030154100808096cb382474a468f8d1e394a5b1c6350a892d7e31182cd1e0a3d825accc5b02c233f25aac54112352d2e33093e0969302f48da4b4786de2a925a2c5210a3e39324e1c9c326722a2a4e1c36f26890c5632a8314917f22fc28485050a02270a5a1c03100660b5259fc07f00f6139a59ec3e30b19287e0e98a1e94a30b145284b3b8ca6143c35e4b398fd21b5c9844b378c664e6a599cc5319e52cbe16681c4940f06942dd491b940e064448d4b2788ca4d7a592c2ab04e12c8e9a692c0963f0b1c19944998c5612641d08004962f19749164b15a2b64c22589c075064d2c3e2b9841a961717949a74b0999fa0b746ae4b0383b607fc100868895ff0d8c32a82c90c2244243eb86a095fb18e4163942c8e9b08543a64af1840e08341824a8fa0aa2b8a414c36b105116962d293ec950b0d7478b8a6f9cf642a2536c2f1038529a610c93ae94cf0c0416681da949704dc26d8fa300d929262e790f2948b00e409c80d70dbd124e0a684932549284621680b2941b18f434449f5842a176c157935b258d23c610b85df0556170497587530fbe4ecc476c60d20dd23a62e093bb0d41238607391bb0766115a46cc037007600f401c8ccf184a104466648698cd221a246bcd671ac215846a648d38cba1a2a466c08b02bd232610283268d3f0d7478b87e91cf21b5c34f860d1ce122ee1ac8fb484630abc01b803b046122de3ed8f2b1e4d22d6287811d1e7e143c75848ada77641ba00ec01d1cf9054600e8150914f00748af422b803a08aa451c01d27b9228600e8ece913700749924899803a3a6a44bc01d25ad223e00e8e80911b00749794889803a358a443c01d173d221600e8f7c910300746cb487f803a473a234c01d08d1118600e846090fb007476e4035803a00d2040c01d010121ee12f821f043a057a43bcc5f045a357a43ac625274e0012439c5e31e564e72438c6250c42186c9be486f803a0ffc7b8416d82e205b2436c66127a101061f58040815307cc0544869829a43b2414c2c71051049e068812690cf2dec00248658076508a42bc62f10ad07ee32081fa90ab16fc42a484d909a0012408c04f1021021e8fd808690c310048e048498c72212228ec1330a390ad607082b480bf0f7402f403f87ea00fa42fc4672711217606593d890b7190482c48598c824122180c6410601125630c861b0c2e125493a48578d264e2a42ac5d91eb9214632092b8909f0644922484d82024782326c64d1be9212e3208eac90930b1c85748478b8645c2308c3630c21211601e902090870154920451d81da041a0bbc177026603b425886fd2421010628e8040908321047198171197d21060ba8173195d20fe330909890770d1c38748378ca64d2a419c01d266d20c622e84df20b520b619d815e899b119402b805309be1984266482ba6b23c2c9f64825829a123c40f866109cd207e0a6911a860b190418248139f26136a408c3e300dd0fe60a683f921d91bf637e8773015e00441e0480581da49423fec173032d0ad621b80c0810f124c0a683fb09ce19f43388685010e49d415a846721f91fe607b817b0f551fce22e86611f611db600e8e611b2d1d6e1e793be8e8b0f941f68e368917053424590ec8e63007499b91468d23023c348466f8cc218fc57e45bd842a4caa2a6cd0102c2317a170c3931bbd073e2ea821f014209720d6c01d0c4618a44dc9389006902c64ee836f137901ce32093d480e305ec80a406f807642b2036c137023d011600e80811efa082c3444043803a039c6cb8f7d0d11010609e84ab02ee136c7d187ce807f12fc87b803107a9007e2d785b704c1007600f803f0c8202c4021804500da215c00e885f0ab64154020883f10ca3f042c7875310c21e9c2ec85bc803b007c058806d10ae0b24037801d0b8a18bc816406f803e02c4036835710ad01b600e803f008a01bc03682ab0082415495188d680db0d6400e8217007e1904525806d0d423f4c34e84ed0c1a18c49d987531d321e9c3ac83950636292445388a10bbe16f2037c01f110a0644402406d807e1f5c3f18e990db60ccc1ca82c306364b12020c0b1182e1ff4426401f82b220cc40887f2803b) (q (ReplayFast.packedGroup 6 0xaac495892d1cea24da3becbbb0b36161c75e44738322333c2e080978b7e2b82007c5d51fee2cfc75182bf10d219d433486d30d0619fc7bf8ceb0da22e4c20d8ea30da249847bf8b3f057e0fec81784e700ce15dc5d286d1066a0d542ea8093176611c4114886b02be0b5c447841d02d208fc27693d703c2307416181e917b61df41d88ca50896003c1c982ab19361ed4627400f988635446938473012e003a225c44b116a311a3becc1d174a2ecc3be8bb5072633a40b08c4e976b310c0b08cdc8efb1b8c0c882ab19891b8e5ed81e903221b8c382c3df07da36e2371cf590dc61c443be844f0e0a05845da4ceb8dd613a46618cbe87a340a41e8857699cb23ec47e88ff120226cc48448b59eb21c6c1c981970a4222d2623cf590e36065c2908ebd188d338e1268ef8875305241d44cdf836e2f92361c4710d8616ea66dd249071e45b266cccd528560cb266ac191030626f262ecc5d02c233fa667c191198d33368dc912899974f6c92c88632251331e662931f0f7a39e436b832d0d422a22662ca3d146e2874317902a998716bc2db85b5036e097265fc34d0cd232e683e85b5066a4f6a4eac18313ae160c4ea4cb58a6e0f52657ccd70726338a652c989131e4a8c4974c37986e0584663458b928a249449d92a31295161e2c585871325328e48493df11ed327663e87f4993318cc9f54c918142028c2a740979b82162c6df8cdd1922310c6d980971a4d31fe224880898fb060c0c8883498f316c42dc826098b71b1c2dd43d199520f4401981da97c32f846ec4c598b6216e412f4c558b5e4db2614cc5902c605946144c53889e49f42168ca287af0dfc0c0425387ea0f5a11fc23f04a52e4e0a48b92989b0b744324c4187260e446ee4c3d8baa107200cc0e900312aae2ed8aaa84ab353c6c382dd19ad03ee12a80fa9427284c2248a16987733dc7068e191a6a385c6528c5507c6025a612cc251ba530d66e98cf705ba35625fdc149251d18165fd8604986717048c29112985b091415d4c27807200f401b8c2c97cb46c487d8be4984b0e3c6fd4c2190c64b3260fc1e503c207a21eac3d527f52e1e1558b869767035c5d94c1d807200ec01b8c2498330cec3154c17995246cc763474587be1d1243ac61910e9303e1e98c0b8a6e3f12604c3ff2239030e06e8089018643725ebc04b17ad2f8e5f18dd2934f0aac4d34bdb80962f6a5cfc0d7173d1d9e06c876698030ac42fa900c97ff09e415d4bfb87260e446724bc5a50e19941588bc4974b04e45d24bc58ad613425d4cbc5175205cc694412782de049a5f6c2af1d792fae8d88033033a11fa5f4c39318692f3e09a804b0dc61bec5e78393055602cc60c4be797ce36bc1ee8db897cf0fa41f18daa97cb14e43154be3872636625f0c3931b412f7e01d854107d2478a5edc04f009a347a5ebc04d009231f25e7c16f02d630825e5c05503fa020214ec22306fa0a725e3cc9702d634aa303c607178b2ea463f4b458a4214a46e3416d82da32bc0b58d3e8d1f2d1434749f3828227ca5b7c05116dd2f0ea2286d4977b2ef472a83e31c852ef61f683df1c8d2eee6248c3318761a0c1888c3c9773325c8748c48976f1904191868c976b30cc6238c4109622dea5d9c0d101b2310a5d6c0d101b2033460e4bab9b160e3c6d24ba982d605bc64a4ba7996a05ac6a14ba5827e04d46614ba3870206025d0c05101ba02025cfc0cd01b23242408c20304120c12382ccdf18f210bc66d410d821a2044382460782e205ac692447399be309c63c847319b5181666a838f19b1166e303859b0c09225e2938dc2859f0b341678889112e0e7a5cccfd30c5e433a2bfc5f10afd2e5e1c98dea972704ac362913096ab08b45aa430d861a4a72061d22d01852e3e6a5816b19812e2e09a814119890ea61d4812a970f312c3da8c9893c3013c4f04b838b9e2d8e31e855496bf012c01c883d0dbe11bc38584e7094a1f3a4abc7cf216a1362177c64105de18aa0f4c95716be07dc0f48d7696bf255c6b481ed1b1d255e0f581f903ea35c245acd8d1bd217ec6f948778ca622d20bbc42f02ed211e1a28ed88fef1fdc4db819111ed1fde0c5818312851e861ef842902ed025e21780968ac7325c2158dba8a8f27a421684291965133e43b8da2896b0c141a5444d8be650521d2d10b26620ec43b086d3123e26344d18fc11cf61d6a08dc3b10ec2133c885811b123e3f043aa87f10eb6263208dc7a10fd61e1c3a487ed0f4e1ec47d784cf0bb6442c31186270c520b9c17581a907621d8416682c30c3a19549d488471e0a3bac0e2868d00fe01ec0f284d308761fdc48d89190b7e0e94489926f023624721d2c5db0842112443186030726374a08dc5830ac64eac2a2854716c60e94226844b0c161524280811b0969211e17584fb0e1d1e86267942707611d6e32a8f7321264cbc79d85010a0a241c49a899b13061d6c4b446dd8da6423a267c6230c4e18a417382eb03520ec488584cf0da63acc5af44cf9346248c21dc2151f821b7442343b185960ec44ae862909f613aa1d8c2cb12aa18a416582cd0ec20ec44af843b0fd21b5c77f915d12b510ee32a932f0f42424c493850111f22e0c4a943b1859618a45c389550762253c77f843b0702249c4ad85c108924c7c3de86d70f964d64822891112a239fc4ab443b859625540c588f88763) (ReplayFast.packedGroup 6 0xf8c71c4bd7827204fc6784bcf9f7a42f25e3cd431afe0c446f54ba7911e058443d4b8f971e2f1c2fd8ba6947328e42c18a369777058462442d185a200d25dac8cd176a18f42384bb58116153c69692de970f2cfc098868908e22e1c0a780351fb6139a5d5c08b066e057a5c9c6410c952e1e344862b029e44925a1cc6b02c23442597c5fb1c7929265248dd0961f0e3c6c84b078baa097a561cd4b1a5617ec6a14a499ae615846dd49678baa086c12e48f58c76426a461c31d226901160718f0300d20112062c281018922d60718044911f312463a85fb18d521ee6708d1b0bf63442179c64105e61a22416cdcd19c212046d8464da83a3742325c62b0d120b947ec4487855609ca1e8c5350a663efc3d441e986a60d3c3258859059614d40f44227872633c20f4c7a915e2166207fc2eb2065003e07f877d001d03fe882800f844e07a42f9800f07a20ffc07f84871d46139c341840b1cc219a433a93db0c9a14fc91993348c9b17cc841833b067a406476f8feb0889121e27b80ff844e121c07f81e90be60f4411384871ea24f6c1ff8669001e1b4c33f92b520be11140ef847f1dc644341aa834f1852320c47c88fd1212430c479448787a20ffc113905f03d217cc0078f510da63a8c27386831cc219a49ed908306aa0cd419e901910b611140ef910d185223d465182ab17510f4611381e90be6121c75183d10cfe01f4334867527b61934221808f20320a2c6548cb523d5193684190191b0903fe047815f01fe13aa243c22703d217cc334863f09ca4f6c7a884871b0a023c32680fd105919363158ec71969162e63081611a09089e1138255829a3fdc87742279fee1b4c0f485f3001e09540988bc30cd219d40be837f0702110c274815710fe102c11342558da607a40b4800f0c9a21ec362801702fa0dfc1c08c290576223c1ff867f0d0650cc27592b50c524fdc23f8ee920ce1c1c2c5825507260abc5c3488f90f607a40be8d8490f73dec0f44781911e335a326d2d5083349746c243d19186139a1d4c41919620fec32683990879089e31582270b7507a67fb877d1fee3a8c007887b0c1e15cc7fb8ea310f619d43698669001e005c0f48ffb0f02005c1aa8c2909da13a47eb921b0b8218ac161833b19b107a6007887b1fee1b4c00b86831d462e947bf8b3f05822ecc334867f02d248b40be83d103c2094c0f48bdb116a2f8c5f08caf0bf60fb401c8c3f0752148422490e9192922d662e88b50bf630ea45accaf111f058461f487b9fee19a47518f7f167e04c400786d10b5e21ec0a4808107f62c3a43dc00f1fee3a8c2b98ff70cd21b442d78ea31efe10742fa800f26863fec34186750da613a436186e30f03320c67246e399b62cca361c6d319720d3a307c17b20bd16ce2d9841a8b0f149c983457798822eaa249c5d90bba259a225cd9f02de348a1b2c5b1082d02867748b2f05fd005e19a834e801f005c7fb800f0d06028485b88690c4e0c0412392328143005c7fb80a302622cfc33a86690d0619fc00783650be6112c050840d092648c40ef921d2865124e2ea8f1d08e216ec466821b111902862f98b3f0146361490e80a0889719a492c4365802e3fdc0518b3f0cea19a4341867f001e3dfc1b286c7014243fc78182ff0702345c07dd22b0fed02860988b3f0baa0284918847101f60bfc12d8ee1047e086c3158b4300690d96334801701860d947fb80a31efe2cfc33a867f0baa028400793db0b6e16d42fa8f031d061b0c2258411032a13a40af8ef117c9112e96e8c90875b22247744365802e3fdc09886750cd219fc0508533170629241d781bb08e200d20cacbfb030104c6035806709cd005e7fb8017029a124c27383ff06c9005e7fb8683167e3a8c007844b07fe3dfc2738017057e49e489683030759005e0078ff71d46112c2ea825f0436087c12c8b3f002e3dfc62c8f1d1da60ffc27381490262019c210844727b60d5436986750cd21a0c33f822908e249840af80352866495444683cb07322fac0f48bd709da4f5c3078c27058611cc1d88ca517c206542c38ebd17762f3c5f4444b9fee003c7518b3f002e4f6c33a86690d0619fc11485d508364ffc1fd8b931da616ec2738ba5057e087c10d8067176611c4930803510f60ebc1cc816924aa15dc0f48bdb0dc62f8c6578be10072112c45e46e397662e9462e8be3195e17ec01c86e2802f17d415f8c54801f3fdc3be800f0d0619fc00b82510c4e0c143ab86250c3232fa00bc00f0eae16d430f86d10d063fdc59f8ea306aa001401e85350a6e4fdc9ff86250a6616c430c822909a6107c20d84ed088e0ffc7bf8cb909ce50cc09881490f0205f48659261001247fc90982651fae170435087d70fc23a6436c888f23ae0fa445e8ac31d7a1b7c29585031622005c583488fa0c233523bec14d21dd0ea607a8c8107262ea212bc159111a095c1a6839d859a0c1212bc159111a06e41a6400f9fee3a8c33f86690cea11c400782510486095c2dd86c70be63dfc11f862b07520cdc46685f5268508fe0ee84e9192107761fd839b21f9003e68b8ff710d23a8c33a866908e22cfc36986830cfe08a415f85d5001e17cc92c8f1d01260d545c99261047e16ec5d294330886292410d8057088e46ac01a841f073a0f2c0ee84ed27ae32fc0f48bd7058611cc1d8832d194a1d4c0ca87a70efa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31246e88db10f9e03440b083e90e2231040378b5f05ae354c0f683091ae5004e205840516c6138433082f309c6129406b840d002631d468d87cf02c21c3437687288027035c09a804b081a101461381f710be0bf46188d0d07d21b9c37086df0e5a1bb43b2870b023e00340098015013608dc1d38229054633442c18eeb03aa334a17ec13500961f3c0b0871105fa319a42fc1f701ae04d4025840d080a217c6188d0d07d22fb242fc1f701ae04d43e78b5f0e1a0fa43768c670e530abc04e4473987234ac1798c4307260aac15783911a5e1ed469f867d19120cd40be847283df069456181ef02de1e8a0f7ce650cc20694179887b00722b0c09a804b094a1f3c388870b03de1ca46e18dd101b20fb436f806f03da07e46a98d731b220bc412891a28e5307bc0d28ac3094a399433082f310f61f3c3858715026a2ecc5d381971b8614843d141ef834a2b0c2528e650cc20bcc43d87cf0e1a1bb43888039026a035c3948ac30096217c72a8411082a2d8c72083ab03ea07bc6fb8d6705e209448ca485f83ee3d641f4841115591ca643d888f0e3f0abc38f45b38e2a1c5c38586ed24f6047a179c2f3238506960d286751cca1ab43308465228e217c4df86c320fa11c468b834d20da06dc16681cf02be222422685b3207a330c20892151f4a1ca22d9c4df0cc22e3c0bd824308ce16ca5c5cfa5087d11ce23893f4834b399420686750cc2102c20284650aaa41f423881a5266a057c2db847310be332c29f8cdf039d217e80e8e648e7b0b0c1d88761065911ce3568b8f203906963308e6508ca26e433a847120fa451c202840b081a055c239885f035a22240d2819f04ba1cf2239ce6509be055c3308465137219d4238907d081610142aa9147081a111c4318c1d19be11cc7d28729059a259e4b3873c88e71ab40ab82c308ca13b41aa901d171e21ac1c08211059e11cc5c5901f198d2e2e161847318ee170435087d71d320ccc0c8895088e70b0c2398b8b0b82331a239c2c318ee17043188f4f08e60ec263bc2c3173211cc638c3b1164a26725ccc191126d2e2e57085bf198d030e0618d488ffb19949da4551819a1ff2244d05d0aa1077624481dc83fb07f479849f3827227ca528c5c5173128461648a50819f033c5084a6d82722e2a310c20514d9122e310848a98d7177c97546e5826e1b92021c3ff00851a8e31986a29137199c44d4c61921623ec480850511f624244808c9911ed31764a8895509de257262dc16f02e6321a62cc67d051d2eae232862b08e22eaa61ecc3d069d313e6478da6851f138c9ea420fa4ba090c92d4089811203745d0921524ba3b14147820e988f04cc5af4467a5be46ac23384d0873719841cd83050c52438c4444bb9866a095a391cdcf0e462ee2187cda91a560c3c6c84b0f85c22c3c6d44c419a56238c6704c1d81c23dfa604c3f507a52ed619b81510c552e3e62d85d5002d2cbe3448f610c820d32556ce41165e36c21d4c6eb0751232e29388ca8e0b1c1438e49ed9b8610a46dd47a39ca6448c6e744a18f461512230c057006a11841cc84a093d319248a4441384a23b1403b81c48523437491b908524b90a261d0800505220a24209481f9e323c7c23a460f8a6e14d42da93f885ff0aac15789ec85730ae415b808082370bfc08d8ee88aa31c1c0f182cd0601028610180a0882f452c30141cb8b7e170c48d40a18142072a022c0e12031003e022800f1fe216d432e881f008a05347a890ee808b0114007860f20e5030e0b9816f1911011600785511ff201140718ff7167e0afa022c00f1dce154432e80c31fe216d48398045082e10345568b8f13d12ab633c8471119a0cec274866c93d315440228417081a003c81d8ee704a6197406185470016271220bc00f1dce1544604800f1fe216bc2da85510cba41cc02284171fee4ad475192df0ae62ed46738335183a4aa22a3c547155a27a212bc34f069a09441824045801e32f42a8865d04ae038c15f91151fde011431f8b3e970f2e1c7124257801e15447738c0904ad2e4e128830510d52e1e0b18d0084af15440078ee71fe216d42d7903b04a619745c384030cf2095c2088ff727ae18a41cf8131167e3a8c44c85990ae606ec2ae4257801e3fc42a88b870d0a16dc2d792e10d623fdc95a8ea30262440412b9284970f003c7db865d001e41cc1bf8ff10b6a15440458c411fee2cfc2748b87172619f47f34c41801e3fc432e92e107f63fdc273814f1eae1a225c9cb93069930ee0688098985f3a4c63840919d2e02425f4c3351fcd28367bc8eca84af095c0ac834e908f2ea43fa45518aa2053c0078ff11fee3b9c9528c2e8aa3003c7738ff7108e3fc45f4864105fe1974344903b0806081c2cc8551185d192e320868506460bc40ee864a873706dc1cd8a0c908f31040078c3b1fe241cc5f48847002d31060078c3b20e60dfc7db834e9877003c7738ff11fee19745f48c2f07f616dc2d7903b1ff230ec6204c43987205846644c418c82097417881bf038216643444c3f8b822a748374be9801e3b9c5f48ff71fe230bc1fd8ff918773fbc2734a0da5be44045064c3782fa031a5f4c00f1fe22fa47fb8ee7185e0fec273814f1fcd30be2d78beb083530762a88fde97d73a8c7bf4be9801e41cc19a8fb706992f866178be102de30da5f0c17302de058c63b4bdb87d2) (ReplayFast.packedGroup 6 0x5b600a801309da055c0ac8f9d0efa0d341a7824d08360fec0b693331f4a4b3c0c0854702920ae40d680e9154a2a8c57f8a7081d303a45a141ad92d624a44b6894f0b8219120b6c77d002645440d283850cca26fc325839a81d31484061cd1902c231ca046ce2b18f610b421481611071005600983ff237200542e8808d0872338c5ff408d80260ffc8dc80c3002a17440b680e7035a220443782031e2207a4356866109be119c20f824b011a10d407441e98c7607ba0d6c06900ae3a7c15f41a584ee0a0c2dd416d9cc242147f74015835a004c1ff91b9034a4a1c36a80c3002a014421b940f03dd00561ff91b9250e1b540b681e9002a111c14f8e6509da03fc7eb41ef8cc2138c02141e9879e17bc22241ad80260ffc8dc81a50186060421c80bd0359069600983ff2372069436a86c501260aec841834e834b004c1ff91b9034a3ea419a9347002d06b667182ba834b004c1ff91b9066a005c43581a5225a3fba0d2c6411f521984021838500ae4efa084cc5b1a8e05ac65d40ff8b822a748ae40c3a6de030a074c2bb17fe3a7a061d11f00260ffc8dc80c3250e1b5400983ff0292014c260888101ce22140ac8b2e818712fc00983ff2372022415d89ad01273ea43638ce281130a0474f40158bb617644f240139cca004c30c86270c4a16d430f91ef002a1ab436a8683011240f436190e117265192044ce65002a138c27086ad0daa004c30c85b10c3e16d431285b90a7214dc20686d113721b0c435889904ba06fc040845502123c1c03740198c3e18646368688802b3994009861f00321ea4179840d000a00f42998535094a00540048c15163a2db45a986c907d2012c09a81610dbe22f4385818b0f9d005600980190f5239942068005007a47bc252827d244e2ebc60a8b5317ee035c3648bdb0272005200cc013080647b2009c0131cca198433c80190112014c25d84bf012641f4208936f073e02ca049c0130d0a19fc00c808902f60b8404940b3869a451c16688988127399400c8089002619fc0bc84bf244e05a404e8722811339940448411081a004c34290e1003205a433c867f09c6198420184a5018606042328e91228e07a443580930452028c16b8201173e2e945e380e901fe0aac05940ff9b62354c6b983e510c902ce8038c9f044e10b43b880b281d333246978d411a3a34841f28c4c8187004c34280190cfe05f4170830e8113399404484050026006433c867f0cc2100c0618c1d10c6115c0c0806508ca3a440ab9147002e21ac82a82cf0b31030e202840b0cf21984232815302ae451c26880b5886a281c0d6408980261a1473290e10cfe022404e82270726027e0b08c50813b2eec67040898032004c3428e6521c219fc5d98ba502d212940448d2b1b8631246e785b3013902265d98ba502d21294170817d0112401c5cb809d8a42065a049c20704a203fa044c7150e2e1c2c3768089048216cc644408998621f3c61c4019802619e433084031cca022400c840b013e166404d80930ad2027204fce650cc2004c33c80190816218c04d8093086a027688f89d28033004c33c84e30cc2100c00c80130cf20a3c00986610cf22eac33084df002619e42c980890806027c04d8467005a44a4221809c813f19840098679011e026a00cc09b01160062044c661002619e404485970806138c2e68e65082215741289467013e026a044c0130cf20a3c00986790806163c0448661013600b404ec3d300dd006604d808f0031026e238815f066e451a044c0130b2e19fc27184030112007422a808101863272044c0130b2e19e4271866108062284238806501d202d40af83370e6101be23284d080b31f3c37e8710802b013c37080630eca1ddc04d40139cca00542068013097e19840d282f3094a102c202805902d202240f78237013a373c0b98175192e01bc6d4423782d2397c0b98175198201bc71a409d97b602720f7cc5917ad02760fb80d7009e309c94186df0dc21bbc3b787650136319c38f8d0c811305a4722817302ea32cc716806f983a038421c809080b313847328015081a19840d282f3080a309c00984bf09c601646708c491b7636c45f3813902c203440278723183a007421081e50a91016633082f3080a12fc271805918ea346c7238e410272058402783dd00de079415382ad003a1ed4660406f81ae2fb202cc0d7081610145b1866105e6309c25f84a517b607dc03780590112013c36f86e10ede1d9404d8c6702c2343204dc3971ca20f12044cd0f02c231a2037c0f7097619840378bd680b307dc06b805925061bbc1c982af07220274628807118c9016607b84bf0976198402c806f8cfa21b483e82e524ee259c16a40598726379a00ac01309c600540b48f06802b069400984bf1cca198417984e309c212945de887b027200e43d1801508222ab40378dc313da37446dd80d90a42016497b406f8f46035c0378e551c8e1484214879e80df2ef40fb85fb1c86013c2a483970dbe1b8421085470ede1d940448ba1078a0b4c10281ff11ad00565de887b0272223c5d98ba700de00546e189ed0a421c12037ce551c8e1484248401583ee17ec721804f17d9004e0d286611cca07bc00981690186102c60e8439011e496c15a833909a2186c99a401383de39940d2840b080a2d8c270840d0cc20bcc27184a508e6004c09a804b19c2)) (q (ReplayFast.packedGroup 6 0x12e603e8eae89234b34457820b0d190ea643e847e827b0ea46e5410b8cf6042a083c13d020d11ce3358677028e4a5a233d43b1b4511566fe838f1ba90c36042830c886b32b40b58d3c879f041452c4247848e33ea1e4ca83272e28da1e2caeb15ce089c2c18ae0848f509423c847b19e9028612380a0875314946e3439b9b96147c6e242f38ba21072167c5f725d1034e069940c848b471412242b5856a0b3a122d28b04890b861638612851f0ba463742458daa0a3c12281591fae283c8e98e2502b20b84480850f1c4d0b860c184f51fee2732122c28f0daa0b841cd8e2505e63894710824512aa0e9627a839f9fee29da122ce2506ba3fdc122897d09ea2aba122ce031c4e05ec122439b95a22a245778aeb0723194c1ae83898bb60ce69a68f16861339e43a142e1851e1b547eb8e25141e0c244de89d912020d7470182e1071244b497889a88613283c1b483871c050af62e085db0e990a3e36a828f05790c1e318897085fb17243a642f39fee2b22170c8bf0e9d08061928200859f0b3c28f85211c910ad628d82b485ab092c70e851f1c450b4e10d8034859f393c2948e56857b396428f8e5c8497146c125428f8a360a3a15ac5250a4e392a0dcc1b9060d0ace7f7900e851f149472d424b8a4a387a122c4ab1a7508ee0028bdf108a2de2113cae7036a28f20f7c0e108ad06de543835d15d906c65778a5115c5026e00283e907ba2fd2049c0930c4a13ac27d80930a6614d426f8013013606c455b88c715d62b9456f82b30c6217140c28f3d02a2276204dc0930a7214dc26f8013013606c44ec8ab715d62a1c1ad8631002a0b2481541b1812614dc29c809b002647ca04dc9e31131024e9b7809b0126004ca24409b8126026c27184df09c2004c4f1829f156e2bac0ac8a87002a0d3c126823b057228ec0d885bb04e24d8a0d8c21706b22bb42f487e5212103a63aa86fe81671b4c79c40938126004c0ac91f2812703a48c580e90136137c33084e101660d341a78641051e092c12284650d9a1344671867f036246ac6668093250d04be51692a3157903a69b784df002604bc074818b139d03a6009812f036e18c4074939b288d06de0c589e6825f004c26f812f01d1026e15a81ef2316089c00988c709be2adc54381ef0cc22bac318846501364c841a68a3b0c8206dc1ac8217228e055c161801511124e4c8ce85c515bd089e11382b583de0ace330846526c219d465c42ad86fe4cca113c66103de089c31d93fd0da61384009846520760ab43fe8d2d0ed10ab6369933327fa198431d903b228e11940bd84d107a6302c0c883a4844f026c059c1ef09be19840099321044e2b144558a7b145a11941a681b70c8202cc951919d1579089e3308013069a19048a38227032226820e7c965153e194458a409b8cc211941a6834f0c8206dc0e7809a854f18cc52a427d866a060213bc6950ca2406c7b2423795124e5c51e4227a1a21f5c74c81910e790806191808083df4dbc26f801301d204bca2041e9a3e62ada097c4650cc2278c0ac815302ae0d341a78641036e451c16182cd111246740f4812f158a29ec1978abc83d32a1c57581ad865e2b7a097d43d06ba0cb43aa87e30fe2434479d8e95272e434ca09889a81d3004c46e401980564e0200ac4ef025d004e00a80130032037e00283a11f3a519200cd36f00260ffc00a861f0c4a46e400c89b9250e189c26f84e310de21ac3be88108033004c00a80db000a0e849b5861f0b6200643ab88af1ec21ab47ce841e8033036c00283a10daa234406d85330a6a186400c81ef00ae2afc46a409f813e33c200ace65002a1ab43578e9080e72d1c538406f8482439c42e401589be03a4037801301be005479085f7087a338c25c807281d301bc0d692870daa004c06f8015108210fc25c84bd079e01cc126824b260a0ea420d84ed21c239b48a3907d069a07a407489cd13ba276c4e1869a835b037c0378015002606b436a86c7044e08020d6c0df0359089e3cd828124bd037e03780150026089c5c58bc301be02f415f82bb0412082c0bc8236844f004c113921f0416082403780bd057605fc11b80930da908de33086890566503a113c86b066a19040378015087e0f2425e80570165080636a86c7088506b619a8ed91eaa0e1a037c4df00dd05b60ac834c811b15e43b4406f802a004c046846500e60934122824b00de19d436a867f0aae199465c8d2d25be106a037c08d00de199499983350d9901be04680131ec61194039816d19c62104037407386a650fc1a7406f9cca13b404680131ec63e7400a912907f606b42f8856b0a8e20bc33084e3057201bc0398352835b1df404680131ec63e7400a84d31fde30b415d85f90cce306c23391ab00e6151c63080e9138905b619a8389002e0a0c769408d802602340b6828502b206b20b6c0df2681023600a801302da1b5499082bb0496023437582bd18790236009816d0daa4c8415d824b0476093433a867f185a429c4348665002a0a7c26984ed08ca054c0ac9147171e338c20d834d05860ac45e28fa50bae0e8408c81e9032202341008a9514e228942e0863106d63eb2046c227011a09dc11b8f230df218c4559427786be28e211bca3d15120e3c45d42278b1603fc9a94201944e29d41388aa883d31cf43aa87e322ba31c449b416d82da39920d6ced3069d) (ReplayFast.packedGroup 6 0x1a2a113c3450c8245f20dbce211a7612ac71340b782b206dc54580b71fee29dc54385db0c7629fc22d86530186089c4fc82af0b860d8c9608477103e1fb43f5831b0b021cec3d387870d1a180c32f844712b241ac50e8f4d076e29c443983bf062212da113c0b7221606dc5438a8b1fee29dc52692c111be42c20dbc1b715a63fdc55d845b016e030c57685d109f6089c5058215055e170c1ab843b1f82090c0d487530ea21ccc3c18235012a05940b082f3083e111c1d0859b090a160431a8f1115c5090e3de8e790ebd089e27d8ad308b618ec0c28697221e298c1638639044e090c51f90d3225a2ba455285310cae1ba43e2873f0f62212498687da84870b1c34b919324ae090c18d87510b7e17e4571869b15d1089e34b864f06ae089a121d193261a50a20dbc0b704860a1456785db036e13ec869910f0a8e2a1452c428584863fdc05b85d109f60a9c1c888c7050a4e1c2bc93e911190a9e1ae87571da6175c27d910f225a434c3298f170fda1fac3f487b10f0e0a9c22d826314be297452983bf0bc6142c3ea84b70b560c444988102854f2adc54a8a55156a494c3ea828f8b5624c2131c45b0b15090e12182630ade28c2131c6530486270c19c42378be2098a113c2c90c7242c4754873e83b3187c24c41b1942e206c52e40b7818602dc1538ad303622a2c5768ae905923fdc11341b195de2bb4545818506aa1b54164865b0cbe0e245318641046e1a2c3438ae30b0214bc31781b103b216741d08abb08b20a3c24f438985921704319902c854f02dc1aa82a7150e29fc54485db0ca63c5c3f486d7074a4572153c0b7054e2bac1aa8ad10ca60e22153c0b706aa0e7c1538e951e761fa473c86d70fcd0a9e1cf8acf018620dc19782a6873f02dc1aa85c1232e1fa473c85db0caa460c306832c854f297c56f82378c82197c2c786d50d0d089e5778abb15924c3c3ee823e816f02dc06186d5044e2b4c5458aef06ae380c7198e31069e0d3425484a71c5a1674766862f151d089e36a83631c062f74719834f069a08dc113856d0bee02f46719088846f195411b85db0b82465c8c187e90c6239e436b87e7073d08de7fb841c844f0f14957822683b31a4c318845b20c64c220dbd385140506b631882a6816f030c29a865f0daa06dc0ec857f0be208dc32086870b0216442c78201016e0f241e18aed035a2a1a1e4cad115de2a2457083630592380c1728c6f0bfa2ae21e1c3c315a62a2c57183570c5e38cc71884a70b390f0e2e086550bb60f243178a8306ba0f0c40f891b053e422211bc0c3069a380c710823723ca29f4680810508f60f3c5308a4d286a298a11bc4f70489076636a81b71386380c1a7834d05e2306c11b41b78daa197c061868b0c8218fc1a68e03036e270c0ec836315dd17f631a942c83b3030c34d85b303b22b4c5458abb15922b8c22d865b0592215a2d9c6310c5e2aca0ecc5db0caa170432f857f20de0f248bf87df0b0216cc3d3903503b20f2c44c43c98bb619542e0906f22fe16cc3ef87a70bfa111c7a64237938608dc1e48a8b15da2b8c2e0862f05923d3c10b8a3e8793195412183c90b8a19ea34dc65f0c7a45a233dc62f230519e65e186ce8cdb0d7c50e459795ce09c451e458b8c720b822a9c2c30655151e329865115990a169c28a088487176c852423f8b821a92107c3470d6907761ae91df0d7d073e62f81651c49068e3aa87e322b9030e061800f0cba2b3c91681a31fee003c4c68aeb156e13d451d8159150e0d6428c41a38cba48b451d86d322c641cc81d8aa106fe2b943d68a86832b2d3c0b08b1883032c246eb40c3818605642bc81951fee3a8c59f82bf058206047518b3f05820afc8698ed3225a094c2eb828517d6151c54a8aa51546073c53841958af2030c36a8e631d462cfc15f82c10303174c0d282790329030e7fb877d018606044c8897d131a194c30985db06ba2a1478c89430fd239e43af8919211e0d24341811a8303030c7db857902ae0564061863b1fee1df475181310cfe13ec446917d0ba213ac0c083ff17d6139c9f481490b2e05f410789c3185506062a783fb03b9030e7fb80c3132225f44b8898f131a176c32985c10c62505c30940c38daa3fdc3be8b3f1d4606047138c131b9e346406180d702c604e42b98ff5048639741148d65224e13a4206841102b2394c71f834d07ca0b5c432841d1b061e8c77a81a30cd906067fb8ea30efa1b54098815903022e1c61784eb069e0d347fa861b0c52095c342820107fe08fa0c0cff70daa15e40ab8b3f026213a40c0817d161e053c33886850cfa139c3158fdb11123f620c0c4ed1fee05642bc86d50b16154c0a4814f03023f9c1a7912d0709154e59f85528b17162c2b683b7262e45720e7c35d039d199e2e986b08c97263c4c8897d0ca605644aa914d0d3d184e0ac89548b2f0e140c04579830a225443f45539d46139c11593e4846f08dc577441d95d62adc27a8578876f29fc2cb8a8a83bb13a423581dd076e3fd42a9841c8bf314c43e487390ca22b4a2e6c5b503be11121e7c3cf155d16ce9cd8a7f0b2f142c538458b95da26345678aeb15422adc59c8f268af32bb45678aeb156e50d45434519959e2bac5438e75156d0e6e6eb83931b3d04f61cd85190279126630c86270c4a12622b4c1f503ee37622aec2050385155e6108d17222d))) (q (q (ReplayFast.packedGroup 6 0x4b9c345447d8046019c088441591a2513448d439d83b243ba1c6c135027e2d6a0edc707073a076a135c9a71355058623e884482a7315412c8f0f038d0496422823b17e9048e1ee83e717dd048607888cc820b004c00740a18242164204fc123014215e40828093170e048c04f814f201e15e40828123012602842a685790246024c4f1887f013e19f433091470d0a028420684150822155493b8e1b1b46357c7148e0b0b2617ec2a08ade824715e4330809f0142048c31d8687041a0e34862412382b202842bc81050b5a15e4091866102f24312091c5790142027c28a8e6526de1034208868f09da162c252851902460e340ac900f119209ac0f2834d173e23640a98161024a38822d6c34d0a99165e19a834a813f027c0508fb6813f05b42d691af0b2e02840bd809f071e380a2d6c0a10af2155c28a8ba50b2e02842bc84a502d2027c2a690ff170e153469d8d011abe1034208804b0f9e07c470d8e0b0e220eae06c83aa813f027c7ce8dda82cf389462f81671a01165e050859710d62c3a2cbc0a11fcd1656206854c8b27389c2908e1a8ad707840f1807b16e1058e67081631b99155e0498f968a33198427484ca8a2b15e4082c661235e2d2c082426790fe4fa4451412184ce0482134cd791b2609a465042a39c2a147c15140a18af202849b786d488ab00d4234940287fb185c30d84ca87e7012c372438d82460c9a16ec0e1086e4a32135c5c710f9070e1fe931907ce38ea0d8c3eb089e3e1c1f94125824a0ff41f38e04831b138c270808083030d8c32a8f9522f104960b0818102a604920c0c3eb07ca381a0b0c04d0092322a0a9c141027233e2092c3fd18c6387c2168ca6824309ac645411599f2058462b40a18af2028405ace65250e05f42f9844302f626d4222815702a626fc43f86750816101405a8b2681431b4c08b8593014215e49908595137e21fc0ac815302f60ac433286d10b5e0d342328105022a138433a867f02422c9c605927f21fa43cc1c781911aae296a08ac6650da216bc1a6846509da4c6c0c6856b05ba2d8c33b8121024a0604612840d0aae045459941819426064453088e91499049650c8a6b149e4a8c5324121832206c2050c6d30141045e7328578822b0e343c04105822e045485b8120814315e473285790cca164c2cb817b0da216d40bc8123024a482435b84a502d213a40ac834d0142222c34184e10cea19fc6058b2724fe060487e86e3081a30d43b385210e8a14543cc877518a502860ac84e90af2199436885af0562482499086b7094a05a4263856b038610340c68b6305ba041433b80a1030230d44f985210a2a1e5c3c7845507e70fac26d418d8ce60fdc6074105973e482416e8677183e309422a8191031a18141f58039020a227c7c442dd98161a342e383d2838715ac2da8b592252155c43183f30f02315419383d32652146401981c30a3e0b722cbc5791cca165633284e902b2054c4da84d107ea19d433f8c0b182e0f4a2c9c579169646bc2c9817b0561164e927856b0fe50b7667c82dd1ab5127622f849c895b387c2568d388b234684646445381c6114c893458b80ee2c4a2bfc14f09cd15e60c880b68adf195c472456d86964a2a1b9c44915b50a8e2948e1681d30dcc07493b281ff0a8c07f45478bba3c321d9c63d0b2a0eca254c4a9096234da28cd16d1895142e19a8c2a896f0d9c9978ef71f650be629882c503a60c741af82f8894f0d7c2f2906a84c7194c1ae939d04c61fa224fc35d15f9126630180951ff91076320841c890f3fbc44041d783ae164c9654485842e0d6424344278c6240b220ec2010d15051e0a3913286330b248308f8b06310d4612e8350879f13b435083c98fae3a6483043c59c22383c2558d3287870d743d3873b042e0aac98f85ad084e09ca1cfc1c118350e26318862f14f102de05b80c30712184c8b1898d073e262ca228381164a24ba1cfc5f30cc64c9c1cf892e871305641c443b78da641ca1c4c0c30712255405b865d018625944be898b245a1eb44974389818626344aa80b70bda198c1c48381125e0e7c81d86d3016d0e7e1b5898e87130ac405b436b86b223c2061c0b72316030a19cc7bf25b50c1e21386008187056406141ad863a4012061c0b7018606b47fb8641162e0c1c5448aeb147a0ce415585bf0b2e419c5704307962e0e245438a3b06d60c1a1c4cb170cba0e241db839f24b20d541e18fcb0eaa1f8c98483a5964a2ad21c4ca77143a19b431884f50bbe0aac8378f230fc6160436d8388873f2c5c1d28355076e0e7c1e1ca3126f228a21dbc5c120ce16cc34e87d71d323f2c5188eab14510e96158839f1462288c514439f9f961d543f19309155e2a543d68ab4812f025c6354389a6160e5219cca890cba2c5c51e82ab06b2085c7e585970ea617b463541ad816e3fdc0d64307956e13d428c41ad835a2a245308ab9020a18e458b8a3d063a344a0d6c1ad150e293453b85c1058a13d408282a7863a1a8a0d6c1ad054e29647558a54854f2c5c1538acf14762adc1b59378836306c452642a786ae0e2205bc159016e0c1c4aa80b7132225f419c82a6872317bc96543398ca626341ae8f190fd239e4885875f12310c1e05b8955128626444c685db12fa0bce3298a84854f056405b8955131a02dc4c7899112fa194c2ed85c10c960c1ca0b42858c46) (ReplayFast.packedGroup 6 0x14cc30c820505e22f92086c00518062d348958b66815300244dd80590a6614d429c84a31f3a094496a91f70452077c26e8123021a0484054823b12ea16144b940a980b2001401e85330dea1b8443380a9132e13bc5be4121981a1494603410d937614cc4b8898912fa219c4e0408980b204c434080890d5a0482045c0050a662c345ba8b5517a50226098800901921034223923b1376016430f86190116043407382090daa124415f923d1f9e0c9414f84ed0c3e16d458b8c230da23c1c0448523031e25f2086d23b01920024098808b081a16e42d8825f0d0205ac02c810d179a147c5e8410d937614cc4b8898910ce2f4a045c681081a016430f85b50a6a14e430c813b01ce08249b586d509220afc04586d104520a0416b807104f6485c8fb8fb903be048c75e810c8277103430f86250b7216c430c813b05e2097436186d4826304c4064410d800a0e845828b7f16022c440868b1a831f14cc29a8fd723e6170424986030f7a1b5c822935912e504ee2dc85b1240e04ea096c005007a13740918b9108f23e22064cc05031e016440a805b025a03ac064418f9376016400283a10a6614e44b8898900b6094443388170d022bd4603416b800a0e842d88539040a40c2098c61f0a6614d430c82910d0d048e0918004824b00141d0836482432f345e9884d168103ee004800507422f4c5a08b7516ba091c0f9883c819301640028bcd1f3e2d02046c14113f5022e2da85b9069a21ac421883280b3032400283a10b62023402c90e1083d016604680c923920164266877c80b30324046814d00b20ffc273846f0a6a14dc9fb8009239201540238005011643fc06d84d718fa030c0c781248117023407d8059011603942dc8ebb243248ca07dc0050192024c046814d00b20ffc273848f01f60e842d8841e81f70324046809323362be41a185790241023602c8625011a486c20684ea811b016404691d901f61d5c96a40fb819201641ff8093011a21d42bf862723b204c44198256811b0324049805907fe16d4046819501f61ab47f8816b0b623bf4098887e82d706143ab85b50c4e14cc2d885350a7214dc45f8efd0d2204c459f857f110e071425a40fb8192024c07d887f09ee04c207dc0c901f6024c36a800f28810546419834c81f702340ca80590b6a3fc40c280c9012603ec061887f0a02141402885cd112503ee2da8ff1030a14d429b80c901264fdc1ff861f0c4e186445f844500a201140708833069a0804344830501b622c2046c40d00b301640648005074243841b2405982a2032430f85b50c4a189c29a85390a6e016404f80fb012626e4270921b1dd2080425191a701ba110c04640fb800a0e842d8841b00b2027c06486270a6614e404580fb00b214d429b80c927ee027c0a8861f0c4e14e430c86890646469c55f8e9507a21e9487f8ec081f71a0c774841306090166064861f0c4a16e429a853700b2024c27084e32436128c26883d311b648dc06e925d17420adc9428205246501660a880c90c3e16d431385350a6e4fdc3078059243647640ca905f117e06147f886d10d061ab44358017060a0c0c0df90cb241e2a9c1c9899880b3032430785350a6e4fdc0a880050c3e16d42dc86270b6243740e18683094600241c68059030a1b4c3688bb901f601dc0f28b3f176215cc2378ee5108a2e341888b6081f7189c77485330a72071c07d4059801200141d092250a5a14cc29a88bf169e2ff45df8bf318222cc45b4842b02d6016425789c713920c2c29e8276838703242da8ff1038606120a8c0c90d0a100c33f8151029a081c88284e6840f341c28a41518192189c299853502a2032433f85b51fe20614103921b032a024c30788be840f032433f85b51fe2061420186850c3e189431386190386024c4dc84e31dd222d40458b350a81070e30788bf1825054604f8af11f7d03260e180050742187c2da85b90c4e16c429a85390a6e18641a080f101921a2c429805b10c2100406d806900f6218c103841f04ba00d476d8691060247dc85c81510a7d03260e182970a6a14e490c92e724d611bc5e691a7242e0e8c0648fb9049e014c43f90b8849f00141f3861f0c4a132c004824f03be148a064c3a30a6a070c76b83230a6603221d1c1c3052e14d429c91a7242e00141a0926b179a0f9c90c92e708de00f46028bad11b60e8c7dc81411f110e8e30f85b50c4a1a04a0f8ff1098e061406188bf17a10d060e1861f0c4a47242518057137211f429181d911661034602427f840e0c0476d424f800a00f40a090a283871894275861f0c32070c90d827f06821ab41a8868d0746093c8fb887f20290e8e0e1921b0682187c30c827f0d5a0d44346831b0b6a18942dc85330b62077c36a86d10d860d54038886b0a460bc412e829f03222b2c7e48ad086a316e431385b101b621848ee8af1040e20cc1a843418a66187c30c86870a6a1a2c13f82919f22404213fc05b0387187c31285350a6e10342518c05099629b4061827f255a0f647f0842111b60a4491b86d524b20a2c26b81c284ff189430f84a3099630144dd80050b6a14cc21e852321ba2b2c4598aaf15320e8c096834101d62cac5988b29164209fc59640a98e421d9405441c38b22002400283a1244a00f46318bf9218e070a2c8c04d00962d5a128c2510c4115062dc8f991d75145630f86190efa)) (q (ReplayFast.packedGroup 6 0x42821b2c6610c7e117409e405b925e016c49b83650fae45121b2c927068224e41ae892f1cd23a6479d8fe912661404282892d1c1224a202dc927068224e41ae892f0c76016c3f48e791f8224341a890a912490d461a4917c86830d041a8892d124e13f436989370b3a116c7fb892a86a3249c1ab836526660b2427e835086cb249c16484fd06aa0d041a8c9350da624dc2e0902c8683459c497430d8e0e299a169c21f05a504de09b80ed0f9e11ec926430b888610fc2f793f683ff07fc968430386ae39d217dc35712bd0bde318862f157903fe2ef80fe85df1984234820685cf0f1425484ac856f1984320868b05ca0932002c00508a5051e0028146852f00142394291800a0bba142c00527d106e600281b884ff00148cc41a5800a069213dc005252d0246002809084f3001499a4277800a3a5a12fc005164d08e6002823884bb00142454257800a0fe2128c0051049093e002883e849b00148a34249800a4f5211fc00527ad08ee0028d16845f0014896422d800a413a104c00505ed081e00288588407001492d41e7800a11c20efc00505cd0766002927483af001477741cb800a46a20e3c0052359070e0029098832b0014897418f800a44e20c2c005224d05ae0028c6e81e700140794161800a3c720a8c0051da9053600285ba827b0014315413b8cc21072098c6b91eca194c4c0412d800a1b1460c410f821e2cca092cfd12139042e002814b2046042a091c00504f1048665b817302de3212087c17516b104361c8898081f7001412681a481f30ac4943824881d30d7447c40e38c624d2206fc61d0509036e2f480e8819717a425b40c989a604f2054c35f20d5029607c8850813713d411f408d81960c32021c5df0085022e2f881d6811300f42a44049809208ba02dd4270eb5016616588a6808f0504409404386b23bea004c0e707fe2212002c059000a00f431385330a720224021808d0192022c33f80a900d6014c023805500ae01940338009071a03ec04d80a5060242ec964822900b63dfc75e84210a922c4202dc08d0192189c02180a5060214cc29c90bb00b50296021808d01920224045867f015245ac02a80530c4e14cc1818305245621e40528bd2815302340648627008602a4180808901b60534101886f0b62037c393808b00b214d429b829721de236c26f84e507a61b540078983133625a41df8bc88153022406d814d011a038c43781e5011a435c044808b0cfe032485b91af071a02a2071c08d01be022406d814d000a0e84087805b0052038c2a740df8112036c064808d0086037a07dc0fb03f207b45c240fb978207ac5ca40df829a189c299853923860c0485d820310de016a06dc0c9011a010c181922b0c4e0c1443f87f68193010c044868317a902a600480050a6a14dc23784df108a4fdc5fa91ff04750236021808901161a0c919408b97aa010e8e2808921c213b4044861f0c32010c04584470126023406d86890d5a1b5406480a8811b023435680890116024c22384ed01524074064c059001e20844c689830a0621fc48340a989a6016429980a9030a003c4c68995134214ac3ec8fd2815314cc05485351eca264c4c58981133a14ac329862f0f3902a63f487ef0dae1b642958614811b010c8e6408b811a022430f861900861a2404986ad09da0164299808b035202a40078821131a26544d092b710fe213a045c0430c4e0c142da808d0112187c30c868901261ab402c80a9001e1b444c6808b069902a630f86190086023480e8688811b037c02188b90111010e04480590c3e14cc29a85370c321a0c0a78685024202341ff8c6d01263ee49fb809b0152010c029881d103220540048f7703ce062c0c98b5f16a102a6206868502421a0c2dc85b104ba00141d0853308290236044868502421a0c02c8005074214cc2d8808d132a1ea47ce841a811b00147dd8b8081170dfc8f940898112214c04580a90192218404640c98c4e01ec13f40a9811602244298005074216c405481d921de11f403d91c910c2106a054c5b50112214c04680db011616e430c861f0d1610342d882fb04ba1ab436a801727b50236054808b8112214c00283a10b72189c2d880c901163ba459a808d1f1e218406d8077250a107a046c0890116214c3138ee9166a48ac2c080590b7216c4046844701b6103412d89bb000a0e842998535128a251c49f8949121e18d44678b7f0396176411684a0811b3014064408b8192022404688530c32187c3458005074216c407d8f8f10c2079420f84a3001247dc0ef808b17e2300c0b08b4c81f71ab4602840d06a10326044885300b2189c0648ee9166a48ac4a140c98112214c2c086190c3e1a2c02c80c910a6160402c80050742189c2d88535024a111c4308af1083e4b544c5898d12861d5c2ec8c33131d032631385330d5a262440a898f10960542045c85301b6149450d40898112052c1ce808924d6032490c840d18f2022c3408bd4811722bc0458b9c81930224054c05900b6472460288148113022400283a10b62107c044923b019204c425191f703be048c26e80a900121a0402c8005007a0e8430f86250a6614d429c861901f608145f290bb05ae469c90986e10e0204340968525179904b602c8535025a262a07dd1f703be048c07d40a98d0200141d085b1083e4b543ab80a8824300141d0861f0c4a) (q (ReplayFast.packedGroup 6 0x5a46c8826d1b860a241028d5300760794106803f035e01dc03f807b10fa35cc02680d91eb21c6c1768dd103661044a0e42ed9b9a058c46541b39b22083401f81af040a354c01d807700fe01ec43e8d73009a09b46e180d903ca0a24370872102d206cc16b809f01ea0b6e2908dce851304d40a081391a5637249448ce084db3644106803f081208142078559081a058c6e6864d1b9e146c4c441af9ba20fb41f481af1b8500fe6c8822b007e373a115c09d24d6368a01fcd91189203441028d53007601dc03f807b10fa35cc026820d1ba207940b4826d1b9200fc1f483e31b6236ec1cc820d040a01fc016867d091a43f201fc16903ca36441068dd100ee01fc03d887d1ae601341028d5300763124068826d1b9200fc11580f50a3637340bd90e11a56311c670422b826a01c4695403f989208146a9803b00ee01fc03d887d1ae6066c10681e502d236a401f8c97045605e4695426d82820fbc28f80f4845701dc03f807b10fa35cc1898da883ab12ac6e7403f81a235cc0268dd1010a09b493386fb0e560754189855f149234ac01f8dc902824e920e5c4c1097607620d7c4091b6106660b9819682a307e44f04137845636ea072c0b71a5a0c2c94940cf8e2a1c5c38587010f9e0b6c26c402d9b9a0f440b18173120205cc0b180ad005a033c4a180b70c8212940728ce111c634ac03884bb098236a43b0813c81cb4b9c3dc86f30d0a43043268988819f02b40b18dcd02e637240678d2b1b9e12ac09b8ce11ea24b9a067cdcd1b92149401680ad02c605cc03880e51b5212944a186410ec2072c6dd83e1120237346e4852502c605cc0bc8c97019a011a016c2d7015a00b40678d2b01ee05449bb80931b45054605680cf1a563b5c6708dcd1b92149423d80e510620c1a072c0b7230d033e6d480ad1dae33840b18dcd02e603b406787cf094a0c4c2c585c71ae621f40a78dc9100a14947cf8dbb1b6239b42ba8ecc819f338409c81631b9a05cc386870b0e021c5426c88cb105a370c6e7812708123122016c2d71b9e02b40388d2b1dae33840b181730b16171c06787cf094a12ac2588dc91b76053c342867d0ce24a7c46481e724e20ea4416855b0c9a00b4019846112e5033e05680711a56338409c81631b9a1c3438587010e2a13641fc8127105a325c624828924c102b60568b0f05ae3f9c2cb866710d502b6587816302e63f9c05688f7209a19044698105120d02b65878fe7066a364409f81631b9a05cc0be817b192e34ac6e780cd07f21c5438b87010e42147467080ad207632f4078817b1a560c7c1888d730e0e15ac0f181e11aa60bb40cc81fb035e398c1148016815b1bdc6e78311070a35cc132828d10ba033c0568c491b86020c072815082c737340b181651b46312493580f108261eac58744139b46058c93584131a562bec587441382c637346d1926b0232373c28d8557016d05ce0b98d2b02de373a0b9c1691b9e05cc0ba8c971b5203dc809808f17d2057a201d0b9032a02721fcc51b0aa10f4628d8dce874b024c9f94049810a00dc024420b812619747598f61041640ec7df43a38bca074c2b243758a42389a1b8c661169608247cb43518b9240e439a8232865b19740b5833b070602dc0bd8b4a86131974369830912021b2c4aa834120762634592898a86330d645e7832a86131b4c48082ad016d0c1e1838a77061205644e6431786fa17d49ed4309830625c2183c2cf15762adc96087e91cf23f044ff837114aa1904183835115710c1e167837515750b3e18389cd06da0b2455b837114aa19041d18aaf001e196c08e82cf11a60c6c18b83090e8d0b3e3698ab9060e27341d18aaf023a196c55b800f0cba0db4164837114aa190480f832d063240b43a98751039a18bc3d3874915660c5c1fc8b73063617d455a868d074a17642c08a951e5e0b3c4ff43a3860e27341b682c9156e0cb43aa87e307461b4c8a18ab8874b2adc3aa87e3078a2acc3a987a70bba0e942c08f2f25d227fa1d2cab706e229543aa87e31fa62acc83689ff087606a487a43a38cba0c1c19486cc860f0e8c3118ab70d2e407c1d28581080627fc10a8fc1055e1d4c39d87a707a22ae436986cb1dce28a41fc8a950bbe1214559830726d1100e1b88a550dba2ae41e8c3d108032adc51483f925462aca1d2cab706e229542018ab3074a27fc36e8ab908260f121d2c40315660dc452a83a3059a188c55b86411f821d543f183c515721b4c3658b03145232a41d243a385922adc1b88a550c820e8c200865d0d1a0c6c45d922d145110062c080b7264228a455b901f25b650e43de43a3956e0dc452a864104be003a1bac32f15660dd420089cc856f024c15b437185ae0dc455d835d12e2027c20a89cc86e3107416b837107462732209c7d71d32104a1b8d01f08562ae488887d706e228a43088abb058e3a642de823b13fd10ae369835b1576105620a842b0fd1107620e89cd065245bc3a88749213a4d74557442b9cf245ba20ec2d70745106e330824c882b3cec9f88ab5152a382459d8aae86eb0dd480f86110fae1a8427687e70eaa1fc47a99136882702dc9908fcb14511006200835d06b22aec58b8a2888031004201cb1707f22ada200cabb05be2ada1fcca2920ce0e921e8d321016d0f16317906e8747027c4b8430d9dca0c321cece790dae23b4195438d8da6) (ReplayFast.packedGroup 6 0x1f1c16c810280c342a43af89430692246202ec5db08360b0c19b81dd12a901362878e6512f9011e0c180068083137c007401b9ed61a72003c04713b6006c00389a900822764480883526121f743eb87411cd242c496089b713ba19041a1865d03ce057402c4047800e26a400d83472515006e4ec801b13ba02c416f89bc803726f400389a90cba1b34369801b0fae3a647e5823b1361006e4ed89d91202026c020400793b224041578007137a085478087530eaa1ccc3f187f1258e4b044ee865d0d9a1b4c4ed816522b9001e4ec804713ba170c157800713ae195423b92a706c6006c18d89b7103e197c1a282070b02216c12e9154800f011c4ee8651000e006e4ed89d90bb624041b18b150081001e4ee86510abe276448085c3055e08a431d8477254e0d8c18d89b7103e0b2c1a289d50b020c04387885b0b96155400380f10036125c7308110808f011c4ed804d016626c2026c9d90452099415d804713b60abc369801c808f24044ec85c3055e08a4349831713620aec10985df003a19747fb83070c6242ac27a8c3f25ea0d4479187df088e02540d485810e76011c92c82b10da227144eb85af225245cc21190f3235610946db404793b219742ef83550d8e1f049c68fb280833fdc183403f816e240201bc0ef039604aa016c0931d4500760168dc3007e00740b98040805b368c01b8dc9005a0ffc023809321bd011e016803f003a05cc20580371b920ffc0238c4900ea053c5878335009a325c04781ef087209dc05f404d971201ba023c02d007e05cc00e840d1b86010616d8900807f00dc6e4801d02e6058c870809d081a06546d18dcf1b86325c2168521138a10fc4ec8013020a03944ee8335260a36a41bb89b0806f00746e78037094a12ac6958129007e02748c38da30ff22c3a01fc01d1b9e147c0b98900806f373c28f8173003a24040b98dcf0a3e00744e884d3006e34ac1b88163003a338404e8195081a325c0208dc2806f058c0b9801d080642e464b809d01ee10344668da31b860cd40398da8803b013464b803f1b860b7400e8dc900ba34ac6e784ab0a3e00dc62480d102d236ec26483e10186011a01fc01d1b920fac29480371892034402e8d2b02d2373c2558047045600fc6c8403780f600dc38987930e2200746e4805d1a5604d4025802d1b9e021c28f806109b500de0268c9701ba00746e4805d1a5600dc0b4807f00da1f3c6d4830f062603ac6708d7324da3b249428a6924b901ee02e8d2b003a07546e4401d80f63fb40268c97006e007203fc04d02fa325a03dc04d192e00dc03d8dc3003b00740a7804d192e05f4587407b80ba34ac09a804d192e00dc0b480d900f633846e7817d1b520e3c6c8814f00fe1f3c388870b0eea1c540cb809d01ba49f409b407f80ba34ac03d8ce101b2013464b817d1b520e3c6c8814f1b9e04d40b484a50962030c6dd819907ea033a03dd0e1005901760268179192d013603d804d1a5605ec233404d9b9e01ec02e802d21c2338409c804d019a00dc0b48fe7029e01fc067867d0d0a19c40cb8dd10a42370c2028db107d2311c0f981ed1aa635cc0ce91b109d2077a03fc3db07ea05dc6dd407b80ba024c02e807b17f634aa03dcdcf023202dc02e802d21c2338402680a702d2148413e8dc3081a312403d8421085e13fc2828dbb130e40ec129407ba53a023437d82290e060d2c16b851c80bb373c6e48141009a147c2a887190f1e01ec1f5805c80f701346e481410a3e154438b86ed005a03346e1840d0356312202ec4db094a02da026c16902c60134695817b1b52373c02e8dc90a3e030c25280731b8610341158b0e80e7147c0a0842d07d6136c3c5878f0f2a0a6c28b405d809a34ac6e7817b1b52014c04f864102c6029c913809d081a368c6e18521085a030c26084bb26662e2c5da8072809b027c3208163019a00fc6c8822b081a370c0268dc921c233846d182e51b9e1e84290823f1b7612f4061404d82c600fc6c8822b081a370c09a809f02d214a41f580c3094a136c3c5870b0f9e33849738725049d00fe18d8119013e058c01b8311061e35cc01f809d03b60a1c1468184807f373c0b190e11b92147c1b880c2806f01fc0268ce1007e00dc6e4814302d205ec0be8d2b1b9e00b464b84ab0a3e03340208b7b1b861c2c2068715013a065a026c0371b92079403d816900fe05ec0be8d2b1b9e00b464b84ab0a3e43bc24b80cd08de36c41f383f2806f00fc18d804d00ba05f464b80cd1b9e00dc695803f063602b48708ce102d202dc59f846f0a42370c2068c49013a0214881831d09fe238a01bc03701ee43da043c40d0822370c1d58db080930f7c024407f807e013618d8b0e806f00b40268c491b7600fc18d81e500f604fc06880371b8610146d8884508de43bc9e78b3f00bb024c7f3403781a200dc6dd804f07be01fc16d8c62809b36ec01f840d0822370c6d8813f01b20174026407f9b7601762148dce809b013c1f2803d03ca1b7c3b7884500f601fc02e8c630112501a01fc1e500f601dc03f81691b2221f4102820d1ae6354c6e8819b007e06bc1368dc3036636ec02684111b6219341cb83a70ed61d8c396876f2242498c1328421242a158a026ca491b8603646a9803b1ae601346e68163112e03d409a8141027234ac6e48ce101de021c24a864d25c2156c2bd8adc8367))))) (q (q (q (ReplayFast.packedGroup 6 0xc0408881c50e1e172c24b855482c7050c7428822829f053c0b1880700a60d540a1882300ce0194034806b02e61fec1a48801063a05dc537816482ef014c4778381103a206c02d4173829e058c40380531f821d4c3aa873b0fe205944778381103a129c02d4165904e4b04410416380a6050c411806700ca01a4035837f068e0d1441387fb10024a9c410414f80a6008c0108eb680a7014c0118021259e057a029c05302b21fd2029c06700ca0144029806900d6053c4008327063a32020a7c143044e208a0a1c14f025e209c0a187f506d2008c010805100a610d40af83351905053e0a187f5025e209c28488148287050c410812f104e4b043f486d72226200c2ed82fd065e14ec3fd88191cfe202a0a1c159100d04be41088ef103a04bc02d82ab02862c94403414380ca01a409782bf00a2014c0a1837f108d050e02880530c0e0f5c3fa412f80aa01442fa829d004600840af805100a62e8a07ec5dd275903de32c8b0a81eb1b4c078800f020a082c7f340f18cba1b4c84640dd81fa0b440af40c9a67e389a05fc2a1123d02ee155805a812b03246e2851b1b8d02368b18028805f04bc53d40298be603d47fb802902b219e41c0802f20ce02345238a9115b22b1457986970592196c22d852f0c6a1f243a88fca811b3fdc33c8381005e419c0148159011a2a0453d8a87151a196c0ad84d5219a1f743f087870db212cc05d8e8c811b3fdc33c8381005e419c014812f011a28cc9518ad4811b3fdc33c8381005e419c014845b05ee1672017c67907023fdc0148159005e291c54888eb11ce2b6457b8ac515ae116c0e985e50a620b2434b8fcb103609c43a98751063e0c8415487b10f923f542b38635077a1632017c67907020d547fb802902b200bc0468a23159e28cc9dd90d0811b2b0451692a31f96206c1388abd0ea60c7415087b114ae4dc4500402f8d262884540895914f62a1c56b815b09aa116c0e9863105f2293c32e8ee7005e1a0c7518b3f03c20afc6ba83931add00be32081d31b0203740f181e1058600bc0fd40298052023407b40298052023665e8381178500a62f98029011a025405ac2ab01e1025604a8029011a02d415d81430fae3a642f980be828714ec1e28a2a816b023401480b5028614ec3ef87d70f4e3a642f993db06aa170478085a70c06058c5a28521020a367a0a1c401026f064402d40b58be602540468029055e02d451589eb1fa61f5c74c80be816b0abc2f9808d005214ec3eb8e99016a27bc05fc1431e0102d604684ef005214ec3eb8e990be63b9c7808303042203ac05a82fe812b023401485f3012a0aac1578137029e51141aa865d15264c4c4f582c90b9e47d408c814d0422087c19980bf0eaa28543f1911282c7170420086312621053e2f9838127b504de04a829f0c9203dc1c080bd1692300479b935081ef0254014808d01ee0aac2f993db06aa016c2e083c9229d03de2f9832d27b503c62e085df06b203c204ac08d005217042f993db06aa02542ef80f181e21a7430683190656029c3a987a71e364c7a078c2170fbe1cec3d3827320ae4c7a04ac65d245a3b9c05a857900b5023601485f301ee003c04a808d001619e41aa86c50c7a03c42ef8217055606441648103133a261496c869b0cb6073418d874a82070aac058930d0e6d03c633c838101e1025607b80290d2e17cc32e93db245a0d547fb8137147a2b845688103059e0b2410b82ab0a5e16fc32d845b0c6a025209bc0290be60b240a785df05563f2c18c8753014e1e9c2218447032204dc98f414f80520b247fb85f327b60d5432e922d01ee1a5c51a8a2f1482196c22d852f0c6a1f24753875113e20ccc0a1c21101d504de2df899682571904444813c8253367c28f8d9a8233175410d814c820728f457380ad15c103de2f980f5816a3d52078cb99147903ae2ea814c81cb08540d1833281bb4b9498681d0819f3f947f185810b3e256205fc3b30c7a415410081c1075e00d444480f3060900a60468191005102ee1dc844727f502ce1a782bb091235aa058c65905563f541d187af0b460ce2014c15900522572056d2910efe215204ec65d212e003c346409598d61f12014c67907020564014893b006306b402d40298cba02b401483b1038500a6056808d012a170432e8679070205642f9805b0052254489d87df0f4e0272014c2ab0c823b9c32e8381012619fc34189cb212e256424480b3016200c401480f3075902ce1c4906d03a60aec6b540b19dce19fc84b895913961a0c04982ab0bbe170432e838106aa17cc9c78f230fbe160c39d87a7263e111c2268443014e05fc05d826f08aa222450f81bd060102b604685c10cba19e41c081590be6003c04d895122761f7c3d3805b013b19042e082ab0ef64c7c2c08447176e1a341928b45222a2dbc221409b876205aa04ac15909da3d4462e408d9dce02d405b4089844a069a043c7530fda37e2042c5db0b860abc35d89f50f76126203fc7a7263e016a03dc08f190501ce15d801c809b01347db406f8636464a030d36f016d013694586d3009a01764aa899116462632026c04d02d20d141a3894312320c244c892a71319013635686d3131a1a9c4c88007009a01744c8897d0ca6001c1b4804d281a1fa473c86950bb613ac7318459060e01844aa8345068e0cd44a1920912322f646848639055e) (ReplayFast.packedGroup 6 0x29e0d787a70f6204dc4c0814f0f9a0ee40538917036a4efc4b140a78f6226043e981cd0f4e1de409b85db045e258c22485052772166c09885a30b420a7c3f484331cf2029c149837b1e02254a0a7c981026e16042c1897f1ffe3c4496087e9075e39e40d289170376053a0dac5db08923c520d7c5d10bb617c40a6821104461f544a941a5a2c24a9c4a98941068a4aea09bc18b008104be22486510a0a44f2089c1371439042e0ae812e80ab060c02a40e981d224fa07fc1e7119903a63e8895081cb0b2c320841a8123038404840db8b8223a41ce87bd0a4e4c7a043c6d3197901064838087121203943eb8e6900824b0448540878082021c48580ff11ee001c02d80e911f6141406d40e9810e016c07f88f70082242c07480db821623e416380da821718ec08588f3068e45f2074c0070082242c28088ff1c1201044858905010e016c07f88f706ee3cec3f587490bc1021e00380411216021c280936f11fd021e04388f3034a23e407f88f70082242c1ae82750eaa1fc4a068906810f174c10c80e9010e241a074c0070082242c2828112810f010448585db035e08640d280ff11ee021c07486bf0fd61d241c38fc70441021e00380411216176c0d288f901fe23dc14f80e9010e1afc3d387e91cf22c7c11785a301fa23ea0d7c1a50bae17c448285f711f6241c020890b000e194428286b90fd239e43f587490fda1e9c3bc844901fe23dc47c82c706de2c7c11091090b564ee42b08430834b001c020890b021623cc2e9834706c606bc41d8eb3120e06d42fb88fb0a0a11240d2908b081a2f8c34084111705069632185d3034a238471741b5821623cc0d782230de106be481890701fe23dc31b810b11e60d1c18e804112160d8c16285d30b7e4b043f687eb1f5e1d243938315039a06bc00281a90a8a16042c18905036717c496541af821623cc07f88f7058a0c74020890b06c64b043f58749062a07343f687a70b7e001c2ed8223209608bc31188fb22ca11249db8904822708b447d410b81fe23dc020890b254e241a07fc0ff221623ca07fc5d109f6241c020890b16ee021447c40e5800e03943e5904511e6240c07f8e7f21a223f207fd06511ed039627781b2813b1984085866e804f05740138020811708bc02d4041920e022c0da8007013a23cc0d7890901ca016c15d80ff0bbe0104341809311fa0e6c3188521173503960d7808b0cba07041aa8007013a23cc484831711f20d3c164937301ca23f427684df05a9022e32e81c106aa001c04e88f3035e2424045860d120e003c07f831711f20d3c12580e481ff0abc02d82bb012a13b45a280fe8117241c0078907013a23cc0d7890920721f7c3d3865d03820d5400385c9055e3d1407e831b11f6044c47e863f0d1a16043bd94430b360d044828447168a022c9618d84838349640e088fd11f6001c0d78909013a23cc36885f5120e016c224914d01fd070647d8007035e242404e88f30b9243443ef87a70da217d4483854700b506b6841805a813b001c0d78909038206b467389031fa61f8c36d87df0f4e171416583432646016c82183550c82241c05682ab0ef624141ca80fd0b020c6c04e88fa835b06bc48488f7120e07040d5c1ad035507060e081cb8476016a0e2c6410e7a09320e0c8f9000e241c1ac81af1212170447492a3253213bc48188f71cfe23f2085c45d0c7e341c0858830836b241c0058006835f06bc48341b39fee23f20d7d3e3000d044e003800b022623e41ab82c90da624242e084268227001c005811303570c5c02d41138be60d7c08989050cc606ac36989088357001c31884ef0f820584479411386be001c05689030da624249ac81ad0fbe23dc39d8ce722ae23ca06ec0f30225008601080dc82570084095419b80420b4a0ccc02105dd002601080088277008409d41938042099a0c6c02103190616010848682ef008415c4173804222d20b2c0210ed90166010805882c70084446414f804222620a1c021111104be0108886823700844404111804211a201ac02100690206010808080d72d146de4069968a36fa033c64104bd01560c8800680a32c5c0ac86d300520144369802900aa019c0c88a2480cf06445928a9e80ab1b4c01482b106fe0e042f6866300a20644551836b144901460c88a708043278c0288055004101962ca8b8680af095c77440558322014e061800680a3060c01040498bb6105a012c5bf276d008e6bd83111bb500860a18823029e008447a88210042053c02981431046019c032805700d201ac0b186d3104e4b042ed87eb0e92008c40080491a0641dc40e85e10ffe227440a80250286208c01085d3029e0154028908b273210342fb8c7f17c501262e9806500d200141c282bf1e65001610c825b04c20a0c0024023829e009401081431046019c011811b27920442012c0210286208c033805700aa01a419386dd211e19ac413868110422054836857d2582206440e87ed0b7e160c0da87a727721ffc11788088043053c0a1882300ca008401280690ff63ad40248eb3038a0b042674049825e209c32a806500423ad43fd814f00a60d5402b805500a201a441082c125820abc2e185db254e1fb43f4881f10061e9c73c858122c2180c1d881650d0619ac2be8815103a064c29485891b6a324c0248c4482cb19040a1882300ce008c01280690236)) (q (ReplayFast.packedGroup 6 0xc404f8fcb0ea61ec4021805d054a0aa446088c50dba2bac0268ae5103619649518fd516160c8459e405d84e22b94026d03b0da60e7c57592a315bd010e7e587530e760d649908a09265202342538aa115ca17ac81d8f09039a32a42c786d315be5084575403f8062027c01f8043264219941af8159009a17b402e89f90dba0aac3208a890b820e7c5418fd31f921f7c18d87a718d617543bd82110b024b2c1d2830c80bb17b41af82ab0cca00c4976875d0fbe0e5418d80f515124c247e98307019e2a0a026c35f0556256405880ad03a6160454186d320da02ca021c2ab264240ec1569333003a25641aa82bb016202b42c0906d150500fe018803f00863a643ac835905560e5418d80f48087027c320804c807f00c404f8641007e010c026c55304bd010e1558359042e19943a9873b008607345928ae70bda4b6404b403f842e00c404f864104be0b0c732833109da068a018c017131a021c2e080310fae4502018c031002e199400d8e990389005e0188017009a01741a781cb0062021c00b89550cba00fc1ad805d009a0d3c4c6800f0036190408192a313160e7c4c4405d802e017448c803f12fa02dc018801b0c8225544c682af06b601cc4b2850d1b3e37fc7138e6105760a04362827b190501ce00b8955007e0d6c02e8919131a0abc05b897d0062006c04385f3016a016c052811d1906112c1408d3080bb006c320803100ba005c05b8d2d0be603ac0cd865d03cd017601f8965131a1774018801712aa021c11d805b115a02ac155860d063100c600b805c8037005c4aa803100b6250c16380870c6626342e08359003500c601889190476021c4a18633002e25549cd89908063005c4aa8943010e18cc4c685c1042a00c49558040806300c42768e65016d00c600b8955042a250c0438633131a1704a1790030fae00c430889908063250c00b8955010e26342e0836d1052001c039803e802f021c0658919002e00c44be803f01aa250c092907481ab00c401f801701962464043898d0b82190406a89910cba003c3e582af06c21f7c3f187a70db60e5418d868d0b024b6c0d64031810e038c18386310cc2005c4c6815908ca0104103837912862644841803081c7198400b80cb1232021c22e82071286038c92783a109f20ed44c440e3810e005c330845d040e250c1b282c3131a170408082a6802f44fc05b8463131a005c4b285dd010e0394183863101aa26444c6800f0cba00fc4be811d019624640268087055e0d848c780e31e8a16041a9831b22aa081a072c0b7004e03540b5865d1321038e6988f491a45005e27680cb009a399405b803f01aa26447bd84eb06fa21c415d9329002e112a06ac0cb123201244c640cb931a021c06a899101c6410c06540e381aa26444c68087019603544c8898d0bb619541aa8f170fda1e9c7d780870b82339c4c4862f22a6038c45e85ff03821512071c5f102c103564c6808701aa0d541be805b27be250c6738989015a262c2f6816081ab021c821894303562632051c00703220102040c17704321754583825b014606fc04040cb81aa250a054c0f32015029e58b834080e74c841a040498092029c44880e30ca6176c1b19179206e11dc3f687eb0fd218340fc83210e661e9c3a486d7275208c40398f14814f012407180a91122176c407880d11063c548bc84770fd207e419086d700e701cc3e54049910602a40718041016e02a40248985112216042e182af014e04c407e805b0caa1cec4b183670196455c0e6810c809302a4071803f27da1fa473c87ed0e761ccc2e182af0ca614040248449088e0104072805b02b2038c0208f4d22c2253a072c0a901c600fc22485c3055e176c1b3821305c643a411a40e386d2038c3ac8e69232d038e05480e302d20742071c3690ca603c4071818b01c903c60c5808681cb0da42ed86c10fda1ccc44885c3055e194c287804907da4d241ca82310c1618340c3818903f21b043f587490ca621dc9d48f88815302a402080e503aa3f5a072c0a900820da40728f3b0fe21b6c44885810b860abc35b86991e7a0e54316831b026d039605480411122160407290970316262a072c1a901e203920d4c8910b0203c405480410bb60bf40d481d583160132054c0f11122160496087e91cf202a484b916101cb253c95380e5127902a605492c10fd239e48b08959254e03944a340a9a5821fb43d387e91cf245842ed8f15088e1cec07880a900b63d340ac894e835325ac84b899c81e303c40208d450fda1e9c15785c301fa144444885810bb61954953804d0a861adc09b862d0c8245fc4a541378cc24dfa078c1590b860abc2ed91790fda1fa43d38e7901fa3f044aa4087809a263a039c0d90b0d01be4c1806f12a6261498a81a880df03c44c386d312fa260c0378087026d01be02d82ab00de01ca0dac46d006903c64c18b2312a5029e053813080df1b744a0800f071a03c4037895283531f5c889853b1fa625044b7897f035239fc48b41a98fae3f4c4bf853b12de170439782af042a08cc0d482f480b3057402c41af835e410c0da837b03a304dc4be41c1853e06a475c41b5835e410c35b9152835f25f44a981af130a0af448b85db0caa0cbca00897f1cfe25ba0d7c95325821fa473c8fc12216245a0d2c94125821fb406a8985014e016c0a7c5db0556494a098c7ed2581) (ReplayFast.packedGroup 6 0x24ec01d894d0b82179c322805b0096251c8699385121d012e01d894d0a0a17042f38651039204bc8bf89450b0218c4025403f8d321b5401ec34d000100ee01e803f006200ec4a086d31292252c4d9893d00521fda01fc03f0fed013e27b893e807f00fc773893c807f00fc018404b9fca24fa01fccbd00b600ec4a084ff0cb600fc4a383bf0f861ecc3c48ea1007900fe02d89491eea0dfc49d82ab01b600744a582b301e900f67fb893e807700c43fb8159127600ec9b7894a80774c8402d80db129100e64a583630c6239942769375129100de02d80bb017d008e1af80b08037142c6144017807e02da006c50100dd00260a1812b038606e408840038cc2024c3454001801a3884000851f1c4d00060068001036e005c00d800d1c42000469d80031a0203b4525800102d20024996401b801a388400183eb07ce386c7058409080a059a00bc00d1c42000c68080011a7603b400b810705ae006a00bc00d1c42000c00b8023267a340423d8e25080a386c1f580011a7604cc04b87088047003471080011a76000c68080ed1f42255c1f583e707de0f8405281691c36382c7148e13080e36540398d7b0626380c048932c802f003400081b68013000c0044011831600c2006c0011a76004400680011a76000c680801707f60fd470980230f9e12c471340239c16386c0008d3b0e221dcc2a58e26802f003470d80d9000234ec0018d0101da04cc00b854d1c4e02d40298007094a027c08f864109c6198438881730eea00747f384670d0a05f47148cab07da17ec2168450802f003470d8375006100360018065001a12940018d01000234ec00b89570046317c20684091c4a12047054023800234ec0018d0101da04cc08f870b0e2a1c443b9870d0dda034412080991956020c0708e27024e3894202840b1c16008c7fd8d9d02fa048c2334023884210dc02f8e12802f000469d801182de389a006c00300ca00442068c5f1c4e005c70984f7080a382c2068c5f01a20ffc02e857f0046003471440239bb6000c68080011a76012c1f481f90165005e06880011a7605bc1ff80031a0203b40998039096249cc4ab871108de15fc6ed8fe702a202ac71440119c4e389428d80168007389c00185210a36147c70d8e251c420ffc128400384aa000a006c0011a761a147688022800700040db8e211a76389c0b781350096001c05b84c907fa00340018e1b080a10347058c5f007a0f9c06884db00221e42001c0011a76389c0b780071c4206dc05b8135009603641f584db0f161e44385806d000600467ac831f010e376a006ce210062000469d816f026a012c0e7801108120fc470d80d907d6136c3c587910dee1c2c0368003001a3d6493481e5015a32ac0a58ba0802338947108e0b204e11e418340018022000401d80370192014a01dc0110002005a008ce270a3e38845fd80018002004470984c5098600ec027846f267a3a94077864103b21a2a027c0011c4205042528e270a3e03140278e1b01b2290a027c04f1c4e0004710851f060e00ec20680d50935013e71380011c42147c0a084a50076382c1f384db0f161bdc0088e13018a317c0688a431c36013c21b80e1210d013e0628cab01924a7201dce270002388428f84a5018a00ec70d8409080a073c018403b828203640d84011800238840a08e270a3e129406283e109b61e2c3c6876f0dda017c1e08e0b002200ec70d8409080a317c0e78c3a8077129406280011c420f840a08e270a3e136c3c8877501b2113a01bc179217200260ca854c8003137c25f8e13097613042528e270076035c03885210a36386c712911f019600041ee80b8800305240008e290d0a046c7f3400182d20ffc0278149018a018c6ed80370012340400e81f7148a000437b8467015e05fc65540cb81a2032c62f406383f2013c062806307261ddc6d183c701ce2f2c2b08d7a817310147054071a23e01c470d817919560334067407189c2130425d803b097e384c0a480c51c4e036407281e50172001c99f817516de380c00e818f00e215a205cc0c5097e384c26084bb0076036407281e5031a111c0b480b901c6027c021817b040e2a94701836f14e100ee01c803b1a02357c1488ea481cb0f7c0278c6281c70f7c062871c819f052407184a501ae033a071d0ef00c9035e0a4813f0272376c01b8d00819f05a40628e27032e1c543ca8512818b031406780b701c6033e23180c58842389c06b80cf1c42147c003933f02ea380c06280711fcd033e2108e27097e033c7098cab0852307470d40d781ae038e713851f01ca388206bce2701c6386c21680d681c7038c032803081cb033c06b40e3a35e469491780e3038e384a071d0b91c4e10bc06bc179195503568d78641204d033e7138421085e222c70940ad9bb607c40568d5e8197036406b80cd1c36368c655925d0baa08f41018123242902d628d85211c4a103470d40b39bb604fc01c86e10e02052469d851d063a376a056cddb03d607d40fc8d7b1b4608e471440ab830a059411791ba814b0f841f38e130732382a04bc79309b5021e5a592e680e70e646ca840724ca06840a6405d87fe139a026c007008f060c01840438062011c01fd321007e28ec02181590225010e018809f26420d5c0218a3d0b820f3c73240438c82199436983b71eaa16bc3598105028900fe01f8159150e))) (q (q (ReplayFast.packedGroup 6 0x49740f392d5119a0ad420c8317000e4ca405880a480bb0c8c192815902c6449412680b701260b52017c02f00b902860da812a809705ac174849c80772c5c15f4021804200ec0084027804e012a01ec027007902660138c5c812f009c7eb4093804e0d3a044c02715d5021601389208107009c4ae407b804e25e2039c027133901c6013896a80d7009c4d04069804e2692032c02713cd0186013899680bb009c562403b804e05b201ac2e7190602844d7402180424ad433b866b00ba037401d86830d020b5418382470b8e43f2014c0ff1851008602486770cd600d4341805f0042009c15184b9081600a42f98278804313a40138035009219dc335805f0d0609fc6058b6b064e008401488630545017633b868300ba13dc24e405f8cd619dc0218031002e0a5c02981e700f6057a02ec66b0cee02a2024c0270da900ee01386d50cd619dc0f38035007613a493f827e807700d4341803b0092157201dc0350cd619dc0f3868300764754024c01905aa005a01dd2b5033606ec37881630bea23341598c54806b009c33b80350daa0124102868109d209fc18b819f20660acc8d8841102a500d633b866b03ce057401d8159202a01242e3858b0cee1a0c33581e702ba1a0419d827f049a11ac01a819d08fe01740ac9019071650cc22b82b500e50176013837d0da9012633586770b1601240f3805d00be0cec0fe806104fd017e0ae803a80bb012476b81590b164054335867703ce0574340805d04464a14614804100d2467c804806500be00d47378299046e0f2c7fd4069867609fc030828b190501760ac9015203201a419e928500ba025a034c15920324054335867703ce05748cf803508d609fc19f928504b230a404c80408093009c2c586d502b2171c0ae866b0cee1a0c274812d202a3b5c13f925927b63d2c19f8457018216bc15992a9250a012408780928093012400340618c5211b4235815d011200d2027c02700e1012613580690a3e01aa019c9a306ba256a015c15503310026019802b001100b616681b8804f0214016802700c202e435b936f034a06bc024402da6de02e4041835d009e004404f8061004e1adc0168a9b0a0a3d1c3f48e7909f6443c50240838022013c04f802726de089c540404f804e4dbc4c140278172009c02785e700c6020c042891f270a256a042c19100c1020e00880832216027a041c0270106442c4a440838172013c013806312b6179c179406382b20042027c027002200b44b4809f009e089c539404f80c202e40168027002225a404f86530a020d7427d86bd221e1fa44fe8e7922c1009e030802d009e009c0318191129d018e013863b22fa13ec05c8011005a0d1410780b3013e244a013c01102b2018422480b90a02194c3db87ed0f4e02b40278ff7004e244405d89f6804f3fdc27d804f0172018428086530f6e1fac3c385db002200b4887809f004e254492984d50ade0aac4ac90d30225013e0318085009e13ec030802d221e0644489404f9fee013a031c0b90bb6194c008802d013e2a14013404f8c7645f419480b900c2140432987b70fd239e43f687a7002200b41ae804f00c6027c013834b01d20b1c58f805b221216ac86980fd126225d2031c04f09f60214030910f0322020a027c0b909f6021403085010ca61edc3f48e790fd61e1c00884d50ade0dcc13184f100c6443c48e804f0172176c2f893a3016902ee2788372810b13ec2e88085017302e4030c061002102e67fb801102b206448c5895f0172174427d8727134625ec9b7898708b600b44b6806d00f2196c4918349004e18e4170831d1bc102e60c8918b0ba213ec39389a326de261c4bd802d12da0abc155892300b60d241a390d3004e257c508899f0c721a5c05d408785ca037a03cc5dd0892090c78a4049930601244c3402d89f6004405f807900c6191c2758629221e4ad473280b702c6398c04386ab050a045c15d8037012a1a0c12e802d060a15cc0de92df083d021e3238087048901e600880c505ae398c04f807900b625dc05c815906ce256c16390db15fa19445b28982817302344d1407985ae42140ac808d013e398c06280b900f201bc4d1895b093e25da062c2d70022031c0ac80c4818f458c16b8011013e016c1558159029e230c4af40c5a10a15b205fc6d3141902ee27f878481730d2c00040498092245a05ac5d1029902ce1a2809f0091004602a8011014502c661b8ba8815f0adc00040ad8bba3c52050c0a104d102ae178905d034d0296627817502e2325204cc0370c0d025e614804101270aec01b8ba881231904172813c810f19a402bc68300ad020e7fb891480f33994354819280ef1404a0c40739906001a038c34f000101b61b182fa80cb088c9684063813e00e202fc07703fd011680c80c7008a01e41ea405d843a2c1a025c9a5272e257201dd19f256a00d201cc027007625340258039129618ec4a492c100921fa44878e79041e421449d804f9f96016a01cc04b0d32252401880391ea224fa025c4fb129200c40278039929600ec4a6882b00722502013c027129613ec01d894d0c762524024890f041e2c8c49d4027929224f401d894d00621414025805f128a072431789470cbe009c02e893e804f0564013816a80bf017c49f845f09ee40048cd89e880bf00ec4a685050c62017627786550b51012e49e89490062) (ReplayFast.packedGroup 5 0x14bc2df940b039a0f0c03981b300b5006e28080d3116e16fc039839f00c100161ae86bd0fda1e9c32080050d0e16042cd82ab01150016164835d0d7a1fac3a487ed0f4e190400286890b024424069400586361a1418a906d039a01841c8802500e5000e037800300fa01d4271813a8007003403786610c82013c002868b00061384040802700b50016006803100d200841ae809702d20b24037806b0bb60b5c027831b0302238c00d83850baa198411780710a0a00141048d18800b198422e809d0122077c002401b8cc2342c174836504110036018800d0042006c06d805a8037006c11d80288037008406d805b007e0124057802100520124117806f003601dc0368e328037434c5558049000217041aa8ff701f6007400d882b0c1225d41478960801b00347fb8976801b008486887d71d32062c020800d1f96029a006ce991cd2008402489a30066000401e8df9056e0032014c035006200b404980210052016c01b82bb25dd00d6024804e805b013c024804f06aa024c01086c5005a0e04008402d80b600dc15d8d9f005a1f4419580390586015c094402d8eaa1f8c28d915d0f96247a014cb1700210086018802912be00840468010804300a44af80830cba00b401086330c6200e404d8950805b020c2e0895a8043256c4a7802d0082141c014895f0cba0a54041802109de4d649f587df09a61e9c9e28018805b253c014895f0106256c2e084491fee25444d9935900de1f7c990807e80533fdc0418951013218c4014806f0b4a256a014c2950106106c1d886b7007d00867fb8950803f4bf402d40098686002200dc069144625ea00cc68d0d0e19ac33b80210d06006c024801903ce00a402c801f081a23341518016803f012400d80210cd60c8c34186770032079c01484e90baa077c02c801f04b209e401d801701ce0a8a014c66b0cee0084341801b00920064274809080330c9402581d7005202441a18465028e11b4232802d19da006458b905d0bda0462016d2b502c60284466808f005a00c45f08052805b028c0848525024100a60eb92b5005a058c050815d0051006e010866b0cee1a0c00d84f70095006e010866b00360c9433b868303ae012402e8035115e10342058045012604a402f8037245a17d413c405f96b2147c08a405d8042012433580450126017a01ac035008b13a4103403581260a8a00dc02106460c9433586770d06012402e824903ae0294192805d049200d41aa8045062e006c15d8031006e0252022c09300530b540148030806b4ad44da832327b6496415885b70bea01141ec81e109d60aec31480a9012600d2054c10b01563bc2052c0492796)) (q (ReplayFast.packedGroup 4 0x2bb4002939b150d003e018800d141242ac3eb8e691d32005451d800f00362bb4744815b28222bb200dca090cba006c8418a86803708547b6400f801a28242e4800f0c62001c00b8aed001a05649c88a86802b00340188a0921561f5c0238007002e39a47a08aec801f0054006c00f001a0564032400f80160222006c18300d5002e0c880028013027c001400580561984004400380060124002806f0042002c1aa8359003d002e002806f001a01ac010800b05624bf40398b2500b5002e002806f08ca0034001806b0cba00c401086c7012e4c84046805b00e20aac03c88c302f6055c04280391f96134408c80a10ea60ee41e687b101ee01ca002c00d012e1974046806b006201c422484ff094a003c9168ff700b601ec15584d51b8e445c725400380620034001800b00d5000e01e800d00d2000c02780050cbe01cc035801d116e006c038401d8b02160c83680608037008c0454005801a00c4034802106ba025c16480030ca6140435e87eb0e921fb43d3804f00d60014223844900e2006c2c0801d00e60e7c03085bf25b611d402d829f043202f49d08483088100760118f4d00b5006e320868920da0c6c0308315039a0e44039857101150016164835d0ca6140435e87eb0e921fb43d88641000a01c400d85810d1241b418d8061062a) (q (ReplayFast.packedGroup 3 0x42007c19101860132005cc0907a60fdc34640018002002c02a400d84760e0a005c191002d000e031800280130024008400180920002002d07f000a05644ef400580223fdc0058003016e00342798005156229ec57f8ac7011a19749168a97145a00bc3d690671581002e7fb800f002a01240008159000a2b1c0068a7b166e002a00ac00f001a001445288a9011a4c840ac8a97145a00bc53d92a31f961d4c3d89067158209c407b8fd510360a9415483bb06421632007c00503d1002e15b8a56800f0adc04f4005800e0ca40058004800f001c00281592879001e8f98005801a18c4018800f008e001c0298017013e) (ReplayFast.packedGroup 2 0x600140078e65001e001c006808d0002018c00486410086004c33080670a320b94175808726023bb40bd805107ee0ac4224800b233a3d7c2cc88630aed00360038063001219040008093001e004c330801918460fdc00680f8800f00040078049000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30973 : (runProg 6 (evenMask 217) (s30973,get4 s30973 0) p30973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h77 h78 h91 h96 h102 h109 h111 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u80 := (R u16 Z758 16)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have good : Claims4 f s30973 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3986 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1006 68),(R Z5153 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),(R Z6670 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2882,(R Z7739 u30 30),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z174 68),Z4310,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1163,(R Z5555 u120 120),Z1163,Z1163⟩,⟨Z2154,Z6906,Z2154,Z2154⟩,(R u124 Z3096 124)⟩,⟨⟨Z440,(R (R Z4744 u78 78) u112 112),Z440,Z440⟩,⟨Z1336,Z5958,Z1336,Z1336⟩,⟨Z2407,(R (R Z7136 u30 30) u64 64),Z2407,Z2407⟩,Z3413⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R Z4871 u78 78),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1599,(R Z6398 u64 64),Z1599,Z1599⟩,⟨Z2666,(R Z7624 u111 111),Z2666,Z2666⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4036 u78 78) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1062 117),(R Z5231 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,(R Z6728 u111 111),Z1977,Z1977⟩,⟨(R u121 Z2937 121),(R (R Z7762 u30 30) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u102 Z264 102),Z4566,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u32 Z1184 32),(R (R Z5734 u112 112) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2187,(R Z6992 u30 30),Z2187,Z2187⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z523,(R Z4766 u78 78),Z523,Z523⟩,⟨(R u32 (R u27 Z1400 27) 32),Z6034,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R u16 Z2463 16),(R Z7226 u64 64),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3489⟩,⟨⟨(R u65 Z849 65),(R (R Z4899 u78 78) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6458,Z1712,Z1712⟩,⟨(R u53 Z2724 53),(R Z7650 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4126,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1108,Z5301,Z1108,Z1108⟩,⟨(R Z2026 u101 101),Z6822,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7817 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z329,(R (R Z4657 u112 112) u120 120),Z329,Z329⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5779 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2225,(R Z7036 u64 64),Z2225,Z2225⟩,Z3237⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4790 u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R Z1495 u125 125),(R Z6130 u30 30),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2576,(R Z7271 u64 64),Z2576,Z2576⟩,Z3566⟩,⟨⟨Z908,Z4978,Z908,Z908⟩,⟨Z1787,Z6526,Z1787,Z1787⟩,⟨(R u53 Z2755 53),Z7676,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4234,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1127,(R Z5401 u112 112),Z1127,Z1127⟩,⟨(R u121 Z2117 121),Z6850,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u68 Z367 68),Z4702,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1311 u30 30),(R Z5841 u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 Z2276 124),(R Z7117 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3352⟩,⟨⟨(R u16 Z663 16),(R Z4849 u78 78),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u32 (R u27 Z1559 27) 32),Z6206,(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩,⟨Z2623,(R Z7551 u64 64),Z2623,Z2623⟩,Z3620⟩,⟨⟨(R Z968 u91 91),Z5046,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1827 4),Z6606,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2817 53),Z7707,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4008 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),(R (R Z5174 u112 112) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1963 102),(R Z6686 u64 64),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2914 57),(R Z7744 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4406 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1169,(R Z5570 u112 112),Z1169,Z1169⟩,⟨Z2164,(R Z6916 u64 64),Z2164,Z2164⟩,(R u124 Z3100 124)⟩,⟨⟨Z462,(R Z4749 u78 78),Z462,Z462⟩,⟨Z1340,Z5982,Z1340,Z1340⟩,⟨Z2411,(R Z7142 u111 111),Z2411,Z2411⟩,Z3420⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R (R Z4883 u78 78) u112 112),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R Z1603 u96 96),Z6414,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2673,Z7634,Z2673,Z2673⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4050,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R Z5270 u112 112),Z1076,Z1076⟩,⟨Z1982,(R Z6738 u30 30),Z1982,Z1982⟩,⟨(R u121 Z2944 121),(R (R Z7768 u30 30) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z290,(R Z4575 u120 120),Z290,Z290⟩,⟨(R u32 Z1190 32),Z5745,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2194,(R (R Z6998 u30 30) u111 111),Z2194,Z2194⟩,Z3198⟩,⟨⟨Z541,(R Z4773 u78 78),Z541,Z541⟩,⟨Z1447,Z6074,Z1447,Z1447⟩,⟨(R u16 Z2472 16),(R Z7235 u111 111),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3498⟩,⟨⟨Z864,(R Z4914 u112 112),Z864,Z864⟩,⟨Z1736,Z6474,Z1736,Z1736⟩,⟨(R u53 Z2732 53),(R Z7659 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4162 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1115,(R Z5309 u120 120),Z1115,Z1115⟩,⟨Z2038,(R Z6828 u64 64),Z2038,Z2038⟩,⟨(R u121 Z2980 121),Z7833,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z334,(R Z4666 u112 112),Z334,Z334⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5788,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2237 u111 111),(R Z7052 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨(R u68 Z581 68),(R (R Z4795 u78 78) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1544,Z6146,Z1544,Z1544⟩,⟨Z2585,(R (R Z7291 u64 64) u111 111),Z2585,Z2585⟩,Z3575⟩,⟨⟨Z915,Z5007,Z915,Z915⟩,⟨Z1802,(R Z6542 u30 30),Z1802,Z1802⟩,⟨(R u53 Z2762 53),(R Z7681 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4250,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,Z5411,Z1135,Z1135⟩,⟨(R u121 Z2125 121),(R Z6868 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 Z3084 124)⟩,⟨⟨(R Z384 u80 80),(R Z4714 u120 120),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1317,(R Z5846 u112 112),Z1317,Z1317⟩,⟨(R u109 (R u77 Z2328 77) 109),Z7122,(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,Z3359⟩,⟨⟨Z705,(R (R Z4855 u78 78) u120 120),Z705,Z705⟩,⟨(R u32 Z1563 32),(R Z6222 u111 111),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2645,Z7567,Z2645,Z2645⟩,Z3637⟩,⟨⟨(R u4 Z976 4),(R Z5053 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),Z6622,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2821 53),(R Z7720 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4022 u78 78) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R Z5189 u120 120),Z1023,Z1023⟩,⟨(R u102 Z1968 102),(R Z6702 u111 111),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z2922 57),(R (R Z7751 u30 30) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4514,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1175,(R Z5582 u120 120),Z1175,Z1175⟩,⟨Z2176,Z6976,Z2176,Z2176⟩,(R u124 Z3104 124)⟩,⟨⟨(R Z488 u78 78),(R Z4754 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u27 Z1349 27),Z6002,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2421,(R Z7162 u64 64),Z2421,Z2421⟩,Z3427⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R (R Z4888 u78 78) u112 112),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6430,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u124 Z2700 124),(R Z7642 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4082,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1097 u30 30),(R Z5278 u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1998,(R Z6747 u64 64),Z1998,Z1998⟩,⟨(R u57 Z2952 57),(R Z7790 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z304,Z4588,Z304,Z304⟩,⟨(R u32 Z1200 32),(R Z5757 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2207,(R Z7015 u64 64),Z2207,Z2207⟩,(R Z3205 u125 125)⟩,⟨⟨Z546,(R Z4778 u78 78),Z546,Z546⟩,⟨(R (R Z1472 u13 13) u30 30),(R Z6090 u111 111),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7248 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3530⟩,⟨⟨Z887,(R Z4930 u112 112),Z887,Z887⟩,⟨Z1746,(R Z6494 u30 30),Z1746,Z1746⟩,⟨(R u117 Z2738 117),(R Z7666 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4186,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1119,Z5339,Z1119,Z1119⟩,⟨Z2055,(R Z6838 u64 64),Z2055,Z2055⟩,⟨(R u57 Z3010 57),(R Z7839 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4672 u112 112),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u121 Z1279 121),(R Z5800 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2241 u111 111),(R Z7094 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u77 Z637 77),(R Z4816 u78 78),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R Z1551 u78 78),Z6162,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2602,Z7506,Z2602,Z2602⟩,Z3593⟩,⟨⟨(R u27 Z926 27),(R Z5022 u112 112),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1813,(R (R Z6558 u30 30) u111 111),Z1813,Z1813⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z7687 u64 64),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4274,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1151,(R Z5535 u112 112),Z1151,Z1151⟩,⟨Z2140,(R Z6880 u64 64),Z2140,Z2140⟩,(R u124 Z3088 124)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4730,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1325,Z5856,Z1325,Z1325⟩,⟨Z2361,(R Z7127 u64 64),Z2361,Z2361⟩,Z3376⟩,⟨⟨(R u16 Z713 16),(R (R Z4861 u78 78) u112 112),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1567,Z6354,Z1567,Z1567⟩,⟨Z2649,Z7576,Z2649,Z2649⟩,Z3644⟩,⟨⟨(R u4 Z984 4),Z5071,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),Z6638,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2845 117),(R Z7729 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4028 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1053 117),(R Z5204 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6720,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u121 Z2932 121),(R Z7757 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z250 u38 38),Z4546,(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1179,(R Z5718 u112 112),Z1179,Z1179⟩,⟨Z2183,(R Z6982 u30 30),Z2183,Z2183⟩,Z3158⟩,⟨⟨Z493,(R (R Z4761 u78 78) u112 112),Z493,Z493⟩,⟨(R u27 Z1367 27),(R Z6018 u111 111),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2455,(R (R Z7171 u64 64) u111 111),Z2455,Z2455⟩,Z3471⟩,⟨⟨Z811,(R Z4893 u78 78),Z811,Z811⟩,⟨(R u65 Z1689 65),Z6450,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2715 u120 120),(R Z7646 u30 30),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3754⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4108 u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1103,(R Z5293 u112 112),Z1103,Z1103⟩,⟨Z2013,(R Z6763 u64 64),Z2013,Z2013⟩,⟨(R u57 Z2956 57),(R Z7802 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z316,(R Z4651 u112 112),Z316,Z316⟩,⟨Z1211,(R Z5772 u112 112),Z1211,Z1211⟩,⟨Z2217,(R Z7030 u64 64),Z2217,Z2217⟩,(R Z3232 u64 64)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4783 u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u77 Z1481 77),Z6114,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7254 u30 30) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3539⟩,⟨⟨Z895,(R Z4948 u120 120),Z895,Z895⟩,⟨Z1765,Z6510,Z1765,Z1765⟩,⟨(R u117 Z2748 117),Z7671,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4210,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1123,(R Z5383 u112 112),Z1123,Z1123⟩,⟨Z2083,(R Z6844 u30 30),Z2083,Z2083⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7845 u64 64),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4686,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1291,(R Z5812 u120 120),Z1291,Z1291⟩,⟨(R Z2266 u60 60),Z7109,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3337⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R Z4821 u78 78),(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨(R u32 Z1555 32),Z6186,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2609,(R Z7525 u30 30),Z2609,Z2609⟩,Z3614⟩,⟨⟨Z956,(R (R Z5038 u112 112) u120 120),Z956,Z956⟩,⟨Z1817,(R Z6589 u111 111),Z1817,Z1817⟩,⟨(R u53 Z2807 53),(R Z7695 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4292,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,Z5545,Z1158,Z1158⟩,⟨Z2147,Z6889,Z2147,Z2147⟩,(R u124 Z3092 124)⟩,⟨⟨(R u65 Z427 65),(R Z4737 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1330,(R Z5865 u120 120),Z1330,Z1330⟩,⟨(R u109 Z2380 109),(R Z7132 u30 30),(R u109 Z2380 109),(R u109 Z2380 109)⟩,Z3384⟩,⟨⟨(R u77 Z742 77),(R Z4866 u78 78),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u27 Z1572 27),Z6374,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2661,(R Z7588 u30 30),Z2661,Z2661⟩,Z3684⟩,⟨⟨(R u4 Z990 4),(R Z5108 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),Z6654,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2857 u120 120),(R Z7733 u30 30),(R Z2857 u120 120),(R Z2857 u120 120)⟩,(R Z3978 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3988 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1008 68),(R Z5158 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),Z6674,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2883 u64 64),(R (R Z7740 u30 30) u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z175,Z4382,Z175,Z175⟩,⟨Z1164,(R Z5566 u112 112),Z1164,Z1164⟩,⟨Z2157,(R Z6907 u30 30),Z2157,Z2157⟩,(R u124 Z3097 124)⟩,⟨⟨Z456,(R Z4745 u78 78),Z456,Z456⟩,⟨Z1337,Z5962,Z1337,Z1337⟩,⟨Z2408,Z7138,Z2408,Z2408⟩,Z3415⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R (R Z4872 u78 78) u120 120),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6402,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2667,(R (R Z7631 u64 64) u111 111),Z2667,Z2667⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4044 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),Z5234,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1978,(R Z6730 u64 64),Z1978,Z1978⟩,⟨(R u121 Z2938 121),(R (R Z7763 u30 30) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u102 Z270 102),Z4570,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1186,(R Z5736 u112 112),Z1186,Z1186⟩,⟨Z2188,(R Z6994 u30 30),Z2188,Z2188⟩,(R Z3183 u30 30)⟩,⟨⟨Z526,(R Z4767 u78 78),Z526,Z526⟩,⟨(R u124 Z1435 124),Z6050,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2465,(R Z7228 u30 30),Z2465,Z2465⟩,Z3491⟩,⟨⟨(R u65 Z851 65),(R (R Z4900 u78 78) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1720,Z6462,Z1720,Z1720⟩,⟨(R u53 Z2725 53),(R (R Z7651 u30 30) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4134,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1110,Z5302,Z1110,Z1110⟩,⟨(R (R Z2027 u101 101) u111 111),Z6823,(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨(R u121 Z2977 121),(R Z7822 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z330,(R (R Z4658 u112 112) u120 120),Z330,Z330⟩,⟨Z1235,Z5782,Z1235,Z1235⟩,⟨Z2230,Z7042,Z2230,Z2230⟩,Z3242⟩,⟨⟨(R u4 Z566 4),(R (R Z4792 u78 78) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1531,Z6134,Z1531,Z1531⟩,⟨Z2581,(R Z7282 u64 64),Z2581,Z2581⟩,Z3568⟩,⟨⟨Z911,Z5003,Z911,Z911⟩,⟨Z1788,(R Z6530 u64 64),Z1788,Z1788⟩,⟨(R u53 Z2757 53),(R Z7677 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4235,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1128,(R Z5402 u112 112),Z1128,Z1128⟩,⟨(R u121 Z2119 121),Z6852,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z372 68),Z4706,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1313 u30 30),(R Z5842 u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 Z2278 124),(R Z7118 u30 30),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3353⟩,⟨⟨(R u16 Z665 16),(R Z4850 u78 78),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z6210,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2634,(R Z7556 u64 64),Z2634,Z2634⟩,Z3632⟩,⟨⟨(R Z969 u91 91),(R Z5047 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1828 4),Z6610,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2818 53),Z7708,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4012 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1015 68),(R Z5177 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1964 102),(R Z6690 u111 111),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u57 Z2917 57),(R (R Z7747 u30 30) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R Z4408 u120 120),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1172,(R Z5571 u112 112),Z1172,Z1172⟩,⟨Z2166,(R Z6961 u30 30),Z2166,Z2166⟩,(R u124 Z3101 124)⟩,⟨⟨Z464,(R Z4750 u78 78),Z464,Z464⟩,⟨(R u27 Z1344 27),Z5986,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2418,(R Z7144 u64 64),Z2418,Z2418⟩,Z3422⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R Z4884 u78 78) u112 112),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6418,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2678,Z7637,Z2678,Z2678⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4054,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,Z5271,Z1082,Z1082⟩,⟨Z1984,Z6739,Z1984,Z1984⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7779 u111 111),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z301,(R Z4576 u120 120),Z301,Z301⟩,⟨(R u32 Z1191 32),Z5746,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2196,(R (R Z7000 u30 30) u64 64),Z2196,Z2196⟩,Z3199⟩,⟨⟨(R Z543 u91 91),(R Z4774 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1469 u30 30),Z6078,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2475 u64 64),(R Z7237 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3501⟩,⟨⟨Z879,(R Z4917 u120 120),Z879,Z879⟩,⟨(R Z1738 u38 38),Z6478,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u53 Z2735 53),Z7660,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4166,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1116,Z5312,Z1116,Z1116⟩,⟨Z2047,(R Z6829 u30 30),Z2047,Z2047⟩,⟨(R u121 Z2981 121),(R Z7834 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4669 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R Z5796 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2238 u111 111),Z7084,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u68 Z586 68),(R Z4797 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6150,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2599,(R Z7292 u64 64),Z2599,Z2599⟩,Z3577⟩,⟨⟨Z916,(R Z5008 u120 120),Z916,Z916⟩,⟨Z1803,(R Z6546 u30 30),Z1803,Z1803⟩,⟨(R u117 Z2784 117),(R Z7682 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4252,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1137,(R Z5413 u120 120),Z1137,Z1137⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6873 u64 64),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u124 Z3085 124)⟩,⟨⟨Z387,(R Z4715 u120 120),Z387,Z387⟩,⟨Z1319,(R (R Z5848 u112 112) u120 120),Z1319,Z1319⟩,⟨(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),Z7123,(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125)⟩,Z3372⟩,⟨⟨(R u16 Z710 16),(R Z4857 u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u27 Z1564 27),Z6226,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2646,(R Z7568 u30 30),Z2646,Z2646⟩,Z3639⟩,⟨⟨(R u4 Z978 4),Z5063,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),(R Z6626 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2822 53),(R Z7722 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4023 u78 78) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),Z5197,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z1969 102),(R (R Z6706 u64 64) u111 111),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z2927 57),(R (R Z7753 u30 30) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z4520,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1176,(R Z5583 u120 120),Z1176,Z1176⟩,⟨Z2177,Z6977,Z2177,Z2177⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z490,(R Z4757 u78 78),Z490,Z490⟩,⟨(R u27 Z1358 27),Z6006,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2423 u45 45),(R Z7167 u111 111),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3430⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4889 u78 78),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6434,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u124 Z2701 124),(R Z7643 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4094 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1098 u30 30),(R Z5281 u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2001,Z6752,Z2001,Z2001⟩,⟨(R u57 Z2953 57),(R (R Z7795 u64 64) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z306,(R Z4596 u112 112),Z306,Z306⟩,⟨(R u32 Z1202 32),(R Z5768 u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2210,(R Z7021 u64 64),Z2210,Z2210⟩,(R Z3206 u125 125)⟩,⟨⟨(R u4 Z548 4),(R Z4779 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1473 u13 13),Z6094,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7250 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3531⟩,⟨⟨Z888,(R Z4933 u120 120),Z888,Z888⟩,⟨(R u102 Z1750 102),Z6498,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u117 Z2741 117),Z7667,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4188,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1120,(R Z5366 u112 112),Z1120,Z1120⟩,⟨(R Z2056 u38 38),(R Z6839 u30 30),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u57 Z3011 57),(R (R Z7841 u64 64) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4674,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R Z5801 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z7106 u64 64),Z2242,Z2242⟩,(R u124 Z3291 124)⟩,⟨⟨(R u109 (R u77 Z638 77) 109),(R Z4817 u78 78),(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6166 u64 64),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2605,(R Z7511 u64 64),Z2605,Z2605⟩,Z3594⟩,⟨⟨(R u27 Z935 27),(R Z5025 u120 120),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1814,(R Z6562 u30 30),Z1814,Z1814⟩,⟨(R u117 Z2788 117),(R Z7691 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4278,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1153,(R Z5538 u120 120),Z1153,Z1153⟩,⟨Z2141,(R (R Z6882 u64 64) u111 111),Z2141,Z2141⟩,(R u124 Z3089 124)⟩,⟨⟨(R u65 Z421 65),(R Z4733 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1326,(R Z5858 u120 120),Z1326,Z1326⟩,⟨Z2364,(R Z7128 u30 30),Z2364,Z2364⟩,Z3378⟩,⟨⟨(R u16 Z714 16),(R Z4862 u78 78),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1568,Z6358,Z1568,Z1568⟩,⟨Z2658,(R Z7577 u64 64),Z2658,Z2658⟩,Z3645⟩,⟨⟨(R u4 Z986 4),Z5072,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),(R Z6642 u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2846 117),(R Z7730 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4030 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),Z5207,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6724,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u121 Z2933 121),(R (R Z7758 u30 30) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z251 u38 38),Z4554,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1180,(R Z5721 u120 120),Z1180,Z1180⟩,⟨Z2184,Z6986,Z2184,Z2184⟩,(R Z3179 u64 64)⟩,⟨⟨(R u27 Z503 27),(R Z4762 u78 78),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1394,Z6022,Z1394,Z1394⟩,⟨(R u16 Z2458 16),(R Z7172 u64 64),(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3472⟩,⟨⟨(R u1 Z814 1),(R (R Z4894 u78 78) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z6453 u30 30),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2721 53),(R Z7647 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4114,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1104,(R (R Z5294 u112 112) u120 120),Z1104,Z1104⟩,⟨Z2022,Z6806,Z2022,Z2022⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7806,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z322,(R Z4654 u112 112),Z322,Z322⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5773 u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2219,(R Z7031 u111 111),Z2219,Z2219⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z560 4),(R Z4785 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u77 Z1485 77),Z6118,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2560,(R (R Z7256 u30 30) u64 64),Z2560,Z2560⟩,Z3540⟩,⟨⟨Z897,Z4951,Z897,Z897⟩,⟨Z1771,Z6514,Z1771,Z1771⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),(R Z7672 u64 64),(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4214,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1124,(R Z5397 u112 112),Z1124,Z1124⟩,⟨(R u57 Z2086 57),(R (R Z6845 u30 30) u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7847 u64 64) u111 111),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4690,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1296,(R Z5813 u120 120),Z1296,Z1296⟩,⟨(R Z2267 u60 60),Z7111,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3339⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R (R Z4822 u78 78) u120 120),(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨(R u32 Z1556 32),Z6190,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2610,(R Z7526 u30 30),Z2610,Z2610⟩,Z3615⟩,⟨⟨(R Z964 u91 91),(R Z5040 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1818,Z6594,Z1818,Z1818⟩,⟨(R u53 Z2808 53),(R (R Z7696 u30 30) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4294,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1160,(R Z5547 u120 120),Z1160,Z1160⟩,⟨Z2149,Z6892,Z2149,Z2149⟩,(R u124 Z3093 124)⟩,⟨⟨(R u65 Z428 65),(R Z4740 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1331,Z5868,Z1331,Z1331⟩,⟨(R u109 (R u102 Z2382 102) 109),(R Z7133 u30 30),(R u109 (R u102 Z2382 102) 109),(R u109 (R u102 Z2382 102) 109)⟩,Z3385⟩,⟨⟨(R u77 Z743 77),(R Z4867 u78 78),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1593,Z6382,Z1593,Z1593⟩,⟨Z2662,(R (R Z7596 u30 30) u64 64),Z2662,Z2662⟩,Z3690⟩,⟨⟨(R u68 Z999 68),Z5114,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),Z6658,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2878,(R Z7735 u30 30),Z2878,Z2878⟩,(R Z3980 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3994 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1010 68),(R Z5161 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z1961 102),(R Z6678 u111 111),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2884 u64 64),(R Z7742 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4394 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,(R Z5567 u112 112),Z1165,Z1165⟩,⟨Z2161,Z6912,Z2161,Z2161⟩,(R u124 Z3098 124)⟩,⟨⟨Z459,(R Z4746 u78 78),Z459,Z459⟩,⟨Z1338,Z5974,Z1338,Z1338⟩,⟨Z2409,Z7139,Z2409,Z2409⟩,Z3417⟩,⟨⟨(R u16 Z762 16),(R Z4874 u78 78),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6406,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2670,(R Z7632 u64 64),Z2670,Z2670⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4046 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),(R Z5261 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1979,Z6734,Z1979,Z1979⟩,⟨(R u121 Z2942 121),(R (R Z7765 u30 30) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4573 u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1187 32),(R Z5737 u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2189,(R Z6995 u30 30),Z2189,Z2189⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z532,(R Z4768 u78 78),Z532,Z532⟩,⟨(R u124 Z1436 124),(R Z6062 u30 30),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u16 Z2467 16),Z7229,(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3493⟩,⟨⟨(R u65 Z854 65),(R Z4903 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1734 u38 38),Z6466,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u53 Z2726 53),Z7654,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4146,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1113,Z5306,Z1113,Z1113⟩,⟨(R (R Z2029 u101 101) u111 111),Z6824,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨(R u121 Z2978 121),(R (R Z7831 u64 64) u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z332,(R (R Z4659 u112 112) u120 120),Z332,Z332⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5784 u120 120),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2235,Z7048,Z2235,Z2235⟩,Z3244⟩,⟨⟨(R u68 Z574 68),(R Z4793 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1533,Z6138,Z1533,Z1533⟩,⟨Z2582,(R Z7284 u111 111),Z2582,Z2582⟩,Z3570⟩,⟨⟨Z913,(R Z5005 u112 112),Z913,Z913⟩,⟨Z1789,(R Z6534 u30 30),Z1789,Z1789⟩,⟨(R u53 Z2758 53),Z7678,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4238 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1129,(R Z5404 u120 120),Z1129,Z1129⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6855 u64 64),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z373 68),Z4708,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1315,(R (R Z5843 u112 112) u120 120),Z1315,Z1315⟩,⟨(R u124 Z2282 124),Z7119,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3355⟩,⟨⟨(R u16 Z667 16),(R (R Z4852 u78 78) u112 112),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨(R u32 Z1561 32),Z6214,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2635,(R (R Z7565 u64 64) u111 111),Z2635,Z2635⟩,Z3633⟩,⟨⟨Z970,Z5050,Z970,Z970⟩,⟨(R u4 Z1831 4),Z6614,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2819 53),Z7710,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4013 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),Z5182,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1965 102),Z6694,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u57 Z2918 57),(R Z7748 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4414,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1173,(R Z5573 u120 120),Z1173,Z1173⟩,⟨Z2173,(R Z6972 u30 30),Z2173,Z2173⟩,(R u124 Z3102 124)⟩,⟨⟨Z466,(R Z4751 u78 78),Z466,Z466⟩,⟨(R u27 Z1346 27),(R Z5990 u30 30),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2419,(R Z7151 u64 64),Z2419,Z2419⟩,Z3424⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨(R u32 Z1611 32),Z6422,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2692 u60 60),(R Z7640 u111 111),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4058,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z5273 u120 120),Z1088,Z1088⟩,⟨Z1986,Z6740,Z1986,Z1986⟩,⟨Z2946,(R Z7781 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z302,Z4582,Z302,Z302⟩,⟨Z1195,(R Z5749 u120 120),Z1195,Z1195⟩,⟨Z2198,(R Z7006 u111 111),Z2198,Z2198⟩,Z3200⟩,⟨⟨(R Z544 u91 91),(R Z4775 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1470 u13 13) u30 30),Z6082,(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨Z2507,(R Z7245 u111 111),Z2507,Z2507⟩,Z3505⟩,⟨⟨Z882,Z4920,Z882,Z882⟩,⟨(R u102 Z1743 102),Z6486,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u53 Z2736 53),Z7661,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4174 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1117,(R Z5333 u112 112),Z1117,Z1117⟩,⟨Z2050,Z6831,Z2050,Z2050⟩,⟨(R u121 Z2982 121),(R Z7836 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4670 u112 112),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u121 Z1270 121),(R Z5797 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,Z7087,Z2239,Z2239⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨(R u68 Z587 68),(R Z4798 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6154,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2600,(R Z7500 u64 64),Z2600,Z2600⟩,Z3589⟩,⟨⟨Z917,(R Z5014 u112 112),Z917,Z917⟩,⟨Z1805,(R Z6550 u30 30),Z1805,Z1805⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7684 u64 64),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4258,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1146,(R Z5414 u120 120),Z1146,Z1146⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6877 u64 64),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u124 Z3086 124)⟩,⟨⟨(R u1 Z389 1),(R Z4718 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1320,(R (R Z5849 u112 112) u120 120),Z1320,Z1320⟩,⟨Z2348,Z7124,Z2348,Z2348⟩,Z3373⟩,⟨⟨(R u16 Z711 16),(R Z4858 u78 78),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u27 Z1565 27),(R Z6230 u64 64),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2647,Z7569,Z2647,Z2647⟩,Z3641⟩,⟨⟨(R u4 Z980 4),Z5064,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),Z6630,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2843 117),Z7723,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4024 u78 78) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),Z5198,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1970 102),(R Z6710 u64 64),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u57 Z2929 57),(R Z7754 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z228,(R Z4528 u112 112),Z228,Z228⟩,⟨Z1177,(R Z5710 u112 112),Z1177,Z1177⟩,⟨Z2178,(R Z6979 u111 111),Z2178,Z2178⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z491 u78 78),(R Z4758 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u27 Z1363 27),Z6010,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2424 u45 45),Z7168,(R Z2424 u45 45),(R Z2424 u45 45)⟩,Z3469⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z4890 u78 78) u120 120),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6442,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u124 Z2706 124),(R Z7644 u30 30),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4096 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1100 u30 30),Z5283,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2009,Z6753,Z2009,Z2009⟩,⟨(R u57 Z2954 57),(R Z7796 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z311,(R Z4606 u120 120),Z311,Z311⟩,⟨Z1205,(R Z5769 u112 112),Z1205,Z1205⟩,⟨Z2212,(R Z7026 u64 64),Z2212,Z2212⟩,(R Z3209 u125 125)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4780 u78 78) u120 120),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u77 Z1476 77),(R Z6098 u64 64),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7251 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3534⟩,⟨⟨Z889,Z4936,Z889,Z889⟩,⟨(R u102 Z1755 102),Z6502,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u117 Z2742 117),Z7668,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4190,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1121,(R Z5375 u112 112),Z1121,Z1121⟩,⟨(R u102 Z2060 102),(R Z6842 u30 30),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7842 u64 64),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4676,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1282 u91 91),(R Z5803 u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2243,Z7107,Z2243,Z2243⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u77 Z639 77),(R (R Z4819 u78 78) u112 112),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1553,Z6178,Z1553,Z1553⟩,⟨Z2607,Z7514,Z2607,Z2607⟩,Z3596⟩,⟨⟨Z940,(R Z5036 u112 112),Z940,Z940⟩,⟨Z1815,(R (R Z6566 u30 30) u64 64),Z1815,Z1815⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z7692 u30 30),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4286 u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1154,Z5540,Z1154,Z1154⟩,⟨Z2143,(R Z6883 u64 64),Z2143,Z2143⟩,(R u124 Z3090 124)⟩,⟨⟨(R u65 Z422 65),(R Z4734 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R Z5859 u120 120),Z1328,Z1328⟩,⟨Z2367,(R Z7129 u30 30),Z2367,Z2367⟩,Z3380⟩,⟨⟨(R u16 Z715 16),(R Z4863 u78 78),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1569,(R Z6362 u30 30),Z1569,Z1569⟩,⟨Z2659,(R Z7585 u111 111),Z2659,Z2659⟩,Z3647⟩,⟨⟨(R u4 Z987 4),Z5087,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),Z6646,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2847 117),(R (R Z7731 u64 64) u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4032 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1058 117),(R Z5228 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6725,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u121 Z2934 121),(R Z7759 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z254 u38 38),(R Z4562 u112 112),(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1181,Z5723,Z1181,Z1181⟩,⟨Z2185,(R Z6989 u111 111),Z2185,Z2185⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u27 Z512 27),(R Z4763 u78 78),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z6026 u64 64),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2459,(R Z7214 u64 64),Z2459,Z2459⟩,Z3475⟩,⟨⟨(R u65 Z840 65),(R Z4896 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z6454 u30 30),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2722 53),(R Z7648 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4118,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1105,(R Z5296 u112 112),Z1105,Z1105⟩,⟨(R (R Z2024 u101 101) u111 111),Z6818,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7807 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z327,(R Z4655 u112 112),Z327,Z327⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5775 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2223,(R Z7033 u64 64),Z2223,Z2223⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z561 4),(R Z4788 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u77 Z1487 77),Z6122,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2574,(R Z7262 u111 111),Z2574,Z2574⟩,Z3550⟩,⟨⟨Z899,(R Z4972 u112 112),Z899,Z899⟩,⟨Z1773,Z6518,Z1773,Z1773⟩,⟨Z2753,Z7673,Z2753,Z2753⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4226 u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1125,(R Z5398 u112 112),Z1125,Z1125⟩,⟨(R u121 Z2112 121),(R Z6846 u30 30),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z7850 u64 64) u111 111),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4692,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,(R Z5838 u112 112),Z1302,Z1302⟩,⟨(R Z2268 u60 60),Z7112,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3341⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R Z4824 u78 78),(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨(R u32 Z1557 32),(R Z6194 u30 30),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2611,(R (R Z7528 u30 30) u111 111),Z2611,Z2611⟩,Z3617⟩,⟨⟨Z966,(R Z5041 u112 112),Z966,Z966⟩,⟨(R u4 Z1822 4),(R Z6598 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2809 53),Z7699,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4298 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1161,Z5550,Z1161,Z1161⟩,⟨Z2151,Z6904,Z2151,Z2151⟩,(R u124 Z3094 124)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4741 u78 78),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1334,(R Z5871 u120 120),Z1334,Z1334⟩,⟨(R u102 Z2391 102),(R (R Z7134 u30 30) u111 111),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3386⟩,⟨⟨(R u77 Z745 77),(R (R Z4869 u78 78) u112 112),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1594,Z6386,Z1594,Z1594⟩,⟨Z2663,Z7599,Z2663,Z2663⟩,Z3691⟩,⟨⟨(R u68 Z1002 68),(R Z5144 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R Z6662 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2880 u64 64),(R Z7736 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z3982 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3996 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),(R Z5172 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1962 102),Z6682,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2885 u64 64),(R Z7743 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z182 1),Z4398,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1166,(R (R Z5568 u112 112) u120 120),Z1166,Z1166⟩,⟨Z2163,Z6913,Z2163,Z2163⟩,(R u124 Z3099 124)⟩,⟨⟨Z461,(R (R Z4747 u78 78) u120 120),Z461,Z461⟩,⟨Z1339,Z5978,Z1339,Z1339⟩,⟨Z2410,Z7141,Z2410,Z2410⟩,Z3418⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R Z4875 u78 78),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6410 u30 30),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2672,(R Z7633 u30 30),Z2672,Z2672⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4048 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,Z5266,Z1070,Z1070⟩,⟨Z1981,Z6736,Z1981,Z1981⟩,⟨(R u121 Z2943 121),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z281,(R Z4574 u120 120),Z281,Z281⟩,⟨Z1189,(R Z5743 u120 120),Z1189,Z1189⟩,⟨Z2190,(R Z6996 u30 30),Z2190,Z2190⟩,Z3197⟩,⟨⟨(R Z540 u91 91),(R Z4770 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6070,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u16 Z2469 16),Z7232,(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3495⟩,⟨⟨Z859,Z4904,Z859,Z859⟩,⟨(R Z1735 u38 38),Z6470,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u53 Z2729 53),(R Z7657 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3778⟩⟩,⟨⟨⟨Z88,Z4150,Z88,Z88⟩,⟨Z1114,(R Z5308 u120 120),Z1114,Z1114⟩,⟨Z2030,(R Z6826 u111 111),Z2030,Z2030⟩,⟨(R u121 Z2979 121),(R Z7832 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z333,(R (R Z4660 u112 112) u120 120),Z333,Z333⟩,⟨(R u57 Z1242 57),(R Z5785 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2236 u111 111),Z7049,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3246⟩,⟨⟨(R u68 Z580 68),(R Z4794 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1535,Z6142,Z1535,Z1535⟩,⟨Z2583,(R Z7287 u111 111),Z2583,Z2583⟩,Z3574⟩,⟨⟨Z914,Z5006,Z914,Z914⟩,⟨Z1790,(R Z6538 u30 30),Z1790,Z1790⟩,⟨(R u53 Z2760 53),(R Z7679 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4246,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1134,Z5407,Z1134,Z1134⟩,⟨(R u121 Z2123 121),(R Z6862 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z379 68),(R Z4713 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1316,(R Z5845 u112 112),Z1316,Z1316⟩,⟨(R Z2290 u112 112),Z7120,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3357⟩,⟨⟨Z670,(R Z4854 u78 78),Z670,Z670⟩,⟨(R u32 Z1562 32),Z6218,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2639,(R Z7566 u64 64),Z2639,Z2639⟩,Z3635⟩,⟨⟨(R u4 Z973 4),(R Z5052 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),(R Z6618 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2820 53),(R Z7717 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4015 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1018,Z5186,Z1018,Z1018⟩,⟨(R u102 Z1966 102),(R Z6698 u64 64),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z2920 57),(R Z7749 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z4418,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1174,Z5576,Z1174,Z1174⟩,⟨Z2175,Z6973,Z2175,Z2175⟩,(R u124 Z3103 124)⟩,⟨⟨(R Z487 u78 78),(R Z4752 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u27 Z1347 27),Z5998,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2420,(R Z7157 u64 64),Z2420,Z2420⟩,Z3425⟩,⟨⟨(R u16 Z771 16),(R (R Z4887 u78 78) u112 112),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6426,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u124 Z2694 124),Z7641,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4080,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z5275,Z1095,Z1095⟩,⟨Z1995,(R Z6745 u111 111),Z1995,Z1995⟩,⟨(R u57 Z2951 57),(R Z7784 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z303,Z4586,Z303,Z303⟩,⟨(R u32 Z1197 32),(R Z5754 u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2204,(R Z7008 u64 64),Z2204,Z2204⟩,Z3203⟩,⟨⟨(R Z545 u91 91),(R (R Z4777 u78 78) u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1471 u13 13) u30 30),Z6086,(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7247 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3527⟩,⟨⟨Z885,Z4928,Z885,Z885⟩,⟨(R u102 Z1744 102),(R Z6490 u64 64),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u117 Z2737 117),Z7665,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4182,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1118,(R Z5336 u120 120),Z1118,Z1118⟩,⟨(R Z2052 u38 38),Z6833,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2999,(R Z7837 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z341 4),(R Z4671 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R (R Z5798 u112 112) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2240 u111 111),Z7091,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u68 Z592 68),(R Z4815 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6158 u111 111),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2601,(R Z7502 u30 30),Z2601,Z2601⟩,Z3591⟩,⟨⟨(R u27 Z922 27),(R Z5017 u120 120),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1808,(R Z6554 u30 30),Z1808,Z1808⟩,⟨(R u117 Z2786 117),(R (R Z7686 u64 64) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4270,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1150,Z5417,Z1150,Z1150⟩,⟨Z2136,(R Z6878 u111 111),Z2136,Z2136⟩,(R u124 Z3087 124)⟩,⟨⟨(R u65 Z415 65),(R Z4720 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R Z5852 u112 112),Z1322,Z1322⟩,⟨Z2360,Z7126,Z2360,Z2360⟩,Z3375⟩,⟨⟨(R u16 Z712 16),(R Z4859 u78 78),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R u27 Z1566 27),Z6350,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2648,(R Z7575 u111 111),Z2648,Z2648⟩,Z3642⟩,⟨⟨(R u4 Z982 4),(R Z5066 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),Z6634,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2844 117),Z7728,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4027 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1038 53),(R Z5201 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6714,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u121 Z2930 121),(R (R Z7756 u30 30) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z249,Z4530,Z249,Z249⟩,⟨Z1178,(R Z5713 u120 120),Z1178,Z1178⟩,⟨Z2180,(R Z6981 u64 64),Z2180,Z2180⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z492 u78 78),(R Z4759 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u27 Z1364 27),Z6014,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2426,(R Z7169 u64 64),Z2426,Z2426⟩,Z3470⟩,⟨⟨(R u16 Z780 16),(R Z4892 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u1 Z1663 1),(R Z6446 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2707 124),(R Z7645 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3753⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4106 u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1102 u30 30),(R Z5292 u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2010,Z6760,Z2010,Z2010⟩,⟨(R u57 Z2955 57),Z7801,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z315,(R Z4650 u112 112),Z315,Z315⟩,⟨Z1209,(R (R Z5770 u112 112) u120 120),Z1209,Z1209⟩,⟨Z2215,(R Z7028 u111 111),Z2215,Z2215⟩,Z3211⟩,⟨⟨(R u4 Z555 4),(R Z4782 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u77 Z1479 77),Z6102,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7252 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3536⟩,⟨⟨Z890,(R Z4945 u112 112),Z890,Z890⟩,⟨Z1762,Z6506,Z1762,Z1762⟩,⟨(R u117 Z2745 117),(R Z7670 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4198,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1122,(R Z5378 u120 120),Z1122,Z1122⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6843 u30 30),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z3013 57),(R Z7843 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z4678 u120 120),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1288,(R Z5807 u120 120),Z1288,Z1288⟩,⟨Z2264,(R Z7108 u30 30),Z2264,Z2264⟩,Z3331⟩,⟨⟨(R u109 (R u77 Z640 77) 109),(R Z4820 u78 78),(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z6182,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2608,(R Z7522 u30 30),Z2608,Z2608⟩,Z3613⟩,⟨⟨Z950,(R Z5037 u112 112),Z950,Z950⟩,⟨Z1816,Z6570,Z1816,Z1816⟩,⟨Z2806,(R (R Z7694 u30 30) u111 111),Z2806,Z2806⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4290,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1157,(R Z5544 u112 112),Z1157,Z1157⟩,⟨Z2145,Z6884,Z2145,Z2145⟩,(R u124 Z3091 124)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4735 u78 78),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1329,(R Z5864 u120 120),Z1329,Z1329⟩,⟨(R u109 (R u102 Z2379 102) 109),(R Z7131 u30 30),(R u109 (R u102 Z2379 102) 109),(R u109 (R u102 Z2379 102) 109)⟩,Z3382⟩,⟨⟨Z723,(R (R Z4864 u78 78) u120 120),Z723,Z723⟩,⟨(R u27 Z1571 27),Z6370,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2660,Z7586,Z2660,Z2660⟩,Z3651⟩,⟨⟨(R u4 Z989 4),Z5105,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),(R Z6650 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2848 117),(R Z7732 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z3977 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4034 u78 78) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1059 117),Z5229,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6726,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u121 Z2936 121),(R (R Z7760 u30 30) u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u102 Z258 102),(R Z4563 u112 112),(R u102 Z258 102),(R u102 Z258 102)⟩,⟨Z1182,(R Z5733 u112 112),Z1182,Z1182⟩,⟨Z2186,(R Z6991 u64 64),Z2186,Z2186⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z515,(R (R Z4764 u78 78) u120 120),Z515,Z515⟩,⟨(R u32 (R u27 Z1399 27) 32),Z6030,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R u16 Z2461 16),Z7220,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3488⟩,⟨⟨(R u65 Z845 65),(R Z4897 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1706 u101 101),(R Z6455 u30 30),(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨(R u53 Z2723 53),(R (R Z7649 u30 30) u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4122,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1107,(R Z5297 u112 112),Z1107,Z1107⟩,⟨(R (R Z2025 u101 101) u111 111),(R Z6819 u30 30),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R (R Z7816 u64 64) u111 111),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z328,(R Z4656 u112 112),Z328,Z328⟩,⟨(R (R Z1233 u96 96) u120 120),Z5778,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2224,(R (R Z7035 u64 64) u111 111),Z2224,Z2224⟩,(R Z3235 u64 64)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4789 u78 78),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u77 Z1490 77),Z6126,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨Z2575,(R Z7264 u64 64),Z2575,Z2575⟩,Z3563⟩,⟨⟨Z901,(R Z4975 u120 120),Z901,Z901⟩,⟨Z1782,(R Z6522 u111 111),Z1782,Z1782⟩,⟨(R u53 Z2754 53),(R Z7675 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4230,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1126,(R (R Z5399 u112 112) u120 120),Z1126,Z1126⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z6847 u30 30) u64 64),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7852 u64 64) u111 111),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4694 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1310 u30 30),(R (R Z5839 u112 112) u120 120),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 Z2271 124),(R Z7115 u111 111),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3351⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z4825 u78 78),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z6202,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2613,(R (R Z7530 u30 30) u64 64),Z2613,Z2613⟩,Z3619⟩,⟨⟨(R Z967 u91 91),(R Z5043 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1825 4),Z6602,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2810 53),(R Z7704 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4306,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1162,(R Z5552 u112 112),Z1162,Z1162⟩,⟨Z2152,Z6905,Z2152,Z2152⟩,(R u124 Z3095 124)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4742 u78 78),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1335,Z5954,Z1335,Z1335⟩,⟨Z2406,(R Z7135 u30 30),Z2406,Z2406⟩,Z3412⟩,⟨⟨Z748,(R Z4870 u78 78),Z748,Z748⟩,⟨Z1595,Z6394,Z1595,Z1595⟩,⟨Z2665,(R Z7622 u64 64),Z2665,Z2665⟩,Z3692⟩,⟨⟨(R u68 Z1004 68),(R Z5150 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),Z6666,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2881 u64 64),(R (R Z7738 u30 30) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z3984 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30973 ok30973)
