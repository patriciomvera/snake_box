import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s34560 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 1818686) (lf 90117)) (node (lf 11342766243) (lf 126452897808486) (lf 11342766243) (lf 11342766243)) (node (lf 14027399365) (lf 8412643151291691417676) (lf 14027399365) (lf 14027399365)) (node (lf 7047258185) (lf 84671790792716) (lf 7047258185) (lf 7047258185))) (node (node (lf 7379454317793767374980) (lf 3252619) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957880799342247591950) (lf 1144027563506122780) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8781587041621250719886) (lf 9372081019704308629600) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040911055) (lf 1044913185855356942) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 112159112134700) (lf 1812127763) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 123152819290156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419557713788998) (lf 124809334931478) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577781975) (lf 107762206408726) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236565) (lf 1144016568860000314) (lf 18143888236565) (lf 18143888236565)) (node (lf 12617973936) (lf 7896125296833490157620) (lf 12617973936) (lf 12617973936)) (node (lf 193520556769312) (lf 1130511271226540092) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293461) (lf 936838887815757860) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1138823) (lf 3424599) (lf 8560262142076933308496) (lf 1138823)) (node (lf 3825606697) (lf 125351036813340) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 1035940071998275660) (lf 13893197963) (lf 13893197963)) (node (lf 909411) (lf 8560081960708442816524) (lf 909411) (lf 909411))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 62125695688745) (lf 126451354222620) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901350691461298454544) (lf 1022408384273760268) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 958547) (lf 6936669407425293664276) (lf 958547) (lf 958547))) (node (node (lf 10182728842672787832836) (lf 927837189676056622) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3825639449) (lf 9371756733043346669614) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068439) (lf 1022407286104293408) (lf 135804653068439) (lf 135804653068439)) (node (lf 208915598770236) (lf 8560117997202043240474) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 14966595735) (lf 963883575726948359) (lf 14966595735) (lf 14966595735)) (node (lf 11953832472922519257092) (lf 9371909858729212428340) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1013431976714764448) (lf 15235334214) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277089) (lf 11140579366) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1220741) (lf 3473761) (lf 1220741) (lf 1220741)) (node (lf 3020251171) (lf 837768490630152220) (lf 3020251171) (lf 3020251171)) (node (lf 130306960662733) (lf 8486529207877977800782) (lf 130306960662733) (lf 130306960662733)) (node (lf 1859787) (lf 122060555780108) (lf 1859787) (lf 1859787))) (node (node (lf 9961593105863934074886) (lf 102258473926663) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12148170915) (lf 1026919677798285356) (lf 12148170915) (lf 12148170915)) (node (lf 712787) (lf 1022413881966198798) (lf 712787) (lf 712787)) (node (lf 2023635) (lf 990888684977258516) (lf 2023635) (lf 2023635))) (node (node (lf 1761431) (lf 927840484519739399) (lf 1761431) (lf 1761431)) (node (lf 103916399648923) (lf 7896134300734210031662) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691792317210438467608) (lf 1022408385884373028) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1148555360443678942) (lf 90170691190816) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1297089471455658008) (lf 1008923973335646294) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 56630687948871) (lf 8265060181606887161914) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644005) (lf 2056412) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244337) (lf 14765391920) (lf 3244337) (lf 3244337)))) (node (node (node (lf 598033) (lf 3457387) (lf 598033) (lf 598033)) (node (lf 33538124849165) (lf 1135009369000722460) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364581849158054887438) (lf 9298185951520720978006) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315497005) (lf 7674584203072756809742) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 126452897726492) (lf 5436088337) (lf 5436088337)) (node (lf 64324987297813) (lf 112157702848556) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443449541) (lf 1022431474555158548) (lf 16443449541) (lf 16443449541)) (node (lf 16980549861) (lf 122060555845652) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780629) (lf 927843786745823290) (lf 10805780629) (lf 10805780629)) (node (lf 68723570745373) (lf 9298185929530488422446) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353229) (lf 15235072038) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 114359947362336) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 1026943869403299936) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 9371909862027747311674) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 6493920523659648335884) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195197) (lf 990906279847919676) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 155655) (lf 3490125) (lf 8560226106682844512324) (lf 155655)) (node (lf 127005338427555) (lf 138547391594608) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 8265105227498765598796) (lf 15638077641) (lf 15638077641)) (node (lf 128108608659657) (lf 7969714092754625363980) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 131403519221927) (lf 117655261069340) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 1144039658134306916) (lf 1712209) (lf 1712209)) (node (lf 16040714415) (lf 108861181181966) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 125353386082348) (lf 12013707411) (lf 12013707411)) (node (lf 12416508055) (lf 125351842578476) (lf 12416508055) (lf 12416508055)) (node (lf 122610110882003) (lf 16845553686) (lf 122610110882003) (lf 122610110882003)) (node (lf 7047159865) (lf 14765178902) (lf 7047159865) (lf 7047159865))) (node (node (lf 33537051025429) (lf 963882479369502796) (lf 33537051025429) (lf 33537051025429)) (node (lf 103366442483872) (lf 9371864822732938641460) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025212121) (lf 138003608993852) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227927) (lf 990906278237306916) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3277145) (lf 14899871824) (lf 1335435)) (node (lf 11879653543) (lf 139646432804892) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 9372081008709192351820) (lf 44535388872717) (lf 44535388872717)) (node (lf 811051) (lf 101164465455116) (lf 811051) (lf 811051))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215841098488869093392) (lf 139646433361948) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912858316945) (lf 1130506869958737932) (lf 114912858316945) (lf 114912858316945)) (node (lf 974899) (lf 84672327663636) (lf 974899) (lf 974899))) (node (node (lf 12147957909) (lf 1008901983103090734) (lf 12147957909) (lf 12147957909)) (node (lf 1515673) (lf 8264979110216524578862) (lf 1515673) (lf 1515673)) (node (lf 9076798002144061571222) (lf 1022420480244023328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1139548161054703836) (lf 103364428267546) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14966546575) (lf 1026933973664432206) (lf 14966546575) (lf 14966546575)) (node (lf 13758931139) (lf 9298167918430513791028) (lf 13758931139) (lf 13758931139)) (node (lf 827491) (lf 124809469624400) (lf 827491) (lf 827491)) (node (lf 3227943) (lf 127554489745446) (lf 3227943) (lf 3227943)))) (node (node (node (lf 122887) (lf 3391845) (lf 122887) (lf 122887)) (node (lf 3959775243) (lf 1008905279020367900) (lf 3959775243) (lf 3959775243)) (node (lf 130305886822541) (lf 9298194954321929224270) (lf 130305886822541) (lf 130305886822541)) (node (lf 1663147) (lf 127552744914956) (lf 1663147) (lf 1663147))) (node (node (lf 13892706443) (lf 113258623778844) (lf 13892706443) (lf 13892706443)) (node (lf 1466515) (lf 918836583665713196) (lf 1466515) (lf 1466515)) (node (lf 1728707) (lf 1022431474152505358) (lf 1728707) (lf 1728707)) (node (lf 2056371) (lf 101165002326036) (lf 2056371) (lf 2056371))) (node (node (lf 3825410071) (lf 1026919677798285319) (lf 3825410071) (lf 3825410071)) (node (lf 9224218816401005428890) (lf 9371873826633658515502) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272265) (lf 1022425978070679588) (lf 15101272265) (lf 15101272265)) (node (lf 1148555360443678942) (lf 101165807632416) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1319065) (lf 1035945571099918422) (lf 1319065) (lf 1319065)) (node (lf 98531217821735768226848774) (lf 9371864826031473524794) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8707908163813707907236) (lf 2056414) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522869) (lf 990906279579484216) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384583) (lf 3375473) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651596) (lf 1008918473160097820) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609573945543) (lf 9371981935014948159574) (lf 122609573945543) (lf 122609573945543)) (node (lf 1957999) (lf 999890386271125518) (lf 1957999) (lf 1957999))) (node (node (lf 11879456911) (lf 138547391594524) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025196665124454420) (lf 1008919572671741996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443482261) (lf 15234924564) (lf 16443482261) (lf 16443482261)) (node (lf 16443547829) (lf 127553281785876) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563942553) (lf 1026922978548154426) (lf 14563942553) (lf 14563942553)) (node (lf 139100906021045) (lf 1135002771931398190) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321431) (lf 1022431476434206768) (lf 15101321431) (lf 15101321431)) (node (lf 3244301) (lf 14765260832) (lf 3244301) (lf 3244301))) (node (node (lf 125905424130211) (lf 123154362925152) (lf 125905424130211) (lf 125905424130211)) (node (lf 5973286983) (lf 9298167921729048674362) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394278) (lf 7674512144379207122956) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309887) (lf 122060556173372) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3457359) (lf 14765555780) (lf 548875)) (node (lf 1384489) (lf 1144052852743716988) (lf 1384489) (lf 1384489)) (node (lf 630859) (lf 9298122895628379537484) (lf 630859) (lf 630859)) (node (lf 1049465172316979368) (lf 6936714439023520940044) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 1071953480082866342) (lf 1035951066443415580) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 62127843434569) (lf 9372081023002843512934) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510992464) (lf 14765113358) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161207443) (lf 138547391594540) (lf 14161207443) (lf 14161207443)) (node (lf 16577257623) (lf 1135033558256893996) (lf 16577257623) (lf 16577257623)) (node (lf 135804250415303) (lf 1130506870898262042) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872483031964266987576) (lf 7674566195271317061658) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 33537319477261) (lf 1035940073407561804) (lf 33537319477261) (lf 33537319477261)) (node (lf 13356277955) (lf 8486430114392524308532) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 114355853721662) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195163) (lf 14899511332) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3440987) (lf 1818844) (lf 1597603)) (node (lf 12416524453) (lf 927837185984806940) (lf 12416524453) (lf 12416524453)) (node (lf 12249124496039062568972) (lf 963883577471844430) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941731) (lf 103363488743436) (lf 1941731) (lf 1941731))) (node (node (lf 79174300680324) (lf 126452897726469) (lf 79174300680324) (lf 79174300680324)) (node (lf 97318457376912) (lf 1026916379263352876) (lf 97318457376912) (lf 97318457376912)) (node (lf 123709085556881) (lf 124809469067276) (lf 123709085556881) (lf 123709085556881)) (node (lf 13651122103079349665842) (lf 990879888884105236) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10256777027746147745798) (lf 1135002772535476270) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33539064422427) (lf 9297996778346138517550) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777753) (lf 1022431475360464928) (lf 1777753) (lf 1777753)) (node (lf 9335178535360133824700) (lf 118757591285786) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122056529363086) (lf 1135020364721520718) (lf 122056529363086) (lf 122056529363086)) (node (lf 125907840344261) (lf 1035926877858742324) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876195) (lf 16846028880) (lf 1876195) (lf 1876195)) (node (lf 3391789) (lf 103365904662576) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1171591) (lf 3359079) (lf 1171591) (lf 1171591)) (node (lf 12550758563) (lf 1135006070465789980) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 9372081009808703979598) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389533805) (lf 81373390077966) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140973581) (lf 123151744991237) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286643) (lf 1026922976333217836) (lf 33538930286643) (lf 33538930286643)) (node (lf 14832836819) (lf 16845488142) (lf 14832836819) (lf 14832836819)) (node (lf 9224480056518695862450) (lf 103364025614356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893717) (lf 98963563118599) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504349) (lf 963865985285799982) (lf 33539064504349) (lf 33539064504349)) (node (lf 23220338762) (lf 124809469263908) (lf 23220338762) (lf 23220338762)) (node (lf 3260675) (lf 103364830920736) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 117656804786262) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 927843785336537146) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273252903) (lf 5903597691702104670220) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277113) (lf 14765457464) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384581) (lf 3482023) (lf 1384581) (lf 1384581)) (node (lf 26941189349415) (lf 1135019264605519900) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609573945487) (lf 8486529217773582450784) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584210991) (lf 999895883829346318) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940557) (lf 139646903238684) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 1144027563506122796) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098997070428668052) (lf 1022407285433204758) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 974951) (lf 90170020102166) (lf 974951) (lf 974951))) (node (node (lf 1946378259) (lf 102262098051077) (lf 1946378259) (lf 1946378259)) (node (lf 174826577149998) (lf 7600896326860307644468) (lf 174826577149998) (lf 174826577149998)) (node (lf 140202699579599) (lf 16845766704) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244303) (lf 6789194542823244169252) (lf 3244303) (lf 3244303))) (node (node (lf 8412526037914533249156) (lf 1035953267547095140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 1035930176393625658) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 82472767504396) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 14899707964) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 118760544075846) (lf 1138821)) (node (lf 7046766631) (lf 112155286667292) (lf 7046766631) (lf 7046766631)) (node (lf 13893214411) (lf 9298167931624653324364) (lf 13893214411) (lf 13893214411)) (node (lf 909421) (lf 8560027917512914272268) (lf 909421) (lf 909421))) (node (node (lf 13624270987) (lf 3441021) (lf 13624270987) (lf 13624270987)) (node (lf 1071952929991475342) (lf 1035953265466703900) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395921) (lf 1022399588180606988) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312605488242360368) (lf 6789077440436839301140) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220629) (lf 837765192095219717) (lf 1220629) (lf 1220629)) (node (lf 135252279607446) (lf 1144052852273938476) (lf 135252279607446) (lf 135252279607446)) (node (lf 122609976631447) (lf 124809469181978) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072701) (lf 90170288537626) (lf 2072701) (lf 2072701))) (node (node (lf 10805797015) (lf 1135019265209892940) (lf 10805797015) (lf 10805797015)) (node (lf 14161600707) (lf 8265105214304626065460) (lf 14161600707) (lf 14161600707)) (node (lf 123709890896033) (lf 1022431477910601798) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522845) (lf 8560081975002093977638) (lf 3522845) (lf 3522845)))) (node (node (node (lf 172037) (lf 3318163) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 1035923578652311580) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849485) (lf 8486511193479468286030) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958115) (lf 107761535320076) (lf 1958115) (lf 1958115))) (node (node (lf 1171471) (lf 98964972404764) (lf 1171471) (lf 1171471)) (node (lf 3557187603) (lf 837768490630152236) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322190992) (lf 16845471756) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007251) (lf 8560027921910960783380) (lf 2007251) (lf 2007251))) (node (node (lf 14429659287) (lf 837768495663366196) (lf 14429659287) (lf 14429659287)) (node (lf 11584834534455804051482) (lf 8265060175009817395246) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973401673) (lf 1044959918857977888) (lf 5973401673) (lf 5973401673)) (node (lf 210015244697662) (lf 127553684439066) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 53328528777241) (lf 1144027563506122759) (lf 53328528777241) (lf 53328528777241)) (node (lf 1630279) (lf 1144013269855240244) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 15235481688) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 107763951239216) (lf 3522861) (lf 3522861)))) (node (node (node (lf 139269) (lf 3506535) (lf 139269) (lf 139269)) (node (lf 24741897609229) (lf 963872580610506780) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 9298167937122211463254) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 84671925010446) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 125353251864604) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286629) (lf 1144016568389681196) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832787605) (lf 1022407285298987028) (lf 14832787605) (lf 14832787605)) (node (lf 958517) (lf 108861583835156) (lf 958517) (lf 958517))) (node (node (lf 10268893333) (lf 1144013270325116980) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860061) (lf 8486511175887282241582) (lf 68723570860061) (lf 68723570860061)) (node (lf 190221015138330) (lf 1130506871703568422) (lf 190221015138330) (lf 190221015138330)) (node (lf 3178761) (lf 107762877497376) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 1135024762902249558) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 8412679170193105797178) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777095) (lf 78074720927756) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440955) (lf 936852081955291196) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646737) (lf 3391859) (lf 1646737) (lf 1646737)) (node (lf 34637904994319) (lf 1026933971449659420) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609439662223) (lf 1035951067114553440) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735119) (lf 101164599672846) (lf 8523735119) (lf 8523735119))) (node (node (lf 7674638256168252850316) (lf 95666571690028) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702322458773) (lf 117655261069356) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587207) (lf 1022418280549646358) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798679) (lf 999902481436082198) (lf 7986798679) (lf 7986798679))) (node (node (lf 10404224881745549475850) (lf 1135009369000722437) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12685090977) (lf 837768494254080052) (lf 12685090977) (lf 12685090977)) (node (lf 1144037465621446862) (lf 1022435875017654328) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3178773) (lf 96768029491236) (lf 3178773) (lf 3178773))) (node (node (lf 10846892702916925472774) (lf 1135032459349426276) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490512069) (lf 1144016568390123578) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243881) (lf 7674539165976971395084) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162439) (lf 13959299134) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 15570108478) (lf 155653)) (node (lf 11745435815) (lf 1135033558861054054) (lf 11745435815) (lf 11745435815)) (node (lf 14564270277) (lf 927853680941187148) (lf 14564270277) (lf 14564270277)) (node (lf 7047258153) (lf 6493974566855176880140) (lf 7047258153) (lf 7047258153))) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 97318524510375) (lf 1008923970718318620) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125297806) (lf 9298194966416557129828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911023) (lf 9529966606) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422740499) (lf 117656670355500) (lf 3422740499) (lf 3422740499)) (node (lf 9002857884217955877012) (lf 1135030259721961516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419557713788950) (lf 124809469149206) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023655) (lf 108861718052886) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236557) (lf 1144016568389681159) (lf 18143888236557) (lf 18143888236557)) (node (lf 12617973920) (lf 8265060178308352278580) (lf 12617973920) (lf 12617973920)) (node (lf 193520556703776) (lf 1130517868296405052) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326229) (lf 11006361636) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204359) (lf 3490135) (lf 118761215164496) (lf 1204359)) (node (lf 7046832169) (lf 126450682658844) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 9298194953222417596492) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 96766418878476) (lf 909387) (lf 909387))) (node (node (lf 42334217674763) (lf 3383707) (lf 42334217674763) (lf 42334217674763)) (node (lf 62125695688721) (lf 1135033558256893980) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901350691461164236816) (lf 1022413881831981068) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958515) (lf 7674539170375017906196) (lf 958515) (lf 958515))) (node (node (lf 10182836929063844724740) (lf 963865983540641797) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1405154423310975000) (lf 7527109347266800336942) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 135804116066455) (lf 1022408385615937568) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436585663037500) (lf 101165404979226) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14966595727) (lf 963883579015348302) (lf 14966595727) (lf 14966595727)) (node (lf 97926681079912863791333380) (lf 8412724202890844700724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714698912) (lf 16845946950) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195173) (lf 108862791794726) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1351813) (lf 3490145) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 918833285130780700) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301325) (lf 9298185947122674466894) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859755) (lf 1044956069225103372) (lf 1859755) (lf 1859755))) (node (node (lf 11745239183) (lf 102263641554972) (lf 11745239183) (lf 11745239183)) (node (lf 12148170899) (lf 98963563118636) (lf 12148170899) (lf 12148170899)) (node (lf 680003) (lf 1130506870092955662) (lf 680003) (lf 680003)) (node (lf 2023603) (lf 96766955749396) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 963869285229969460) (lf 1253401) (lf 1253401)) (node (lf 1126003273486450858) (lf 8265069182209072152622) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101272279) (lf 1022413883442593828) (lf 15101272279) (lf 15101272279)) (node (lf 140204511772910) (lf 91270202834976) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1297089471455658000) (lf 1026938371710943318) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 98530627489893313900199942) (lf 8486421110491804434490) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 127558584352872) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309873) (lf 14899609648) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605869320014184452) (lf 3506539) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90671650296583557193433100) (lf 1144016568389681180) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12322920481182758551566) (lf 9371972927815693402198) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980484325) (lf 8560027918612425900046) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436219409) (lf 8926396444) (lf 5436219409) (lf 5436219409)) (node (lf 93089501971846011145191444) (lf 1135019264605519916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564237461) (lf 1022435872601735188) (lf 14564237461) (lf 14564237461)) (node (lf 2072821) (lf 14765162516) (lf 2072821) (lf 2072821))) (node (node (lf 12416393365) (lf 927843786880041018) (lf 12416393365) (lf 12416393365)) (node (lf 11658617006051033448476) (lf 1035923579323858990) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 138553499295948) (lf 1022418282294476848) (lf 138553499295948) (lf 138553499295948)) (node (lf 3326217) (lf 118757993938976) (lf 3326217) (lf 3326217))) (node (node (lf 55528357437477) (lf 1035951068523839584) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 8412724206189379584058) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 6936642381429482881036) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162431) (lf 114361826410556) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548871) (lf 3359055) (lf 114362363281476) (lf 548871)) (node (lf 15503515811) (lf 138546787516423) (lf 15503515811) (lf 15503515811)) (node (lf 15638143177) (lf 8412679180088710447180) (lf 15638143177) (lf 15638143177)) (node (lf 128108608659625) (lf 990879888347234316) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1812062219) (lf 3473785) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221903) (lf 1135024762163740700) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412365) (lf 9372081021903331885156) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144045712428351662) (lf 7969930266636251168782) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14161191059) (lf 126452763508780) (lf 14161191059) (lf 14161191059)) (node (lf 16577405095) (lf 1135032458745249836) (lf 16577405095) (lf 16577405095)) (node (lf 122610110881991) (lf 1022405086678351898) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693418338862825560) (lf 14899396630) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 33537051025421) (lf 1008918475643289676) (lf 33537051025421) (lf 33537051025421)) (node (lf 1597507) (lf 7896134304032744914996) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 1044959920737026108) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277079) (lf 114360215797796) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3342681) (lf 127557308317776) (lf 1597579)) (node (lf 12416524455) (lf 810743593928343580) (lf 12416524455) (lf 12416524455)) (node (lf 59928551661581) (lf 8265105228598277226574) (lf 59928551661581) (lf 59928551661581)) (node (lf 614443) (lf 7969840193544191967244) (lf 614443) (lf 614443))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795094032) (lf 1144052852273938460) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573321) (lf 1022425976460066828) (lf 123709085573321) (lf 123709085573321)) (node (lf 811091) (lf 6789122476433113088020) (lf 811091) (lf 811091))) (node (node (lf 810731505810817156) (lf 1026916381478387758) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622761) (lf 8412553062806469427246) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 1130506871300915232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1139548161054703804) (lf 120956614328346) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14966513807) (lf 1035941172919189582) (lf 14966513807) (lf 14966513807)) (node (lf 125907840311491) (lf 9371954894725486215220) (lf 125907840311491) (lf 125907840311491)) (node (lf 843875) (lf 1044959922079203408) (lf 843875) (lf 843875)) (node (lf 3260711) (lf 8560118009296671146032) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 1026919677798285340) (lf 11745452195) (lf 11745452195)) (node (lf 130306960629901) (lf 9371981930616901648462) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023323630321834) (lf 7674512145478718750734) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13892968591) (lf 113258757996572) (lf 13892968591) (lf 13892968591)) (node (lf 12550824099) (lf 927843783054671916) (lf 12550824099) (lf 12550824099)) (node (lf 1728659) (lf 1022435872199081998) (lf 1728659) (lf 1728659)) (node (lf 1859795) (lf 990895282047123476) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 1035926879268028468) (lf 5972893719) (lf 5972893719)) (node (lf 1126002723126591642) (lf 8265105211006091182126) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272217) (lf 936838889090973732) (lf 15101272217) (lf 15101272217)) (node (lf 3162371) (lf 7969840204539308245024) (lf 3162371) (lf 3162371))) (node (node (lf 1319057) (lf 117655261069317) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 7896134307331279798330) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003056068993060733092) (lf 15571116136) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178809) (lf 114361557975096) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646727) (lf 3408241) (lf 1646727) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 1026932871938015260) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131405666967751) (lf 1135024762163953750) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 8560036925811680657422) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940559) (lf 138546786828295) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740181) (lf 1026933971449659436) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854691524) (lf 16845537300) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007221) (lf 6789122477532624715798) (lf 2007221) (lf 2007221))) (node (node (lf 14564139161) (lf 1026922978682372154) (lf 14564139161) (lf 14564139161)) (node (lf 16980091061) (lf 1144009971320356910) (lf 16980091061) (lf 16980091061)) (node (lf 140202833862863) (lf 124809335144496) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260685) (lf 14899478560) (lf 3260685) (lf 3260685))) (node (node (lf 125906229436579) (lf 1135030260326170720) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 9371954898024021098554) (lf 7047028807) (lf 7047028807)) (node (lf 8781695141208057757862) (lf 990873291277369356) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3350935) (lf 1044956072446328892) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3490127) (lf 14899773508) (lf 286739)) (node (lf 2751782949) (lf 95660598984732) (lf 2751782949) (lf 2751782949)) (node (lf 647243) (lf 9371909871923351961676) (lf 647243) (lf 647243)) (node (lf 1049465172316979368) (lf 7231862344203410636812) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 123152819290140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192783) (lf 1144052852273938544) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 14899331086) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013756563) (lf 139646903238700) (lf 12013756563) (lf 12013756563)) (node (lf 101167016493206) (lf 1144040757645852716) (lf 101167016493206) (lf 101167016493206)) (node (lf 119311441649815) (lf 1022425977399590938) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072827) (lf 7969714100451206758426) (lf 2072827) (lf 2072827))) (node (node (lf 33537050976269) (lf 112157702848517) (lf 33537050976269) (lf 33537050976269)) (node (lf 13624713411) (lf 927840486801653812) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 811070) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277083) (lf 127554355527716) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 15571058792) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 963865983540641820) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301387) (lf 9298122896727891165262) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056429) (lf 936825693676224524) (lf 2056429) (lf 2056429))) (node (node (lf 918813498284261508) (lf 9060057116) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 95665028186156) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 1044959917515800588) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023669) (lf 8560009907512451268628) (lf 2023669) (lf 2023669))) (node (node (lf 1252047977019793414) (lf 1144009971319816197) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 34638576115739) (lf 9371783754641110941742) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287348809) (lf 1022435873407041568) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089087) (lf 122060555894810) (lf 2089087) (lf 2089087))) (node (node (lf 122056529330318) (lf 1135020364117164039) (lf 122056529330318) (lf 122056529330318)) (node (lf 15369576645) (lf 9298194940028278063156) (lf 15369576645) (lf 15369576645)) (node (lf 1892579) (lf 124809335472216) (lf 1892579) (lf 1892579)) (node (lf 3440941) (lf 11811668016) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 1144013269854748700) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 8412724221582542372950) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 7305586271203111387150) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731791) (lf 123151744991239) (lf 2214731791) (lf 2214731791)) (node (lf 31339638579237) (lf 1035930175722176556) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564352197) (lf 1022399588717477908) (lf 14564352197) (lf 14564352197)) (node (lf 2007157) (lf 120956211675156) (lf 2007157) (lf 2007157))) (node (node (lf 3825475609) (lf 98965107114036) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 9298122879135705120814) (lf 68723570860085) (lf 68723570860085)) (node (lf 23220338714) (lf 1044959919126413348) (lf 23220338714) (lf 23220338714)) (node (lf 3416479) (lf 122056528609312) (lf 3416479) (lf 3416479))) (node (node (lf 2617548835) (lf 1135024762163740677) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 9298086856935755857978) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798918) (lf 6493893502061884063756) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309881) (lf 1044957171689521208) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646725) (lf 3506545) (lf 1646725) (lf 1646725)) (node (lf 26941189349391) (lf 1144026463994478620) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405666967695) (lf 1026943867859796064) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735143) (lf 8560081961807954444302) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879587985) (lf 139646432673799) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447573) (lf 1008923970718318636) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269451923604) (lf 1022408384944848918) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 974935) (lf 96767089967126) (lf 974935) (lf 974935))) (node (node (lf 3959660571) (lf 102263507779642) (lf 3959660571) (lf 3959660571)) (node (lf 174830805049402) (lf 7896044232040197341236) (lf 174830805049402) (lf 174830805049402)) (node (lf 14967038159) (lf 1130506872911527992) (lf 14967038159) (lf 14967038159)) (node (lf 3260687) (lf 6936768495413189017636) (lf 3260687) (lf 3260687))) (node (node (lf 1026919682161262724) (lf 1035953267681312868) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973352521) (lf 9298194943326812946490) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243941) (lf 5903651734897633214476) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227973) (lf 127555966140476) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 14765572166) (lf 1204357)) (node (lf 3288670245) (lf 113254932512796) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 9371954907919625748556) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 90169349013516) (lf 893027) (lf 893027))) (node (node (lf 11476885643) (lf 3473789) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 125351842578460) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 1022401787203895308) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312604388730732592) (lf 82473304375316) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 29139004465171) (lf 837765197128482862) (lf 29139004465171) (lf 29139004465171)) (node (lf 135251876954262) (lf 7896017207143898185774) (lf 135251876954262) (lf 135251876954262)) (node (lf 118211661586583) (lf 1044959918455324698) (lf 118211661586583) (lf 118211661586583)) (node (lf 208915598835820) (lf 990888685379911706) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10805797007) (lf 1144026464464650316) (lf 10805797007) (lf 10805797007)) (node (lf 8338874188302428700867) (lf 8486466143189543338036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 1022435875957178438) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178785) (lf 96768163708966) (lf 3178785) (lf 3178785)))) (node (node (node (lf 303109) (lf 3375457) (lf 303109) (lf 303109)) (node (lf 8560118009301034123428) (lf 95665028186140) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121510062301381) (lf 1008919573745631310) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056431) (lf 108861046964236) (lf 2056431) (lf 2056431))) (node (node (lf 9961448974183116652550) (lf 98965106622492) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959840803) (lf 927840484519739436) (lf 3959840803) (lf 3959840803)) (node (lf 1008921229322158224) (lf 1022398488803180558) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007219) (lf 90169885884436) (lf 2007219) (lf 2007219))) (node (node (lf 1237139) (lf 918833288956182580) (lf 1237139) (lf 1237139)) (node (lf 11584834534455803985946) (lf 918829989012013102) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 5973401625) (lf 10738229280) (lf 5973401625) (lf 5973401625)) (node (lf 210015244632126) (lf 7231862355198526914592) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 53328528777233) (lf 1008923970718318597) (lf 53328528777233) (lf 53328528777233)) (node (lf 56630151028807) (lf 9372080995515052818484) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139018789) (lf 16846094424) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457327) (lf 108863462883376) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335877) (lf 3359083) (lf 335877) (lf 335877)) (node (lf 33538393350181) (lf 1008908577555300380) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523139655) (lf 9371954913417183887446) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315693613) (lf 6493974567954688507918) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 125351036682247) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 927853678659469356) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832836805) (lf 1022418280415428628) (lf 14832836805) (lf 14832836805)) (node (lf 8389566565) (lf 990906277163565076) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 1144013269854748679) (lf 10805780631) (lf 10805780631)) (node (lf 33538661785629) (lf 1008901981559586862) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101305037) (lf 1022425978204897318) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 108862389141536) (lf 3211529) (lf 3211529))) (node (node (lf 11476983971) (lf 1144031962022789206) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 8486466146488078221370) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 5682263784414951669772) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473723) (lf 12616974396) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384601) (lf 3424627) (lf 1384601) (lf 1384601)) (node (lf 34637770743823) (lf 1035941170838618140) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532684431) (lf 9298194964217533874272) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735087) (lf 990895281644470286) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 98964972404780) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 1135024762163740716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 1022425977131155478) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783975) (lf 103364159832086) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627475) (lf 1135009369605242938) (lf 12550627475) (lf 12550627475)) (node (lf 12685025441) (lf 9297996781644673400884) (lf 12685025441) (lf 12685025441)) (node (lf 1843297) (lf 1044959920468590648) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 990893084097576996) (lf 3195157) (lf 3195157))) (node (node (lf 88859811084653856798556166) (lf 1144039658604183652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 9372080998813587701818) (lf 14027399367) (lf 14027399367)) (node (lf 7047274569) (lf 7969687071156861091852) (lf 7047274569) (lf 7047274569)) (node (lf 3211591) (lf 120960775290942) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548869) (lf 3391821) (lf 108864805060676) (lf 548869)) (node (lf 15503532199) (lf 1144040758115811430) (lf 15503532199) (lf 15503532199)) (node (lf 15638012101) (lf 9298086866831360507980) (lf 15638012101) (lf 15638012101)) (node (lf 7584161865) (lf 6936696424625011425292) (lf 7584161865) (lf 7584161865))) (node (node (lf 1006739467) (lf 3408249) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 1026938369496236060) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125265038) (lf 9371981942711529554020) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718415) (lf 7674728318260832927758) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 123154228576300) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 1144037459110920236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511405016791359471638) (lf 1044959918186889238) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023639) (lf 114359276273686) (lf 2023639) (lf 2023639))) (node (node (lf 33537319477275) (lf 1144016568994218042) (lf 33537319477275) (lf 33537319477275)) (node (lf 12617908384) (lf 8412634130898297126964) (lf 12617908384) (lf 12617908384)) (node (lf 1585320401054597152) (lf 1130522266342981692) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162391) (lf 7674728330355460833316) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3178841) (lf 14765654096) (lf 1335431)) (node (lf 7046897705) (lf 7516553244) (lf 7046897705) (lf 7046897705)) (node (lf 44535388921869) (lf 9371981929517390020684) (lf 44535388921869) (lf 44535388921869)) (node (lf 909355) (lf 990893082486964236) (lf 909355) (lf 909355))) (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695672361) (lf 1144040757645852700) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858317001) (lf 1022418279878557708) (lf 114912858317001) (lf 114912858317001)) (node (lf 974947) (lf 990876590349172756) (lf 974947) (lf 974947))) (node (node (lf 10182836931263069331460) (lf 963865983540641799) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1515701) (lf 7600896323561772761134) (lf 1515701) (lf 1515701)) (node (lf 9076798002144061571270) (lf 1022413883174158368) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664395965) (lf 7969840201240773361690) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10403111055) (lf 1008919575154917454) (lf 10403111055) (lf 10403111055)) (node (lf 11953940559313576148996) (lf 8486511179185817124916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1013431976446263456) (lf 1022435876628267088) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227941) (lf 114360350015526) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 927840484519739420) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323533) (lf 9371972923417646891086) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056395) (lf 14765096972) (lf 2056395) (lf 2056395))) (node (node (lf 13892722831) (lf 112159112134684) (lf 13892722831) (lf 13892722831)) (node (lf 1532083) (lf 1135006070465789996) (lf 1532083) (lf 1532083)) (node (lf 679955) (lf 1022425976594284558) (lf 679955) (lf 679955)) (node (lf 2056419) (lf 990893083023835156) (lf 2056419) (lf 2056419))) (node (node (lf 1677910037) (lf 1008905281503756340) (lf 1677910037) (lf 1677910037)) (node (lf 1126003273486450842) (lf 927837188266770478) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564384969) (lf 1022418281489170468) (lf 14564384969) (lf 14564384969)) (node (lf 140204511772894) (lf 96767761055776) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 1297089471455625232) (lf 1026938371845161046) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98531217785703672605851654) (lf 918836586081779770) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 1818723) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424565) (lf 127555160834096) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187975) (lf 3539307) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 927853678659469340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920480632667160590) (lf 1035945569556414550) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906676941) (lf 90169483231246) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956877) (lf 9060614172) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 1144026463994478636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449493) (lf 124809469132820) (lf 16443449493) (lf 16443449493)) (node (lf 16980549813) (lf 1044957169273602068) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877013) (lf 963872583899070522) (lf 14563877013) (lf 14563877013)) (node (lf 12685107381) (lf 9298194936729743179822) (lf 12685107381) (lf 12685107381)) (node (lf 123710025162959) (lf 1022425978875985968) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178765) (lf 122060555943968) (lf 3178765) (lf 3178765))) (node (node (lf 55528894341157) (lf 1035951068658057312) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 8486511182484352008250) (lf 4899528773) (lf 4899528773)) (node (lf 135805189808295) (lf 666609714825691148) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244351) (lf 990910677894496316) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 155659) (lf 3408207) (lf 8560262135479863541828) (lf 155659)) (node (lf 15503581351) (lf 139646903238768) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 8486466156383682871372) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 8560009903114404757516) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 1144031961552699420) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434573) (lf 1135033558256975974) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695761) (lf 114358739402766) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403111059) (lf 8926396460) (lf 10403111059) (lf 10403111059)) (node (lf 16577405079) (lf 1144039658134208556) (lf 16577405079) (lf 16577405079)) (node (lf 135804653084887) (lf 1022418280818081818) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693418338862825528) (lf 127553416003606) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 18143888187405) (lf 1026932871938015237) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 8265069185507607035956) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212065) (lf 15235252284) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293463) (lf 1044956070835716132) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3359067) (lf 14765719640) (lf 1335443)) (node (lf 15637749927) (lf 837765192095219740) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386436) (lf 8412679181188222074958) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13355938164704931299370) (lf 990895281510252556) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702697) (lf 837765192095219756) (lf 11879702697) (lf 11879702697)) (node (lf 123709085573265) (lf 1022431474018287628) (lf 123709085573265) (lf 123709085573265)) (node (lf 811059) (lf 6936696429023057936404) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 1035923580733145134) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 8486340039101441851438) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 124805307678752) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1139548161054572732) (lf 10335272986) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 87971266216078) (lf 113258624057422) (lf 87971266216078) (lf 87971266216078)) (node (lf 15369543875) (lf 1026919678603984948) (lf 15369543875) (lf 15369543875)) (node (lf 811075) (lf 13959454800) (lf 811075) (lf 811075)) (node (lf 3309863) (lf 101166881374256) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 1035926877187244060) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 1135020364117442638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 990873291411587086) (lf 1941613) (lf 1941613))) (node (node (lf 7600842263877932630150) (lf 117656670355484) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 963872580610506796) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 1044959917650018318) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 999902481301864468) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 98963563118597) (lf 2214797333) (lf 2214797333)) (node (lf 1548349) (lf 8412679163596036030510) (lf 1548349) (lf 1548349)) (node (lf 1008925627905540248) (lf 1022431475628900388) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195139) (lf 990895282852429856) (lf 3195139) (lf 3195139))) (node (node (lf 1843361) (lf 117656670568534) (lf 1843361) (lf 1843361)) (node (lf 127007486189767) (lf 8265069188806141919290) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074083391570215076) (lf 16846225512) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211577) (lf 118759604551736) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1187973) (lf 3441009) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307602444) (lf 1035940071326973980) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858267791) (lf 1144031961552912470) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 91268994875406) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715085) (lf 138547525812252) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995749) (lf 113257214492716) (lf 103915996995749) (lf 103915996995749)) (node (lf 990910679371776148) (lf 1022401787874983958) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2023543) (lf 7969714098252183502870) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161576596) (lf 1035930177802911802) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138551150198964) (lf 9372080992216517935150) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101321423) (lf 1044959919931719728) (lf 15101321423) (lf 15101321423)) (node (lf 3162383) (lf 127554087092256) (lf 3162383) (lf 3162383))) (node (node (lf 810740302977712260) (lf 1135030260460388448) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416069) (lf 1026922977138868282) (lf 5436416069) (lf 5436416069)) (node (lf 9076843046387410583718) (lf 8559955859918876213260) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3547567) (lf 14765490236) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3178833) (lf 127556503011396) (lf 548883)) (node (lf 3288670247) (lf 98959536521244) (lf 3288670247) (lf 3288670247)) (node (lf 614467) (lf 8412724216084984234060) (lf 614467) (lf 614467)) (node (lf 128108541313192) (lf 990882087370522636) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10403045515) (lf 3391869) (lf 10403045515) (lf 10403045515)) (node (lf 1071953480082866318) (lf 1135030259721961500) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 62127843434513) (lf 1022395190134030348) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225344864161882050265136) (lf 127552879132686) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14161240211) (lf 810743599364210734) (lf 14161240211) (lf 14161240211)) (node (lf 135252279705766) (lf 138546787516460) (lf 135252279705766) (lf 135252279705766)) (node (lf 135804250415255) (lf 1022431474957811738) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089211) (lf 990879889286758426) (lf 2089211) (lf 2089211))) (node (node (lf 10478020867438799962124) (lf 112159112429644) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14161584323) (lf 9298086853637220974644) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961617) (lf 15235317828) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375389) (lf 6789194543922755797030) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3490139) (lf 15571075176) (lf 1089541)) (node (lf 12416589993) (lf 1008901980485435420) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082829) (lf 9371909873022863589454) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 120955674804236) (lf 1941707) (lf 1941707))) (node (node (lf 112159649513604) (lf 95666437472284) (lf 112159649513604) (lf 112159649513604)) (node (lf 3959857203) (lf 1135002771930857516) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 9396051980) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056437) (lf 87970862596116) (lf 2056437) (lf 2056437))) (node (node (lf 1252047976952643590) (lf 1144009971790233646) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 34638576050203) (lf 7600977388355065577518) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288983) (lf 124809335013408) (lf 6510288983) (lf 6510288983)) (node (lf 210015244697710) (lf 14765211674) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 122056126677134) (lf 1144027563506122757) (lf 122056126677134) (lf 122056126677134)) (node (lf 15369609413) (lf 9371981916323250487348) (lf 15369609413) (lf 15369609413)) (node (lf 1859779) (lf 124809469689944) (lf 1859779) (lf 1859779)) (node (lf 3457325) (lf 7674728336952530599984) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 837765199679471754) (lf 918836583665713180) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854107422429315212) (lf 8486511197877514797142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 82472901722126) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473615) (lf 123154362794012) (lf 3288473615) (lf 3288473615)) (node (lf 31339638579221) (lf 102262098051116) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564352149) (lf 1022401787740766228) (lf 14564352149) (lf 14564352149)) (node (lf 1024117) (lf 9932619796) (lf 1024117) (lf 1024117))) (node (node (lf 5972959257) (lf 1135006071070359604) (lf 5972959257) (lf 5972959257)) (node (lf 33539064438813) (lf 9371909855430677545006) (lf 33539064438813) (lf 33539064438813)) (node (lf 23220273178) (lf 15235055652) (lf 23220273178) (lf 23220273178)) (node (lf 3514795) (lf 7674728328156437577760) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 1135024762768031830) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 9371873833230728282170) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 7674485122781442850828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359035) (lf 14899675192) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253521) (lf 3539313) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 963883575726948380) (lf 34637904994343) (lf 34637904994343)) (node (lf 113813078204559) (lf 9298185957018279116896) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927759) (lf 96766553096206) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027071633) (lf 139647037456412) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 1026938369496236076) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269854576788) (lf 1130494776001740822) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8523800679) (lf 101165136543766) (lf 8523800679) (lf 8523800679))) (node (node (lf 3959644179) (lf 102262098051079) (lf 3959644179) (lf 3959644179)) (node (lf 174830805049390) (lf 8264979113515059462196) (lf 174830805049390) (lf 174830805049390)) (node (lf 17114587351) (lf 1022425979412856888) (lf 17114587351) (lf 17114587351)) (node (lf 3293455) (lf 7674638258362913259556) (lf 3293455) (lf 3293455))) (node (node (lf 1026919682362613892) (lf 125353251962980) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047094345) (lf 9371981919621785370682) (lf 7047094345) (lf 7047094345)) (node (lf 7047274597) (lf 6493947545257412608012) (lf 7047274597) (lf 7047274597)) (node (lf 3260741) (lf 120959567183934) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 14899789894) (lf 1335429)) (node (lf 3825541157) (lf 117653515894812) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 8486529206778466173004) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 7674638245168773726220) (lf 893003) (lf 893003))) (node (node (lf 13624369291) (lf 3506557) (lf 13624369291) (lf 13624369291)) (node (lf 26941189365801) (lf 1135032458745249820) (lf 26941189365801) (lf 26941189365801)) (node (lf 101553310987325458780586000) (lf 1022405085738827788) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974965) (lf 5903651739295679725588) (lf 974965) (lf 974965))) (node (node (lf 29139004497941) (lf 837765192095219719) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 810743597954924590) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 15234973722) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436585663037500) (lf 96767358402586) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14966595739) (lf 963883575726948357) (lf 14966595739) (lf 14966595739)) (node (lf 1613893) (lf 963869283820683316) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 124809469542470) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211553) (lf 8560118003799113007142) (lf 3211553) (lf 3211553)))) (node (node (node (lf 565253) (lf 3408225) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 1135002771930857500) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 9298167932724164952142) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958091) (lf 114358605185036) (lf 1958091) (lf 1958091))) (node (node (lf 9961593089371192508422) (lf 102258473926661) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482931) (lf 963869282075574316) (lf 1482931) (lf 1482931)) (node (lf 1008921229187940496) (lf 1022401787338113038) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056439) (lf 91269397528596) (lf 2056439) (lf 2056439))) (node (node (lf 14429642899) (lf 927840484519739397) (lf 14429642899) (lf 14429642899)) (node (lf 11584825526706189451290) (lf 9298077843139431333934) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510288969) (lf 15235022880) (lf 6510288969) (lf 6510288969)) (node (lf 1720444884563640382) (lf 990882088712699936) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1297054836503805968) (lf 1008923973201428566) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 56630687899719) (lf 7600977394952135344186) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280644) (lf 127558584336488) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178801) (lf 114361021104176) (lf 3178801) (lf 3178801)))) (node (node (node (lf 204817) (lf 3391851) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 1026922976333217820) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 8486529212276024311894) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 7674566188674247294990) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957261) (lf 125353386082332) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 963882476215304236) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443482329) (lf 1130506870495608852) (lf 16443482329) (lf 16443482329)) (node (lf 8389566517) (lf 114359142055956) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393367) (lf 918836587491065914) (lf 12416393367) (lf 12416393367)) (node (lf 68723570810925) (lf 9298167915131978907694) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980386013) (lf 1022431475763118118) (lf 16980386013) (lf 16980386013)) (node (lf 3227913) (lf 7969930276531855818784) (lf 3227913) (lf 3227913))) (node (node (lf 12013887651) (lf 1026943867054456837) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 963872582355566650) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288199) (lf 5903624713299868942348) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506491) (lf 107764756545596) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646745) (lf 3473779) (lf 1646745) (lf 1646745)) (node (lf 34637770711055) (lf 113257214492700) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297862) (lf 1135030259722092640) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449731119) (lf 8560136005003482988558) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 102263507337260) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1144031961552699436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 1022431474689376278) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 120956345892886) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627467) (lf 1135009369739460666) (lf 12550627467) (lf 12550627467)) (node (lf 12416589985) (lf 9371783757939645825076) (lf 12416589985) (lf 12416589985)) (node (lf 53332287299617) (lf 15235219512) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227925) (lf 8560118002699601379364) (lf 3227925) (lf 3227925))) (node (node (lf 10847144904496058220550) (lf 1144039658738401380) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270279) (lf 7896134317226884448332) (lf 14564270279) (lf 14564270279)) (node (lf 7047274537) (lf 990876589812301836) (lf 7047274537) (lf 7047274537)) (node (lf 3227975) (lf 14496235582) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 7969930296323065118788) (lf 90119)) (node (lf 11745419427) (lf 138546787516421) (lf 11745419427) (lf 11745419427)) (node (lf 14564335817) (lf 9371873843126332932172) (lf 14564335817) (lf 14564335817)) (node (lf 7584161833) (lf 7674566187574735667212) (lf 7584161833) (lf 7584161833))) (node (node (lf 1812045835) (lf 3424633) (lf 1812045835) (lf 1812045835)) (node (lf 97318524477583) (lf 1035945568885194780) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092016033906830) (lf 1135032458745348196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718383) (lf 107761669537806) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403094675) (lf 125353251864620) (lf 10403094675) (lf 10403094675)) (node (lf 12416606359) (lf 1035953265466703916) (lf 12416606359) (lf 12416606359)) (node (lf 12618104419007622332438) (lf 15234940950) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852597337) (lf 118757322850326) (lf 7852597337) (lf 7852597337))) (node (node (lf 15944730714125) (lf 927853682350473292) (lf 15944730714125) (lf 15944730714125)) (node (lf 12349472928) (lf 918833287546896436) (lf 12349472928) (lf 12349472928)) (node (lf 1585320401054597152) (lf 138003474776124) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211543) (lf 7969876235535350530084) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3227993) (lf 1044957173300133968) (lf 1204363)) (node (lf 11342766245) (lf 138546786959388) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 1144026463994773580) (lf 42336231399437) (lf 42336231399437)) (node (lf 811083) (lf 8560117989505461846028) (lf 811083) (lf 811083))) (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695672337) (lf 138546787516444) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085573325) (lf 1022420478901846028) (lf 123709085573325) (lf 123709085573325)) (node (lf 974931) (lf 8559982885914686996500) (lf 974931) (lf 974931))) (node (node (lf 12147925139) (lf 963865986829303854) (lf 12147925139) (lf 12147925139)) (node (lf 1515689) (lf 7896044228741662457902) (lf 1515689) (lf 1515689)) (node (lf 8191327264458147414166) (lf 1022418281220735008) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104127525053) (lf 990895282449776666) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14966546583) (lf 1026933971449659397) (lf 14966546583) (lf 14966546583)) (node (lf 11953940561512800755716) (lf 1008905280094470196) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1013430876934635680) (lf 120960238510160) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3162407) (lf 14899527718) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (node (lf 3959775267) (lf 963869282075574300) (lf 3959775267) (lf 3959775267)) (node (lf 121509793800333) (lf 1035941171509903438) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056363) (lf 14899314700) (lf 2056363) (lf 2056363))) (node (node (lf 11745222795) (lf 112159246352412) (lf 11745222795) (lf 11745222795)) (node (lf 1466531) (lf 1144013269854748716) (lf 1466531) (lf 1466531)) (node (lf 1761491) (lf 936826794463068174) (lf 1761491) (lf 1761491)) (node (lf 2056403) (lf 8560117993903508357140) (lf 2056403) (lf 2056403))) (node (node (lf 2214797335) (lf 1026919680013271092) (lf 2214797335) (lf 2214797335)) (node (lf 1126003273486385306) (lf 9298086850338686091310) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14564384921) (lf 1022420480512458788) (lf 14564384921) (lf 14564384921)) (node (lf 140204511707358) (lf 8560118000500578123808) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 10625756950164750401552) (lf 1035945570965700694) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98531217821732469624815622) (lf 9298077849736501100602) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229092) (lf 1859806) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473717) (lf 103366441533496) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253511) (lf 3285391) (lf 1253511) (lf 1253511)) (node (lf 90673421184014633310388236) (lf 963882476215304220) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912858300559) (lf 9298194958719975735382) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484301) (lf 7674593210272011567118) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715087) (lf 138546786828293) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337364) (lf 963883575726948396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832672917) (lf 1044959918052671508) (lf 14832672917) (lf 14832672917)) (node (lf 2007269) (lf 14899380244) (lf 2007269) (lf 2007269))) (node (node (lf 12416458905) (lf 1008908580172857402) (lf 12416458905) (lf 12416458905)) (node (lf 16980091067) (lf 9371981913024715604014) (lf 16980091067) (lf 16980091067)) (node (lf 140202833862871) (lf 936845486160740400) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195149) (lf 1044956070567280672) (lf 3195149) (lf 3195149))) (node (node (lf 88253503491431971867082756) (lf 123154228707424) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 1008908578629353530) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394310) (lf 7231790286609372577804) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277119) (lf 118759872987196) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3440975) (lf 118760409858116) (lf 286731)) (node (lf 8486285992611741450374) (lf 1144052852273938437) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 963882477960216652) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542568) (lf 87970325725196) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 792729753094504590) (lf 1026943867054456860) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 53331750412361) (lf 1144040757645934694) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 118756785979406) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 9060614188) (lf 12013723795) (lf 12013723795)) (node (lf 12013854871) (lf 126451354222636) (lf 12013854871) (lf 12013854871)) (node (lf 122610110881943) (lf 1022420479841370138) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693418338862694456) (lf 6936696432321592819738) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 33537319477269) (lf 1026932874152804428) (lf 33537319477269) (lf 33537319477269)) (node (lf 5033746499) (lf 8412643138097551884340) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 16845865020) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326231) (lf 14765293604) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3391835) (lf 14899937368) (lf 1597587)) (node (lf 11879653541) (lf 918829986595848220) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386380) (lf 8486466157483194499150) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958125) (lf 8560136003903971360780) (lf 1958125) (lf 1958125))) (node (node (lf 81000834017453136398098436) (lf 125353386082309) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879702673) (lf 963865983540641836) (lf 11879702673) (lf 11879702673)) (node (lf 123709085556937) (lf 1022435872064864268) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 7674566191972782178324) (lf 679987) (lf 679987))) (node (node (lf 1252013892092182534) (lf 95666438012974) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 34638710399003) (lf 837765195719196718) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076798001593970114710) (lf 1022425977802244128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548160517701820) (lf 114359544709146) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 122056529363094) (lf 1135020364117164037) (lf 122056529363094) (lf 122056529363094)) (node (lf 13758963909) (lf 9298185932829023305780) (lf 13758963909) (lf 13758963909)) (node (lf 811043) (lf 15235416144) (lf 811043) (lf 811043)) (node (lf 3375405) (lf 8560136023695180660784) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3539301) (lf 581639) (lf 581639)) (node (lf 11745452171) (lf 98963563118620) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 1144027563506401358) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194661) (lf 8559955861018387841038) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187857) (lf 117656804573212) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 1008908577555300396) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 15234875406) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 8560136008302017871892) (lf 1728691) (lf 1728691))) (node (node (lf 3825410069) (lf 98964972896308) (lf 3825410069) (lf 3825410069)) (node (lf 33539064504365) (lf 8486466139891008454702) (lf 33539064504365) (lf 33539064504365)) (node (lf 5570650139) (lf 1022435873675477028) (lf 5570650139) (lf 5570650139)) (node (lf 3227907) (lf 8560136014899087638560) (lf 3227907) (lf 3227907))) (node (node (lf 15100813457) (lf 117655261069319) (lf 15100813457) (lf 15100813457)) (node (lf 127008023060679) (lf 8486430117691059191866) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 5460875833932270125068) (lf 1892455) (lf 1892455)) (node (lf 3227961) (lf 1044956072177893432) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253509) (lf 3457393) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 112157702848540) (lf 1433647) (lf 1433647)) (node (lf 131406606508239) (lf 9372081014206750490710) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584211023) (lf 7674638246268285353998) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456909) (lf 139646432673797) (lf 11879456909) (lf 11879456909)) (node (lf 103915996995733) (lf 1135020364117164076) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098999269854691476) (lf 1022405086409916438) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1040503) (lf 87970996813846) (lf 1040503) (lf 1040503))) (node (node (lf 1269787) (lf 1035930177937129530) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 7527109350565335220276) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114603743) (lf 15235153968) (lf 17114603743) (lf 17114603743)) (node (lf 3211535) (lf 91270471270436) (lf 3211535) (lf 3211535))) (node (node (lf 1026913085091496068) (lf 1144037459580928096) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286981) (lf 9371972912422530613306) (lf 5973286981) (lf 5973286981)) (node (lf 9076870067985174806694) (lf 81373255860236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178821) (lf 1044957171957956668) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 114362497499206) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 102258474057756) (lf 3825541159) (lf 3825541159)) (node (lf 614411) (lf 1008918474234003532) (lf 614411) (lf 614411)) (node (lf 128108407095464) (lf 999889286625263628) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 1071953480082833550) (lf 1144037459110920220) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 62128917192781) (lf 1022398488668962828) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 5903633724897170210836) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7748434236364146507923) (lf 810743599498428462) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135252279705750) (lf 139646433361964) (lf 135252279705750) (lf 135252279705750)) (node (lf 122609976631495) (lf 1022435873004388378) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056379) (lf 87971265249306) (lf 2056379) (lf 2056379))) (node (node (lf 10478020867438799912972) (lf 112157702848519) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13624729795) (lf 9371873829932193398836) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 16845930564) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391773) (lf 999895885439959078) (lf 3391773) (lf 3391773)))) (node (node (node (lf 106501) (lf 3539291) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 1026916379263352860) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 8412724217184495861838) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941675) (lf 9395748876) (lf 1941675) (lf 1941675))) (node (node (lf 112159850864772) (lf 95666571690012) (lf 112159850864772) (lf 112159850864772)) (node (lf 3557187619) (lf 1144009971319816236) (lf 3557187619) (lf 3557187619)) (node (lf 941365585509941392) (lf 15234859020) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007267) (lf 6789140490831622602772) (lf 2007267) (lf 2007267))) (node (node (lf 1253527) (lf 1144009971319816199) (lf 1253527) (lf 1253527)) (node (lf 11584834534455804051498) (lf 7896125293534955274286) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332287348761) (lf 124809469231136) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884563640382) (lf 14899429402) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1318945) (lf 1144027563976278094) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 1135006070466281524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 1044959922616074328) (lf 1859747) (lf 1859747)) (node (lf 3506477) (lf 7969876242132420296752) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 927843783054671900) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 1008923971792142422) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501029) (lf 990876589946519566) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957263) (lf 125351036682245) (lf 5435957263) (lf 5435957263)) (node (lf 29140480991253) (lf 1135009369000722476) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832787653) (lf 1022405086275698708) (lf 14832787653) (lf 14832787653)) (node (lf 958565) (lf 107762072190996) (lf 958565) (lf 958565))) (node (node (lf 5973155865) (lf 1144013269854748677) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860077) (lf 8412724199592309817390) (lf 68723570860077) (lf 68723570860077)) (node (lf 190221015138330) (lf 16845668388) (lf 190221015138330) (lf 190221015138330)) (node (lf 3383707) (lf 7969876233336327274528) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 1135024762163740679) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 8265105217603160948794) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563297027211302) (lf 990869992742436876) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391803) (lf 127555697705016) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384593) (lf 3359091) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 1008919572671741980) (lf 26941189316623) (lf 26941189316623)) (node (lf 131406606491847) (lf 9371972933313251541088) (lf 131406606491847) (lf 131406606491847)) (node (lf 7449927727) (lf 8560117990604973473806) (lf 7449927727) (lf 7449927727))) (node (node (lf 14027202705) (lf 95666437472300) (lf 14027202705) (lf 14027202705)) (node (lf 103915996881045) (lf 1035945568885194796) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 1022413882503069718) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 990895282181341206) (lf 8523800663) (lf 8523800663))) (node (node (lf 3959644171) (lf 102263641997370) (lf 3959644171) (lf 3959644171)) (node (lf 12685090993) (lf 8412553066105004310580) (lf 12685090993) (lf 12685090993)) (node (lf 17114587343) (lf 1022431476971077688) (lf 17114587343) (lf 17114587343)) (node (lf 3326223) (lf 8560081973902582349860) (lf 3326223) (lf 3326223))) (node (node (lf 1368103) (lf 125353386180708) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 1135009369001164858) (lf 7047159881) (lf 7047159881)) (node (lf 7584161895) (lf 6936669403027247153164) (lf 7584161895) (lf 7584161895)) (node (lf 3342661) (lf 120960238354494) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 127556637229126) (lf 1597573)) (node (lf 7046766629) (lf 123151745122332) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 9371972922318135263308) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 990888684440387596) (lf 892971) (lf 892971))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 1144039658134208540) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901283135817486237712) (lf 1022407284762116108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958563) (lf 6493947549655459119124) (lf 958563) (lf 958563))) (node (node (lf 83417800140907063963435012) (lf 918829990421299246) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639465) (lf 9297969756748374245422) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 16845586458) (lf 122609976533143) (lf 122609976533143)) (node (lf 208915598835772) (lf 990893083426488346) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 10805764239) (lf 963883578881130574) (lf 10805764239) (lf 10805764239)) (node (lf 55530505150531) (lf 9298122882434240004148) (lf 55530505150531) (lf 55530505150531)) (node (lf 8302034753247350751392) (lf 1044959921408114758) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244321) (lf 103365233573926) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1155205) (lf 3440993) (lf 1155205) (lf 1155205)) (node (lf 3154485291) (lf 1144009971319816220) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 9371954909019137376334) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958059) (lf 118756651761676) (lf 1958059) (lf 1958059))) (node (node (lf 81605370723237347941498886) (lf 102263507337244) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550840499) (lf 1008905279020367916) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 1022407284896333838) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 7674638249566820237332) (lf 2023651) (lf 2023651))) (node (node (lf 14429642899) (lf 927840488210939956) (lf 14429642899) (lf 14429642899)) (node (lf 11584834533905444192282) (lf 9371864819434403758126) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510288921) (lf 16845635616) (lf 6510288921) (lf 6510288921)) (node (lf 140204310388959) (lf 999889287967440928) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10625756950164750401552) (lf 1008923970718318599) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630151012419) (lf 7896125300132025040954) (lf 56630151012419) (lf 56630151012419)) (node (lf 107598678076773038304280612) (lf 1859804) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211569) (lf 118759067680816) (lf 3211569) (lf 3211569)))) (node (node (node (lf 335889) (lf 3441003) (lf 335889) (lf 335889)) (node (lf 33538393350157) (lf 102262098051100) (lf 33538393350157) (lf 33538393350157)) (node (lf 12322920481182758551622) (lf 1026938370301657174) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389500973) (lf 87970459942926) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288604689) (lf 126452763508764) (lf 3288604689) (lf 3288604689)) (node (lf 33538661720085) (lf 1008918473160097836) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832836757) (lf 1022425976996937748) (lf 14832836757) (lf 14832836757)) (node (lf 7852564533) (lf 118757188632596) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877015) (lf 918836587625283642) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810909) (lf 9371954891426951331886) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218701) (lf 1044959919260631078) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260681) (lf 990906277968871456) (lf 3260681) (lf 3260681))) (node (node (lf 8338730055520019054755) (lf 1026943869269082208) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 9298122885732774887482) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805324288167) (lf 6051198665889813790732) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522875) (lf 108864268189756) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646761) (lf 3506547) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 1135020364117164060) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8191291231262545068174) (lf 1144037459111051360) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718439) (lf 103363622961166) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111379) (lf 102263641554988) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 1026943867054456876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 47834326425623) (lf 1022435872735952918) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089207) (lf 10066837526) (lf 2089207) (lf 2089207))) (node (node (lf 102264984453258) (lf 1144016568389681157) (lf 102264984453258) (lf 102264984453258)) (node (lf 103366442483872) (lf 7600977391653600460852) (lf 103366442483872) (lf 103366442483872)) (node (lf 193520556769360) (lf 16845832248) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277077) (lf 103365099356196) (lf 3277077) (lf 3277077))) (node (node (lf 10847144907794660253702) (lf 126452763590758) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638012103) (lf 8265069198701746569292) (lf 15638012103) (lf 15638012103)) (node (lf 7584161893) (lf 8559982881516640485388) (lf 7584161893) (lf 7584161893)) (node (lf 3260743) (lf 1802302) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p34560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19b437b9120a32f03dc040508f82e6423a8cac7ed0fbd215e4388856a32715bc3a351918c6618bc37f8742a31f104c8c248a191421f548c6c73723171aa419b5189a106224a8c3c69305360a428c2c4c10aa120164029183912e20f28c0c8931017228c405517f8dea19cc39a517d849a441a8bdc3c10ba5442e421910aa2f31aec16584eb075200ca8bbc24d227d45d633080a7208945ce16290daa2e31064226516f880a02028b6c7a122d71d7c03147cf91021f3a8b4c2330c29459e205808090bb217444b880c8fa720e43e951658982140a8b1c5e10c25458609b8080a2bf1d5c39a515d8d860d0a8adc66d0e6945662ae915786ce1cb2430c8610c591cb638b86e30e591d0637e87408ea71d4c44a5155891a1a5a417c2c521cd1d5e45088a50eae1d4c449882f21af435c8a9c61d0e4143e6208865d21f145463ab88930e39453e38b824d068d45360658482a2970ed4226482d908620b4885511d8d761b3c277482d905a1cd43ab869d22394526451882ca21715542a986232215451e1eb9036a0fb1c5c83e4843914222943ab8753112620bc8a347558eaa210a829c71720a5451e2aa85530c3a1a8438d514584a605f488351438ac640c28a0c6e309dd44fe1b3905ea27b12e42a9513b863a0a6c1bf50418e2e410289cc65f21e144de26484cb006544d632f8720a26705040d7460f8e2e183a898c7170dfa1d12897c7170e9144b63828141063544ae416875710d21a5a296c1410a4f14b43608526a253108420f80328baf16ac2eb51278b661a041eb87010bdd449611682270b8d448e2d985b7041d448681f873490131d5c42d862c8f6f202442287b6a23f1d5441a511d91261c6a1a5c7170695446e32e9119a22a1c6c88bc8930eae20b44509074a22b104c33c869d0d421cd4889c4b90aa1444644b882ea21f107420d8032897312e4417510da1c2229a885c6a70e6944262da85b70065441e38b82c50695441637b8734900f21c440351038caa123420780a7085d440634990ff912a225c43550fda07621a287dc8a310d143e64528753105e22843ab88930e361a842a850f78cda1cda87ac6650c9543ce2d886e10cc6171a878c72121df224c874c75721d143b606590eb849a0a52874c8a10e69439e3828141062d439686288a0a1c71b3c29750e19112215286fc23f053e09fa81ed03d0c594376316883310e2218286dc63f0c760d0a86cc24506de05cc842d0850e79421e0b99086a1af1544350871ea1ab187c315869704e6118a869c4890d2143462ae86e30e51433e249857ea19b1544217882d1146200a865c4c108261562864c721218f20b4862c8a311251eee43887ba8ebf219c3af50c385921b440888316a1830e441ed45db80aa176c144820e860b010c11381d503e10bee17d86bb060942fe3bd90bd91221e7285dc0d90379042e08581090da1016e02f805b010e02a285cc2bd062d42de02082bd059204aa81bc703206d42d6284850d0da142ce0208163010142c62d985e30c9542be0ea81ee85ff1bac17f50ad80ae0e5c20c83d8a157076c12a50a98d02106432550a780aa08ac04050a5820e04aa851c221064542860078001043a079a84fc10702c604aa849c21b001e000412d81e721260aa284ec51d0a2e1b4284dc3fb08d212ea84cc05707fe020284bcf6d0d1e3d8284ac5b30e2a1bec36840b1807e02c2849c7bf0f4722443d140078022001c000806307861d643fcc88f0ff112be25780808e471f543ee87570eaa224c41a85530aaa1a8430e8722a1231a1c3a1508f867a1abc2ab472b8e26198c370872aa11b1024040461b8c36187c358833710f622243ec508ba0b61cf2844c689090d420e45187d4a0cf072409b81b2a0cb41b42bf44b98ea62292259c4b300f212e2823c14103694116245840f085d40e6245858297632a8464790450eae224c5d8816f02e62fc438b8b0f2072323437183670e5618dc1a34bb1991e2a848328bf120ce2a8482287570f2a20ec449888310061ebc58782432072323437186ef0fae0cf415986a30d5e0ad42a98bb106d620bc19290830ea60bf414d88a503c2411c13247d78fae1f743a98755114a20d439a86230aa9420e38986ef2112420c3308411014e10bc2be8194a113160438781b7063a0dfa82bc66120ad421e1b7867b048a1cec842d05b067541966478aa1208a1d5c449905120ca3232828c6e320a1420e61085610cce1cc2828c2c50e2e0d9c828872aa08b228441686ef0e6a188c822855502e62fc2840c1410a5141fe15f83028b8b16c42e2507d868a0d1c35d86370e6141ee3c488810ee141e638286d0a0ef130483950758cf2104c39a86a70aa141ce39a86230aa141c61aa8243067541be16286d0a0db40ec41d506b857e0d0a834c7130e59419e1aa8b0ea0cb40e458750638b620ed42e650618dba197c1ae871ca0bf1c5c1628342a0bb05bc2ac505b914a416644b87d6a0af029c13550558e261caa829c2c5049a0d0a828c6370685413e245857ea09b101430a504b905a20bc3ab875311262294824c71b208f186439a50458e2e1cd416286230cf615545b1816f049a0d2a821c5f10e1920563b6888f102941061628344a07f18b4452903d912e21723a3c7150e8d40ee45188a0a073197c3908361154140de2d98683041a17ba307c6ff0e911836306807f0c1d) (ReplayFast.packedGroup 6 0x487e332921ea48716c41da84f12483042c09547c38eb61f0c1554897912e40d291fc7f1074148f6863871ca4770ed427552398e9a1dba91bc131246b1e143a852338dce1712918c6e10b8948be2ad83b5098e150c37384eaa297129c20c86650ab6452a916c665229548ae3338728a453431c7875227855e0ab404052258d0e1d1a911c65d0e35488633286e7243f0ed42e2521da18e1c7a90dc3670e55486633190d0a42f1b5490ac65d2346484e863871aa313462419d52118cce41523a0c6850e81483e29a902ea3ef199c2b08728a3c3142c2a651c38eaa15fa8d1c4c122f710442a85179845e07d286fc2370c2143562098550a17b14d4385433f848a0cfa847c2370c293e863428748901f203c6fbc8210a01228e11f886088ff18f423f48979faa1c24817489187220f72447c5f50e152226166917890bb103c42e48878cfa4352440c2c923c121fe208908e90fb1be48bd48778b5647da438c7051f4121be0c78df690cf012c85e48658b56470a42fc2352345214633890de8b7b16a42de411f8072047a2e9c5ab0ba5079e01d81e6874700f41d143a1807a0e821d2c03d074902b601b80ac815300dc05440ab806e02aa057c037015d04c60258130826b012c09a4133809604ca097c04b025d048e01c81228177012405d40bf809202fa05ec0490179030602480c083f701340fd41fd809a07f20fcc04d03f1049601c8124874f00f41d341ff809a07fa090c03902410f1602783c4878f013c1e343c3809e0f0a1e4c04f079117562d585d48f63225c3d84797912e1e5a424c89710912116451885e903b228c42848199146207200bc867002d1fd643387f48f57219c3d5476b90ce1daa3b9c8670ee51ffe43388188ffb219c3ff474f91021d3a3f9c8810fe51ea644087a88f1322043c4477d91021df23f6c8810ff91f263f687c88f731fb43dc47998fda1e62411c845104521864388860909721c443748399112221a3e2c8890f891fde444884a8fd71fac3fb482b8fd620aa40dc7eb103520063f588008fd320e43f447c390721f0a3d6c8390f591d36448874c8fe322443f847e191221f823c8c8910f211d2e447874a8fc7223c3f147a7911e1e9a358c87f0d61218e43e86b090bf21dc358462d90ca18b23b1c8630c591d8642f862c80c71d8c031475b8ec2018a3acc75b00c51d463ac8062802f1d4400b474f8e9e005a3a6c74d002d42161b7867b02e6091484245bf8b5216fa8f2c5b523c9183e343860e8e831c543a045db8452176a906c0ef016144962d89124a183015c86050ed8d1243b2905c679220941ae38b906aa15f089c857509f8082427a852c0412149482604780b0841f015410743dd80ae0f721f0c05707c10f6e02b83da87b3015c1ec43df80ae0f7a3a2c7150e891d0e38a87428e931c543a441ef808607ba05ac03f0169077e2db81de873716d41cd412b808204aa066c051019917be2d985ee816700fc05940b7807e02da2e3c5b10b8d172e2d885ca8bdb16cc2f645eb8b6617aa2f4c5b30bd1179e2d985e683db010c0f641f5808607d20f8c04303e107ce02181f2876f01141db43438e2e0d0a1a2c71706890d1e38b834686931c5c1a445c98b6217222e6c5b10b991cc638987308e5f1c4c39747298e261ca2891c0552245481e12f825b1c351d2e3a58016a40b026432552039f8a3efc3848faca4030f742da83990da147fe368811723f147f626684cf006547ee7a88fe30afa3f9a8fcc6430c82027c88451f78ce617528fac65b03ca09928f9c2c5225947c62d485ab190547be207848b08c5420637a86f718cd3e862b490809d073a0c13b8fa0a3db3c740c18e22a3d73b240c08f22a3d319ec3398b64a3cf131c27851e587fa100c1cd51e3830206346fe51e1a35e00b4086820f0635477e2d3819d0b39477681d8846a3b30dbc8ec518386da0e023dac8710f6a09922c3c587112b460c44a51db839a0e1a8ecc67b1141475e43887b4a3ab3dfc76882dd1f8d474e0c38d0aa3a33ad40c38e0ea2a33ad4862ce0f030e3c5a787c4c10aa5228638e90c51141204643888109c0b37dc70281871e1d37de0c0818d1bed1f568a887d4909b0b943e3c84d10e21f1a8e7c84b11121eca6afc2131abd4736126829890ab2154444880ea3970b1418a51c990e221328e3c357227147163d081c4a38719cc2e951c18942071440c88670f411d76440875d00c5467e8cf8062a37f212c4448898a37b057404051bb8a16144c0d951b9904a1e164478784a347059c8d14879912e21e435849a389fa268a8dbc1bf234f469c3c4477b91221dea8dac353159d46ce563835315b146c63cf81c6a17b03f40984767a17a1d9a8d7c05300aa0c6a8d6c6df10f7222443d86b0904f220441351ab8f361db6447876ca353209c8d3c8810f3d46964488766a34703cc040475f80c61d7c414519fa33e1d728d0c827233f220440b519d80a20a623d2c8810f4927f64fd89fd010143660758080906b05ac040473d8dee13042a98835108a1f74455833b0c4a1cf22acc67b0dee436227ac33b0fbe1562276c4ed0d7213d28cdc399072213aa848c71521211f7e3ef87ed106d457638a86fb0cfe1d0a868c71321a143ee31b86330c5e45743a148219112208242dc62d0d2243ec42d485d8cde1234316885d08bd204e4228812a333404c2dd8f90a243)) (q (ReplayFast.packedGroup 6 0x4ebc2df47c98f9228f2296c5730a594fae15e93e98e0a0c5a9f3c0db055202a48d287bea7cb4ebc38553e38ac21cba9f0c70b24be174a3e4c6e30f914f7e386884f907221b23e4ca3b0f92157483447c98abe28bc32993cf069a43443318a13146e17fc1b38a2d04860dac51582b503ca16fc42787b90f920994172829b063a476a431c86110c54f762b59284a7b708cc0fa4871898e21c29ebd0c921a94f3e9eb93cea7b31c5437f935ea7af1b64515836b0dae1cac51b53d586d641a29e9c66d0ca6125c34853d184860cda9e7c6d514794f3633392dea79745fc51c53c98486284a9e3c29b0d254f162f89220a7871c0c3685121882244829e0c6e320d14efe0e6856d0b454ef62539170a7770ea41cd52599152229c8e488390b7e1c340f09258a7731b0c17e53b78ca21c829d6d3ad11512126424886aa68b4d1445353b58bfe16fc9d7870ca76717fc2de53b18ca21b5438d53af9092221243ac7b910e94eb64258692a75705bc41653a98ca21c6a9d3d06d0e694e9687e8734a7470ed427953a1a1fa1a429cfcbb118f14e7625984bd01d6121a088c0d30379043e088810f0da14e6e04680e501614e6600a800d08ba02f41e1939790021dda9cac0fd0245115e317863d08a1113e22b8635089d1e0622584390c95047e08f83230fa61e023c1c3e5071a04843c183a0804b08e40125393806e03743a853918bba14441ee516781b200dc02580fd0eb21dec9c74025804a00740b59166a71f0634090478f81fe060409046e98dd21732242c8010f1d11fe23f8484a71b15f4817538b8c2a4e2603d854ca70f03dc25e538580ea15329c1c44309794e0607884baa6ff04bc00981f8a6fb18bc31e84528f071fac3c1537b82d215329bcc68f20694dde03f807709754dd62f983a2a2031944880537387d61d729b8c6ff0e89438e382814121c644b29b7c7030d0608342f4536d8dca1cc29b5c435088a192a18cc21d0076012c0a4916a86270c643618312a6d308e497944d389a61384368536788da0332089c113011e0d040bf536582261b429b1c6810e0617a29b0c0fd02414d7e15e86d085f307640f8410b846600b408582f90b8207c22e1c5c30c2d0c1e18683070da14d7618786d0a6b7131c3828528a6b3023c0595357810a02f40559355a34a1dba9a9c11f263a04c29a8c2c900654d3e04280bea6734ce43b8518da69e21843ed88a923194d3e35286ad269b1cdc9a5d05b066d4d2611781f0a203440438d531ba2524c6a8b7c04522dd4d1e8b580630f1620040988015078533d6026804b19e94d1641c870ca6871bcc29a8500a6831bac89b84f0a67f2114441533d820204ba99dc08b01793ede1f983ed1f6d4ce63c4812ea66f1c0c2f7533587e636aa999d1fd0a514cc6367852891230fe4448532f9072229a996cce705be354a995c02b01614ca61dc8506a64f0d8489a53258e2e0b1483c5323a1ca1c82990c0ed016d4c7e340820b0bdd4c763bd8786a6371a04325531981ca02da98bc67b0e6d0b9e3e282e6a62b122c6075313858a0c5a988c21f22d54c3e1b39040a61b1b5438f52f9858a4be497d530b868a0d1c361863f0e851dae3b5877ea61309341a54431882210c2983c67b16b54c165d38c7303ca2c02981c6ef0e714c06106831aa5ff2f442458bc4a5fb1a1497dc6ff0e854be631f834aa5ef1bac36852f58d021c041eb85e6a5e7102c30b52f183ca1b7c2df52ef95124bb6260928ea5d70c94974c2bd05fd4b9e192836507054b961928382a55f4abc96d8a5ea55b1b9482a50fb86ce4ab487d9054a5c71bfc84852e18de221ea96fc6e506d6415296ec2c7041d4b6e1ac8353149d4b668fa8c5e95c3197457052d78cae197c58452d5970e122c5c952d38ea61c72968c4130cfa1192967c3410da14b3625c8554a1b71d143a386c321b54b2e33292c98dd21712963c6270aa14b163438748a587197c38d4b638cf62d8a39ec1730e79499e36e9266a583197c1b08264a47b197491e52bf8dba412e825910a95c3197c57048a38cfa228a95ec253068d4aee2f885e8a573093494352b786be1b7438f52b58d5621828b6d16d03794ace36a9222a5634abc5db835117ed4abe1af835916f14ab635986bb21b61d0a955d2ab06be0d6c58a52ab976e0d8456152a980f20eda953d0c70aa94a961d484eaa5470f4c01952a180ea12f294fc77b0eb14a7630e871aa5370ad419e52998d12192a94bd06d0b014a56279929382d2100c2a65291857e1b428cfc3f5044a467c24f528f8dde1b54877528d8cae1b6c38d528b84a2094c89b5289812202c2943c36520d54a1637d92838cfe1d22877d04b0aa2187431190ef0e354a0641e883b20931d4c81d9048a0e740ec839527f8772140293ec5310e1549ee872871ca4f31a0c2f3527783b207b2915c39107b1470e911848b238622722afc55f245549d633f86fb07fa102c2f352738bde179c1168616a4e3131c275526f84361f0a936c3b709d549ae7b08f5b08ba397a934c62f0c6a11f2933c35f0e3949961d092638fd6018a930c6630dc21ca292fc81d1105497633283b10b89496e43c88a4a4b30c7417e46b1a23e1ac2918c6632461495e3a98884a4ab1b5c2fa870ca4a708e430a5251907220c2927c55d09dd493628088211061492e10c875ca493058c0955247849a0d0a922d23d0aa9) (ReplayFast.packedGroup 6 0x46de0a391b70261538e11c8080a93b1f4c3c65487828a5274a4354e18c6a121aa6fc08501a202f2a6ec79d038d536e1199098a9b313542728306a9af101c2cd854ca6e7013c9b954d58036008c04054d38032008404054d1809645b2a67c40701ea12d21c9c393076d533643c88530bad532e00680aaa993013c1c69264a98f1a042f4478f829a1e3aa62c2f3213d530e04880930c95002601c81c70f3a1e7c3bd875d00120482a60c27d017552fe113942ea97b117405e54bb84ee02eaa31c03928c552e601c815107e6518aa5bc38d0ba20f12a5ac085085202b2a59c55d278152c6263852e88e700fc076808088cf119c239864aa95f0f941c683c3295b0e843f887fa8e831b5438e447b8ae21d0223ac47508f6192a142c2850516192aa55c4fd026152a612e80ac8c3f00c41e9820e84db085c191426384c6187c13645c3880a170a8d4c1bf235215022e0c5c10609529e3ad94a58fa60c8aa51c03b0296012c1fb9310a9430874191549f80560332a4ed31d0241526e3fe916b000a0f0aa19c0df2865526604b82850199525e1fc84792455423607b908ca92b0a1c10780290199524e01e83ef22d5376e04580ba90df21bc6ed81851bc5329e6538191030a326aa48c4fd1a09523e04a9108a91b345c2be8d149993034c664548b8d961adc1ce84f0a9130514a43c0fd025d357e35f86cd063646bc09d91f89a8335046af8d5283cf004c0f3548582aa05346715463a2d61dfc0904d0fa8c606f2653cd0f0306329a9a4c5b10b6e4d22a41c561076d520622180b29a83087c10c8d40a8ff03640708caca8fb008403280b2a8c30bd4a30547b9b5615f46db5479811a0332a3bc6b720a922ee1fe88baa8eb36a42be8db4a8e7338c2be8ce099a7337c27e8cd2a8e3372ca28c5b10b665142a37c5990e5151b609891b9a3721502a28d45128d717dc2ff8a98a8d303448b5535d82b24d72a33c76d017551963b381bea8c71e6c3c2812ea8c316c42db81f0a8bf16c42d98a910bea2a3aa2ed45b18e217fc63c545b8bea17dc6395459828e04c2a2bc04f009633eaa2ac0270255514e6e58db90e1235f2a28c5b10b66513e55085f5153551360b98f0e917716cc2da850b07b922e645c88bb0101512e45a88b7010151266dc8daf0afa34f2a23c43b288b10041db543d808250f2a21c6bf0d9a0c5aa20c5770aea101c9c284baa70703c49c154338eba50ca0f8c23103e1340e6ce8db509fa340aa1fc229041d50f6083808f221150ee65b818d19d150de2098554a8631024900c0f70975458e3708730a18719b4377873692930ffc8b1451b8096146c72a475f8ebe15022f2c75b0fa6428a291c62f0c6e0a5228dcccf19a20134736804f1d12146c2f289490bc2430c29192011d1e0c3c10284d3285e172a900c04d1cda0c2473c804f1d1250ec28d4523809a39b41848e79009e3a2428d85e11d2a148c3848e8e8a47013473690c3060a39946678cd1009e3a2428d85e51292178474a830f0da2134c26a85229293013c744804d1cda146c2f08e950bca430c6688ccf0d761b9c18483051cf239943848e8f09a61394291ce870a46394228dd0c3009a39b40278e8900a633446678311061e0c2473c89490a26146c74786e7287a50da4a4ce79009a39b40278e8911223a1c90086e7060a3994a1e8e950e1216ec747894909ca50c2a1ec22d287948060278e891cf2334490083fd07fe50dc747543d87fe184aa18c2dd1ca14d76082812aa1870134736804f1d12334466786eb26ba1bac0268e6d009e3a246688ccf218605740af94311cf23a3ca1dc5e1286f1c2474a50c3a86e1bac0268e6d009e3a240298cd1199e0c441878309218648043688e790bc2178c102820b09923a541ec87091d1e13542a683010ada010c0409129095a120aa1cc365208150de0278e8907fe3a541fe8e8f009a39b418487091cf1458e1169162a86b1fd4414452385ba16ec4a4451b8a36148c368535d8a36148c9ae54338f3e0712a18c07d07ba0e64188935ca85f07540f651f78dc647daa16c229046e17b29a1c4c1268550ae1628703062d50a616582510685509e0b0812aa84b173411985c4a847125c2498b34a843059485253b38dae4ecaa0fc0f501ee0e12a0ec0ef01ee11429d3d3a70b01506e0298051036950662608556a1d343a44415417846207d2a0ac4c7264915ae2b58a3aa82713c422384eea55b0da495652f7898e4bdaa07d3cf21df1bdc26090eea47b48f48d1527ba4f61cd2a04c4c1226121f62d5887ca18f431c2ab53f9a18e4182898c71b218e43522b5d3cf226228cc2609409147a1944a0793f9147e1bfc2b554118de614d4897c71b1473495c385456ba7f228fc2098a310d0a502451e913114661bcc32884c1279e15ac51a85350e362264410883926861c2c1dc85f10bee179c51c456b882628c4342856b225d503e38d90c70aa150360b792f8a2634fe451f857527f244c451f540b8ba61c2c1dc85310a4950269fc90fb147d501e2f885ff244228da40ec81d1125501644d884b0d21500e1eb87010a4946c63ae91b0a803103c22f53ff891217c434853fd8bfe1c2a9fdc2d90b7d4fe6377866d0e6a22943a993b120a228f29fbc6e320a94fd60478346a7e7124c209845ea15316cc854506f8e2e41ba9f8c8a710721c2a9f7d03b22fd418e3739062a7db))) (q (q (ReplayFast.packedGroup 6 0x2c3ab03c67f0bcd580637e86872c0158164258840ac0715dc94256018aea1d22affc04500861732afec5f125e957ee2d586750826218209fc13f099e045aafcc70306294b862d592e0abef1afc162910702fa46bc0bd9108abeb530c05a55b1ab620cf2ad0c56d2b4157ce34085e6abe312242cf55ef8cca1142af6c3f50eb9568625395a0abd7103c43055e98cfa2182af3c05500ae17ba3d5c1f90f561e2a78dc66b1e35579603f820eabc705bcae655e1882210baaefc16f22f957760ea820eabb719ac2fb86f10ba957668d581bea8cb021c06c818328c9575e2fb86f10e19575633285c8a57716ac95d55d3891a549a061c0c301f1574637885d2a2c306c40d780c322c1573e2d5867510c157362b49132875700c41d59586ab97155c315833aab9319bcadd55c78c560cf2a91d5230f5d5716047817eab87083418a55c18e9a02943ac5581a6de560481b487590ea1a5aadfc11502fd56f632785ff0d211fa63f4878cab771234348484990921a42adcc22b051d189e2ab862710f54aee37c887a84ff1eec425827f0d2607dc95d55b783ee0c7418a47618fee1d82760c4191d8110962128696ab6b129cad9c41908a556c63568860ab5f029c33082689d973b2c716818d1e9956b63308860ab57064c7a651558cde455278dc5f70d253b0625384829c3f321c2fa8c8c88933b0478d81871c3d10de21b84490c9556a64258696a76b193c9da55a7831e06446f655a58822155aad1d4c30165568620c914cab3f03bc05b559d8c5e18f4226559b8ce21a4a78fd4c324193b16031881b093938967628f1f030e3892accc05707aa00caacbc2c521ce47ccacac22b041d437686e8556ab2703c4904559190924bc2980c7032601563e2fb8c84ab1b014c02881b28b8b509430a85c4a24b4494107558b8de219ac2fb85d524be1c32826c5c7209a1732ac4c56d019606c2ac3c5cd284a07b28a6c689229918b6208862d10c24654419887ea22744142609112ab0b023c05a5583901221a2ac0c23907fe185a9dcc6b3277155fe106870326de0c542f8957d863a1c32abdc24d20d555e6062847eaaef195c36d85bea54f1044953928c895f12c42575575a68a430a9d6c66d0c9e430c2ff93acaae708fc8fa55718cb216a40f2823f06b620243d79056a2e745cc97d51878d064dbc10685f1230d55be81b936f2adb0ffc1ec524588224912ab5c62f0d661d0aab4c4112ab14f7e9ef8692aabb0d3caae5567814e0d6c70853f5816a02449fa556586ba08fc14f90612ac747d4ab0c7b9113d557e0e68384a7a30ad41a793d0aabb0ad412183370fb61f648eb87c50dbe07948fa82e50536556e18e8380a99b16aca664009829a0022a68c14729a14c6e2d9931aa4871b9c92148898d9e2222001c3e9000550d61f79434a9930f94a64549b809e526a08fc14f023d2176329885ca19b1044866554387ee550a8dbc101236d52860a394a0a9f70864a7d53c3a2464f0a878c6ef21e153d608094f4a977022ca5d54f9828e53e29ccc0d72731459e0a391668223054c088538b88164e2aa85c14b2a1554de0a79536aa03035ca8054a981b652a2a5ec0d7297952de1f894b6a957052ca5554b581ae52d2a4ac0e929294e3e0a6938ea6af03449ab52558de24952941c6fb25051cc61b48730a9af05a4a6b5341824e4d022e1c2330b85533e2cd94cea767193c9d9487d8cea21f29c8c40b27214c7e381931ea69f03449a75499845e07ba570c65115c14b5e32892d690ef1bd443b4867828a219a432c6f510c9519e06a82ab0f7b519c3de4a2d8ad628b2a3cc0e92931146e024851aa7c70394a3c46678cce4f8a915c3f9245543061fc90c0a15f010c857552d8d12032c14c42c3858654b2aacc1730aa9555e25c8736a50715d49414835846a20d22f5c6830bd555562049553846e185aaa8c3f301c61d42aa7c0f1016d553637385caaa970fec23483deaa1713f40808130a68f1c042f64003809e13f49a3949b0006542aaa4c04b02961d72964c1ed259207ba902c0e9019a526490255478c6a120aaa2c6890901550e112954182ae1d72a9fc03d0fe61d7400583a0aa7b03bc9044815902a1272a9dc0290bb6530aa9cc63f0c92121aa9bc2dd024954d6078844326b1423611b908caa67027404d864aaa6303dc11b82b0aa5f03d425e552d858200caa95c4712a5303ac25a5435a86a0e82948c7172521549e207842caa4b0fec1ed5339a676040499c53858eda1e1405e800d025d0a5e03c9384851f0a5c31f828eaa4716ac3358808aa4315bc2ba8c2aa2c7198c8b14731a0d61b9431b8730aa3f0d5c52d551d864a42e2a8dc4fd1fbd546635d8316aa2f03b490455158162113aa89cf0b1dce521e07e9486a6c305149b055118592045a9b2c3d9298e0f7208ac11526c95436042950ca0c7199483154fb84fa53eaa87c10921cd543606880aaaa171e2c098550987e245aaa83c1d303f1541601e83ed22d55196a3280aaaa070ff40405501811652f2a7ac03701c2051c02594f4a8b7516c9cf54ff809e46c2a7ec80100c552060789480a9f717440ff54f9830206faa7bc2dd294153d68b594f38f1604baa78c04f28c553be1678322a683009c011801b005a4d02a76d3391bb54f0e016820f05924f0aa1ad4350a8153ae22380b2a9d303b405954e781da02c2a72c0870155) (ReplayFast.packedGroup 6 0x2f92100d60f17ea171c5f98201165a13dc3fd91f717851fee3778735114a444420988ab0eaa22a44088807091647bc8bd904f0aaa117c26184c50a7a022c1e387fb0f2205e48ba8ad28b8f583c5fa8b2d0dde1cd4452875307a31b5438d865f15a50f2e37385c684032f3c97e8bf502821c142b98b2d12da25bc10090e3225a0f4436782c9058e00cc29480c9036606dc1e581cd17c90f2e298904684034bf45fa81410e0a15cc596896d12de0f2c115820121ce1b3c16485290a5e14c41e88033019206cc0db81cd17ca411e37793a6879725bc4b6852d02821c142b9820f005200b416394b10e0a050418b896f12da15cc1e59047036603141948080a08f1c140a083170ae6059c04080e702fe06d2296c1410e0a15cc34480cb208e06ccb329723040e080cb9293330a5a14a404d83cb0d9e0a5442f8316ae4b05a404083fd080e11fab91c57321c644b4a9683d1049e4d42b32c0cb0d1203d40799664899f133c0bf48718a8621c29bed37d2e43136c22b4b2d97e219b43388bf52c022cb2b8fc029005a05fab8ec0cb2e3715cc8235719819612029bfc7890f524dfab8bc085017553e606994f92356376ab8ac4110cc2029c21783ed08615c4e0b090a4a53f054407f929eae23009c03a812a8d63468c26086b0ae1f14d48e1570d81de113a172d06106ba07941728898a533093494c570b83c255328dfd577237e4a32b84c7dd2ad3447cab4570782e650dab82c0fd28c55c0e2088860ac87196cb21567b8b6259eaad5c18d2b550eae33283aaa9770354a5d539987ce4e62088c18502215c062b29402ac831bd4b2055f78c8657da978c65b25e15bfe2059252adfb4264040805108fd496636b9258adf7102430b807709794ebe03b8616909b196c97881e51099495632d85f525e24ebc92a5615ac2a03a40d956f986a20d5456356f7880e12d29e4c2452791581e37d96068c5320c441b887b232a18a419e56f5869e2c62b79c18d26ad5bc61178388a7ab44448c246e58dca4f52282c04f00961412b77c6632bfd5bb62ff96e6900b20142bf56eb819642229b6c36b26d95ba6327884f8bfe4ff442796e78cde124c34856e58cd61a42b71c66325bd5b862ff8a9eadbf0e742f89230ac1f1bf4b0756dd8912169299fc5a9267e4ff29a9c0fd26a545563299154ab7b19bc24995bcad4f1c04b5356dba37e1c6a1c8c391076d410e82192f4adb31aac8bd56d789261a5ab6ac4970ca61a5ab69c66d0d215b4606c916ca803122ca0056cf8dce48841da85f124fa13aaa36c14b28d95b3624a845ead970a7c5b056bd8dd613ac27783af2d7957ae32e95eaad9318f422a454f8d56153cb63c2430caa2182b62d3b327fa0e7429884eaa7fb1b5c9fe4c018926125c60056c3892e2dfab60c35514955afe20184f2ad7b04a404056bb8a8615942ce56b9ad722b0c1a88a24ad730d3c1aa8a4ead5f122cb5756b78a6a15fab57d6af20895ad60e69588ad67188c2ab529fa53e048ab58c5f710f9500e263854328055abe0c18582ad5b1aac2ab56ab82e65692313c1730c4d5aa63aa904ead4f0f5c29756a58cf22e4ab4fc67b2d3d5a8e7688eb5030a064475493591bdd5a860c58e0ead3f19e45a355f18e161a4429895f0a27719ac89d569d8bee2192b4dc35b2d3308fc14f95ae85cb1f1417256978c5e4df422a840109755a5611a90b2ad2701d4158569187a20e6ab47c25d1c895a36336867918755a2e029805103590b9e1738898aafb20e4abe568982e6154ab29cd9110c14b1eb2990c283872264449887b22924b1a0e0c1c100ba070ab43c40909694f962ff93e527654ab61b4906b0c6e4ab2ad6c40f2b595a16377915aad073c3cb40c4b9220959fe33691048ec7196c3b1567daa6605fab0cc735114e586445255b186aa090c32a95b0a0b7416c861567b8b6618346e556798c9e0a7c97891cfa39e47d2af9c7032be559de14d831d070d59d61b790c28f8f079497887c705d159ce8fe852aace30d441aa8abeacdf0ad4377934cacdb060476f534d86de19ec122934c85a716fc169870cacd719543298adeacd321ec4188550accf032c3449665a29a598e3248294acc316ac3398862ab230a7c33885ff2b221a4ab2fd0af0625597619e965ba106211ab2cc2bd064a0c52b2bc24f05315956aed95b72bad594e452905927a1594633e840f1011593e0db8386abd3104caf4564d819606cab25d1a7026537de6fb88a6ac9319ec87856478cf21cd2b22d0590679590e2fa92f0ac8319cc2eb51d986ae090c32f91d8a62f0dbc98b563fa0a650a41074881910204341938316ac7b1bfc1b2951d2082069c86d563b913a4ada8c4d1890e3d58e63d39550ac6f091419e56358bfe31c2b19c2210bc958c611e9186a27717dcaeb913b0d2552561149494ac5f08a41585629ac522e0a9a8c2c726a158b67f38ff32c571c247e35629974e12345c656278dfa1b42b12d36f1521588e17686d0ac43010c0208302ac3f0b1cac3561d816a56141299106ac37032c147561990f644449635617844e083ab09c1b30196584a43bc5f524aa497c43b5615836606bc04a80ccac2714a429384cd07b558467b48ee3031a3912b07c5750e8913d60b984f4aa4315dca90560d88321142b05c5750e8d3e862bb8fa0ac1354ccadf4df3832637ca3dcd5af0f7220da587cb090bea)) (q (ReplayFast.packedGroup 6 0x448c037806d00e61ae44bb976711d20d6c4aa497786ba0d8445c46b9a3e620bc89786b912ee0074115820f250628449a2895920c2226c8e4865f047e01bc03680730dce27f4bcd81e52aee57f44db512f905e47cc11591232ecd41e61f892348d7320bc00e91f30456083c485816f02821c144bb86b90dce44bc4a4852f0ae641e2897c16f25ea41e6373867b2f2e26c44fc8413286e5ccc4194985831a521a4bbd1f3105e08ac891941492cf00fc0218f8f2d1e3f02485c82f058a0504984834506f201b400c979f12cd21de48388771215259e06681ac85cf0b9c38e4965a6a241e24afc65d0daa17dca029222911f18bca7044ff930a014402b888f09fe259c4af91c3094e11fa4b1c6d5225d257e4bb895f09fe259c447806500ae014403597ad12c6259423f57ad88b2123425b9028a387258c83ad029203a11747494985911e13fc4b389658b2a40c227fc88f0a62470c4b2898512be015c0298f0b203a13fc8bd9149107641d28e1c88f0e0a5eb283ac05700a215fc827848908fe258a4c2c88f00ae0144298907512c611fc20c8489090e15fc34286811076470c4c25075911e14c483a857f092625da4b7c83912dd41d6209805700a620f441d9111207643548c29075097e25944c286fd0a5d5eb626397a6af0745fc100547da2221d4c8bd86a12445470e9f7820092d701ac4b5488f911e258cbc1806700d615cc2a6497d8afe20f447fd111231d223e447978312ce14c4a3e897d0daa470c4af92210be25eb438588850ea6230cbc488feaf5b1bbc37889852f560802a3ec06b08b2259c0328023004249848fb84df12be12d4a3e88c302fe122cb54ce3d1e5e061c76e496b80ce1532447c96b0a625aa44be86db2f5a2264449883920765ebc4c297ab04021bc444757af8cf2171abd6d28d12d55ba6452875325195aa6bc196a9130a14c44b3896b2f56080437896e912ed5aa633c978312ce14c437791f70e6a257cb5488aaaf5719fc37d95e6af075e0c2b68962af0715bc2b4898512da2592b75c413222545368a697832dd55ea61af9770a317197c8c554db8086536aacbc1410ae6441c16582532b2e47f4b5357a780a6015c29757a5a47202f2bd1c705058e1b42bd0c4fd1e155e7e2b981aeaa07015ca81510ba292442abcec2c522fa069c980579ba7ae5e6635595e8af2f197c416579586d652cabc9c6a70aad5e461ab824306de228633d88a0af1f55a4bb7578d846a0ac2bc5c16f2d055e2632f83610e395e1e2b39370af0b22948889436aab70a6c1a6955a90eb194c338829f10ea56babc1c3fb07b95e061059336884310840648486a53705cc94d577f853e4552bbec8930e411f563ea833caef716cc2d88612a697472497848a191425dec351934aaef71cdc34e88a0aef3457410757778d3a456abbac24306aa415abb9c6ff0dd60dac192965905fa1cac85757718ca21c72bb7c3570cbe090c3ee889d02e61c74351833c8ec716a41218762aedb17bc2f483972ad95dae11981ee85970b2c128834aaed30b14375832506ca0bf2bb3c6e328295d961d684f2aec70d9c3335761841a54b2b59d03b22921304b599104aebf0794708575d8cba499abadc08f0065422e35786a706de422c19f42e983c204641745759835e02540d957578dd6010c0208300aeab42bc2f795c30bd14d1615e9344aea71bac3a3863927b15d462809165078a1214097574f87724d0aba6c6af0aa55d2e37983c10cea4f82ba4c60d1fe542f637990bcab7719bcadd57338b525ccaa05c6f128155d1e1b28348ae8b19242265743847a441a92bcfb90b763de23a0d2570e815d062f883b92c0d5cfe1dc85f510c9434e869914ca7c317d49f055bb8bfe56eab9ec36f27595ceeb9d858301be0364134573b81c6037413454a5a94a1e32b9cd0290b363daab9bc6d30d7655fab9ac12d10424592839d14920e547060aa80e123815cce32d88a2ae6314c424485a68bcb038c2f2532f8dde5a1499793fcae5f05cc885473b86de1cea8c5c23f20791ce639d87390c4a462ab96c2452bd15cae2f9887cae5303dc25b57278cae44c2951c6810416120c23e80c9254556de44c88391136215c37886d30d761acc2ea95b70e195c8e0a096a6ab870ffc1198616aaaf1aec35995c2a9c70c941c3512f8de219442fb912e903b1944aed881d0e354e861fa94a6a68b0c9487347d18fa20c8a909d5571e1d1d162b78744a0cb1bbc9a2968497eb19bc3388b4897e75a1424b906497e311f45f2c3fd07b92f6e33693a122b52f3e3e1822104461c325e1c65d0d4e1a74909917a8ff71b5482543d18812538a100cbf317ca08042b68bcf08261fea100cbf104022f6c9b88bf50cda0f445e191938822444a866d0d10c5e464a3fdcbf317ca08045ed856f0ada2fd43fd8bcea0ef198405390cc97e75c8c5e7820117b62fc45f9907710752fce5f88bf3092e0804b5b8bdaae472fcc1008bdb091659968d1914910765ada83bd03b2cfe4bf45fa4bf397860f468fb83d092df4f1438543d197e625bc44983d092df25bc5fa820117b61bdc8a4903b20ed25be5f986d512de2f941008bdb0a6a4bf45e78bf1274f124c328857f112a1c6a4b7c96f17ea411e2b79370965b04dc194831695a7032c8a6908909560f724b7c20125da2f6a4b6c4130ff719e488945c78dde1cd2100c20110e2) (q (ReplayFast.packedGroup 6 0x78e2d98a7b0b6229e432086310b6a114c1db84052fb636f207dc641077218e405c84890902365446580450c6247e468080fb08a65f8a07dcd950772190431c80b909121204465804523f2340435f86cb0d6e1b3436291ff01f6035c02484db03c606846da41e38342286c2d88a790b6e3394a5c821103c607bc6a84d0187721afc36584e3020a14ac53a84e71b6613f468057eb86ae1c72bf1c6cb0b6216d435b924fa49e0edabedc5f314f9474e116829293473654bed89a323a634d42d885b5088e0edc03c80b6a3a732748e984e71a69268ebed8d952fc636fc27389a2afd3372c9928dae9347365405c8dbf19da268cbf48641288e18e424086bf2fd61634b5e57eb99ca061c65857e999da136c35f86cb0a4a068429557e78d7e346631c874299db511c02286390c821b2c36685b300ae430444891f90906139c28f8116934736546df94471a2a136c68b80b9008a1afc31c86410d961b3436286b70902344c22e84e71a3214ac8ff89a319d934660d08d18afcb13f4a3643af808a1b2c2d885b500fa01ec033807502d20ebc1db57e39b2a5f8607697e11b7d5af63a18578875f5af436586b7075e13bc0b094d502555f8622380b6afbf16c42d9860cac2716c42da84012c255f6ebed8dc6afbb36a422e8d9c8b7b1b6c32b85bca55316c42da808f088e4aa4a75575b80a60434bad57db833a34f2becd355015151de1fe9476afaf1afc365805300ae14aabeac27928cd5f4e0b297d1880e1532a2ec5b10b665172be5c6312f955f3e167935caf9b110caa757cb8d6e1ca2be4caf3014e3022be3c32526b95d6e2db85b5007e5d6abe2c229050e448abe1c79f0f9e53de0a794f6af83023490657bf842e07e2bdec6390c860a54a474cc181a6037c66057ad8d2643fcbb8519daf5a015431c8643233a5eb636697acaf775d5c4ac57b98ca2195c64442e783020b9abdbc79b03795bd6b7a835f06a22feab7acaab06a6298a8d9d1b317f65bd45dd4cfb99e634142e88cfaaf6b5ccc51457b3af62366299ad33507ee0fd46d25335a66a36daa23c5b10b6a511abd8cdab0ba235726b0cdcb1ac217446d057ada2124c22bcbcdcb1b2a16ec6aa510982f605f488450439912410c5dc5785ae662c64514835915b15cceb998bfb06c2298ab99c35706aa2aaab2dd2f12cb64f42b6dd4d30161474e8e9968f831a060c66a5679846e5dea8d9d1b306ba0d5c5be47418e821c32b39c22d041d474e8e98cd6ac2710fc1db54778b6616d428983dca82b18c4a3b411f85ba047a2eac6f90ba946be8d794152cf516f6b6d85bcab3319ac3378c4aab2f4d74278558f9aaa35bc12e8cb6a91f08b489154158bfe16c42d9958ea64b1a3c6b752558b6216dca4c524f880613ba8f9c00d271d46be2d985b10c1a46ba8e1c10d291d46be2d88c890b66323c2fa8dca8c23102c308504383ca2c5a624c407097526162d89414929308fcb3c48df898e150c371924e905f2a7c2fa8aa489c32a942fb8aa885cb03640a6818d037908ae30a96ff0812169209fd14523e608ac10582c502824c0442195f7105e1c148d7871723fa4c9417283450696565c1bb83790c9206b49cd80cd01d6138409f84e509d2505429589491e6a40b48198f091ed2391481283f729ea088c7e044e1841647f438290432b3200cc269839a85cb210cafb91f30456082c38282c5235e47f49929345028220bc0bd909f20865664019852f033a138426e839b221e561417245d79daa3b0c13c8e5085cb3b8c7848f69130a3912115d1f3105e08acb1f83672386312441791f3045658fc16288df02de0d3442195f7063a07dc3828141268a495426394152c1e1c7c44d88991126215c41c91490bae32145da8b130e3e224c8a4974d05c9175e378870f0a6214ac1dc85550c46175a92ac82f2c1e4d148e18c49108657dc18e8b191776324492a8c8b282b131c3739324a387210cafb86d3282931268f9882f063a07dc382814118921bd4b0991c2ac83194493d51c38e1e14c48e183b9098e14aab09cc4927df4fbc44150d9880e4362aa3d7852f5d31260a087052a3a1cccaa3882f23e608acb1f82c511be05bc1a6837706f252fcac596130ae65a14bc28c48ac272c440a081b3273657f67c88fc304ba391aac5c66d2aef1944878554790e24e7aa70c6512231470e8bf910d2c8144be7a08e0f04ba3d12821c70504165664b3949778f1204ca490cf69205a15f4812490b9f7a3e2c12e8e3c91bf4c24165820e90ef18bcaa348439242050416286b926025804485816f10ee237c47488f1108645fa43bc6b920a620bc1bb887692cf32dc674818d1a7921de43b892102820b1435c9301121601b401f801f008a01cc382871721da0f6c26388710a5e06a4875863912ee4bdc2b1896711f525de317863d08ae115425d85950ad21664b0948779242050416286b92602414cb00890b02de20bc18e91f303ee0de482191c312ee21dc489497792ee079489751c3808200fc0218ebb1c3606347a0512f93f21bbc95f50438086011403992532a9925de50286d92b162832490d1770d7300748f9882f04560c74891820f25064d1435c8915126a23dc49097671261248637786d90cbe418488c8899124220e482146b9a68a20bc00e91f30456083c941890b02de1ae448988fb0dde44bc95f89108d734d1441791f30456) (ReplayFast.packedGroup 6 0x206c3cf882b196e111c3af8cc9094617dc362482b817e1fb60c681c68efb060ca7243c9807200ec01b88af192d011e66b830928ad001605f81551b2a511c02285b1079220ac664849d102e206c3be8047000a139c66f80390f1e018c689804928ae470c66240058fda4dcc00283c50bea27742ad898c999302fc0aa8d95288e366402784fd1b5233f40d38d15194a139c6704ca5830233ea415cd95288e02fc412c0cf134651fc04694ea879305542a088250ff220ac07080df134636646b483c92f8a5ec2415c541105233bca4d8d9883c736546df9447017e16c42d985b521820fe44488459076e13dc2738423088e156c415947f03c520ae6df8d950b6216d41fc83b7088e139ca2380bf28ea15f4a398cf31959078e0aa854119de20ac6568ce1006e06344698062824b02fc0aa8d951b7e511c2d885b30b6a36aca3d80e1024a43041fc889108b20edc27b842319dd049605f81551b2a36fca23947b024a32cc67b8dab01c24cd46cf804f006e46c2092cd9f009e02fc6ca8dbf288e36ac070947b02aa4cd42738ce700723292004cd951b7e511c99a80bf0b6216d466481250012078c6db8dab196651ec07084e7088e339c1db803907f2367c0278ca58ebe1d6447c877b2eb61e3c68d41e39b2a36fc0928009017e3324a2393350b6216d427381e31af235dc6528cdb0afa03842238039076e0fe46ba804f0ebe1d6427e877b19f21e3cbad8d0c83c736546df944709ce332c0928009017e332499a81e31b7e36542739447017e1c246d280e119d933ee07f9462999700e43848ce283c736546df8125001201243848caf03c6332a676cdbf017e36543ac877b0e12338c657878f2552345a092c1250446089410f8d6324aa3512092cd7b044208746b692551aa5002667680bf01b236546df9447266a049467b84e70012339a67bc0bf1b2a06342738ce6824b36fc05f8d95024a33dc0c684e719b533de6ca8dbf288e049467680bf01b200dc664933519ee53fc6ba41259b2a36fc092870909ce338a092cced017e33246ca8dbf288e4cd40c68cf70e1204946cd4cf78b6216d41fc83b70ab6517a676c0bf199236546df9447266a16cca3a947b116251cc6768d79044a04946cd88910a3e459c67f4125844a02fc0c680d9006e16c42db804f0eb21dec0929537059e07cc6a74ced817e36546df944728f622c4a39818d28ea036401b8cc9266a15f46bb822519da33cc6cc804f0eb21dec9b081a719f933ce05f8d950b66224428f916719f933b605f818d1b2a36fca23947501b202842d9948d19e63664860847919d933ce07f94f0916336542738dbe915f327ca308ca4808f011c2d888b10bea17f445780629163011c2d885b313e622c430180628f8f1b7c3e34cef87e612748d085409947037c06c8ca299af013c0268d5a999305540a98d78984308448918d40983b57646ed49a381c2332247ccdb72922367a362c5b10b6630842ff8c1c85270404a3641e3888e4c6205fc0bf1a7a333c0d18dc681f74c946e540bf9b2a268c05f80fb1b2a078c2d98459218216c4306945103fb36ac22e8d9e83c736540f186cb288e1adc27781fd080203d436282928eeb05149a946c580aa1afc366831a85271b2c35b84ef02d2011414980808b370214a334293864e510a0fec4010b36584c0cc8053017201148fc813d26f5078e6ca9613017201140f18053020a06648fc41e39b2a16c42da8401076e108cb0980f508b2078c3b4950d03fa32c20f1cd9509c616cc22c90c10802584c022829303c510166b089c883c7367465881e31b690a4e20080f503fb164c25d41e381a200dc0b080f5009202e431c864307d2078caa4845319f251848538cf119e6074c0fe967904720a4c67b808104ba09dc47c41fd99e61ea467d81fc83c7058407a85b10b6e0844040805503c60ebe0f78d4083c70844bbd40fb8b66116486085b10b6a34bc22e8d311a6e1004a239613076e3274211950d0ed21df407d84e31a661ea464e80d1006e012405c81e31a7259e4bde8d251a4609dc10a81f908a6074c69394611a4103ee35f86390d961adc66b84ef26c2163c677850f2d7902fe4d180bf1b2a1b1405c8d950c7219042d980fb218222442b9848281f7190431c80b9090216c46ca9471080a16cc30980b90c72190c11b822d1aca356c1498277146102fe4d180b91b2a18e432085b10b660ee407d80bf075e1b142408dab14f65f6c53c46c58b6216d420083b708464d5c36245bd828a5c12239c7ad0ee90ebe2d885b5080a0edc21183b9017218e432093570d8a12046568447075e232c2398237045a16f46b482771ab91b16b098cb68b7b16c42da8405076e18e43208643090232b422388cb075e28c48e9847288a70fa4aa040bf8b6216cc2da8d310802511cb0983b7193a108c01b808501a202ac3b487650eda02fc1378453291e348c13b90df1a49114e3be80491a720fac0f18d3309c6335c9b08cef08a6349c0a782250eb9114e1848d2304fa34b20f1c3eb0f52012436586b70a62550c2778d2728c2348410f954919de0c2469694fb1a4503ee1dc89a3017218e43208489090203ec6ca8d350b6216d453c81e30be21014a4185bd14fd078e2d98a7b0b6229e42fa8d3881f73654bf08d95134619041dc86390172122424080fb03c6136c0ce86bf0d9614940cc8d0314e9))))) (q (q (q (ReplayFast.packedGroup 6 0x33b44de8601242e418c4c54ced99c633c46768cf3097e011436a8043071e1734326913099e733b40378041008a01cc27896010a9933b66718cf10da61b9cb00838f0c0326f44d289df09825c9a1c7d601071e26a44e18cbf28110e3e2d4928d1132224c44e8821107245243aa8ced133e14d437984c1217a4d0c8c285030b0221ec30085f5071e051c081975099db4a3444d884b0cae5bb46764cf193d626c4b0089d5231e20c44109343078245745014cef8c9a195c32895ff13e933b6a0489cc99cf13049eb4ce58082011484892250d661b0466c858909e1338e0378041008a01cc371909119c31b0437e854d09e1337e32e924499b71b3c2794cd98082011466bc6b30d8213ca66ac17311e1334e05381731c01332e6f18ead03063a82664c0cb2a7254b2662c26111f533064b48c2112f532fe32b865f120d32f636a94109977021406897d92e2d32ce36b93e09963185c9b74cab808601143738cab0b9a083431b952c995f16a440487af23e9328e02180450cca328a656d2f1069e473a655c01f008601148a68635194718542e44ca1814e23c264fd27d09e1326616e870c992b0104022854309d9308637096ee93bb0af41929756934f1bac15e9620934703a4b17439187f20e424c6c0cd005600a404b8099216257941ed48b182f60b3498448af81d60fec236949f07b520ae1438475292a178c9024827806e0124a3448258d1e0fd43e1481b80ee01eca2a80b0902f035ca8247ab84520c4a3bbc1471a1d1dae8d381bc8e0f135427286d089f71c1c3d5876b14c61bbc3bb8a5909f6295c39a87eda2fe19ec100914714591eae45287530dce4a3452e47778e0e1dac53186d321dd13ee3b584fb14c51dae52f86c514b61b4c37386e314ba298432b85ff28224a3452c889b10965bb423d8a568e0f1b8c53046c58d661b143a28a628d8b1bac52086d30dce1b8c52e8a6114be128e2ff866d0cae1bbc251915a89f71b9c52e86e314c2195c3758a410cf243c41ae8a16894722a4878906523924fea24ec49d0009128631886b706f6415224ec39d0d6e128a1dbd48b000902361be944280c30184067800501b2034c04683b728fe325424e97c5196632842508cab071a174427d8c990d8a326c0808707078e1214a2c4707894232ac27e8cb1195e11c42c78c488d8b06a465844fb876e03640698c95035632c21dbc0d3076e333a250c46d0941128e36584f2894316cc2da9524893b1024b3c43c9871a0f0a02ec05d025d0edebe0808c875f1eac097408d81be03846608ca31ad20234a408d6a83c70844111821f093900166ca800509b636fa0e3d1a50ef61282092c0df038d02fe06c878f0ed61df2023c3e722d500261f5916a800b5f7c002821100120ebc02340099162001410880091b2a36fca239335017e16c42db85b5024a087c1e48447076e0fe40f1830903de33646a68cf11a9215f407e97e4879300140f188b1000a049410f80090422088c24e805f06120f2224ec5b10b6e07bc6a143c98b6616dc107826f2f8a0ebc66c8c9f19e232fcb8b907b29110ebe2d885b703dd078e10885b10b6e0eba092c8b1000a08440048d951b7e511c05f85b10b6e51ec67381ef00be02fc6ca8d411842354c137821b061235b468297c5291233343c594f90ee6346cb8b92a91965011e6db821f1a9d00166ca8dbf09ce001467180bf290a00240f180471b2a36fca238da501c24cd46528d17024a4aa46574125800a02fc6ca8dbf288e52146718da501c2078c01c8db71b364dcc3cf81250fd9078e09280bf1b2a36fca2380051b4a0384004831d266a16c42d985b521820fe422c83b709ce156c2118447290a338c24e8caf0792063440b88d30eb904960028d951b7e511c99a80bf0b6651d40928caf03c6224428f84e719fe459ca3941e3801204940028caf1b2a36fca239335008e02fc6ca8dbf288e51d46d280e109ce5214a399167194a33fc0d3948c824b02fc6ca8dbf288e00146d280e100124cd42d885b509ce111ca429473076e01e41fc8047194a4d64a4640059b2a36fca2380bf104a02fc002857d001236546df9447266a078c02381550b6216d409280390eb2018c8d2877b1002128c1db807919923294a4684fb26b232b227dcd99271e459c00a8cfd078e0c24bd944a39b2a36fca2380bf0afa108c2238cad031a12868f980aa824b02fc0028d951b7e511c273947281671d648d2877c800b00246ca8dbf288e4cd40f18047024a02fc0aa831d000a108c27384a301660f243ae875f0f3e128464b8cd319ca069cb4781be8943011c0aa831d07921d7c6528d1d28a2063465584fd1932069c65840b39b7e3654a2393350012078c2da85b1000a108c27384a30d8a0edc03c8047024a02fc0aa831d0c72190495493190166120404184a1007232943ae8d13197a1dc4a5e44a182aa16c466f8cd519761174a8087710eee209c3ae881b0a8200ec4d384a109f61c1c9da46c5808e02fc0aa8d95288e332467080390ebd128e6ca9447017e268c98c947e800b36546df9447017e20946df8d95288e4cd4004812503c6001402380bf02aa0c7425186c5079232dc3ac91a50efa20ac2738cde9057511c2738ce119aa117465d81a919c91b166ca944709ce111c6708cdf08ba4c6465d44a39b7e3654a239335001204940f18047017e055401c80630eba) (ReplayFast.packedGroup 6 0x25ec260838f08221984377905322fa0d340b788e92d66029c83b87951006220c889843107da0654385866d0cf24702422c74f13aa13041c786ef003e01c40398243056a5984501956f0ada32ac65848198f4a00d467c838e8f4b016c3a7876f808a010c2f8954d098a00d43b79217193d1dbe02280430be255344e185f526de271a3a7c041008a131c2a184f08b7324341c78035098a5a1487c8910898b016c1c78041008a30842ae84ed0a621314486932f120d131602d838f006a0114020855d09da237c61097950a621044262866d265e444c4e144c593ea253c47181e5014e339212cc66d232500d602d838f00860114038807304b200d44c78c212a9a1b9c4cc861519de4bb488c89892e02261a01ac041007e00d400f8043008a01c403990630ab613b42278c950912163c253861713ea0f647239739206a3b9c809901d029a036430394c884b3016c020803f0086011403880730b7209642ad84ed089e163c30b91992069096636b85a9071e1bbc12c85310a86131444193fd132913164c4838f20762064260916522fe2114096899105664c0212cc6d700820114276855d13324bb432b871b1312446444d84c7130e215c27897010aca1acc4c8973f0a49016e1c78041008a01c403987a504b216e436b805b13161d3c2f8861312021dbc4cc96e92f5e261c4cf92c3237e22640f28839127642f437584c4933f01bc0398d008edf1e9402d807100e609642dc874f1202184c2f8898b0dae0e3c377806f0082011438c86e30ede33f427897af0a9a451c4c3476f8dde12fc26390731312220c85e474f8f4a016c4c582590dae0e3c3778041008a4dbc4c885f522fe229cb74883913321c2c85e86e30a6213168f38988873f185c25e8089807e01147249015085240aa02dc259071e016c0448531265e279a044c6d7071e02244d2839f24464bb444989bd2076451c8bf89e2873f0e3c020804508221bbc4f586e309e212fc36784c7137a444c8398673110655fc4f140898082011420886792236444c4f58d0d1379016e20882590cb216a41c7826f006a26a45028cf10a6214d429e853f133e19e424597af115222944558807102221848888755208a549c22f8463011245ec2aa9039030603641cf804f1bb613143b8876f0e9e1d748d2824100b5267e02080451362267c686c6e323cd33c6502838f04b233c44d68d05a09e33de83697ae940b33dc4d482590dae0e3c37785b9008201140388073140a17c43098d050e161c34298831d1a1a555c2784d0d871e1bbc367957e9a0b0e3c377825900de010402280731116220c8e4907325e212fc67d84f11a03451c2a64a0599ee0e3c12c8cf1135228148bd911f115645fc9b7838f0e664e7a502c38f0dde096439984bf09824dbc5028cfd19ff45fc9cf4cfd9152229c8e4883919f9281612c838f0e66281267ec6d700820114978870b0a6213c467dc6eb0dc6255267bc38f04b233c44864cf3849a5d82678c6590cda17fc67849a9871e51f444286ef21f245fc88d89a913564dbcb9b85f119f126a61c7947d110a26a494749dfa28e08024d4c259254e05bc25f838f21f245fc36b92150dde01bc020804500e65c742a689c72e6e13c2482c6a722b509661c7825913be30844f589e70daa33dc4824259871e26a43d2806d008601140398cf318421b9c2e6864d097a09644cc8901132a1b5467bd2c3084f33544494259807e010c0228cf719f2282433684971c7a3e2c8058dad0d22109c12c958299f31bbc02080450daa4acc44c889310724524385853109e212fc8bd4cf792222434959866d092e5012679c9a90f4a0e3c4c789f50cda194c678c4970d2233b64348cd5a0765a124d4c043008a17c4aa689f50bee4dbc4f847a5a3ee010c83187a50be226a464fc9f90bea4dbc50149a9871e1e940219063193e26a265fc67924f526a61c785f11352195c2fa911926de26aa4d4c38f135232fc88c4c9f8be2010c831873325da28144e189f525ea32662fb89f0940b17c42ff85f5139a4bd49cf47bf86ba43c23d2c04300e201cc831861700823ba401f8e4923ee0e3c3d28a0913ea1b5432b871b11c6224c0c3910a8f4b010c7c980411dd200fc72491f70f4a1efa4c0c531265d1efe0208ee9007e39244749035030e063479c819d1ed91e961c7866d0dde108c13786d50ca21d049d491011132097406d821b055220e43e087bf0e1a1e948d290a101591d0636a82df05ba1d021c7c04300e201cc1c789811336418c30b8a0523ee010c83189fb0dae01c40398617141a284466a804100863ba47c993a9113220e464c8cec93030e3c64f8c2113f601c40398617141a335401f80431302244c0f28ca11c3126060388073193e308430b8a05071e27ec36b8a0d19aa33b4442911108222602502c38f0de24dbc5024ced92b21bac02080450e161c34298831d09e21b3cbdd4c9f871e283450886d519aa01c403984112446226444988392292327c373861726de281433595b699ab01bc0368043008a01c403985f10bfe55344fe4c9f8daa01040228551097e1a9c64f4981871e15540b7917d19aa2602672c03f00863852671c5a9235933860f29566871f0e3c6728fa10c0301bc020804500e61acc670438f99ca338c67886d519e6131c0218601134a267c90b898720c60e3a300cce319e21b5467984c70086)) (q (ReplayFast.packedGroup 6 0x9ee00d8a09003e1b7433e806d00e601bc21184b7003200d406680431a963984911889b2bd609ec7c044618ca6007c36e871b091a194c33e840f00da01cc0378423096e0b6400c8035019a0074038889b1126204442586970d2217c430b8461198e0ee4b28960704e2083c7334617891a194c13c82731b22594216cc06f003e006c16c8a11141a26dc36e86c513de124c00d82d91422194401a89350ce24ea444d884b0c2e1a5a422c64908a11b1616c806f136e1b1444991491089228614f9572908b0b648c7887113b51b1616c8a0d0036284400f86dd2f5223c2037c2d925fa283400f86c500de27bc489801b05b228443288035126a19c48309565113627ec42586970d26125c2f888a113351b1616c8035126a185e14f891280df006c16c92fd142200d449a801f00de01b401f804500e201cc30b899b094e106422889130cca0d7411f90612ac627f230bc2d925fa283400f801b05b2284401a893512262114478401f929e0b644ac806d003e01cc3628617128a23644a18fa122ba12ec49f83d91296124c1e0901691b30b64b0789588c2f185c362c2d90dfe256230bc2d90e8a25621cfc6ff2395006e36289a70c2e238c87d89391842251c00d91f712760e7cb5c401b8d8a269c00d46178d8a238c610803500da006400e8043008a01c403988d91efe3f7437f861722ba3f6c3a18ff3041e1a142dd8f9f019a24ac13e8e7e91b323644718c21006a01b401f8019003a010c038807305be386c37f81930c2e45743a18f831f26083c3428f6f019a08641588e651ef209e404288df27cd23663628c21008200fc021804500e201cc76b8ebb1bde3b4413086171dd216ec48348cd9f62388c1308f788d8b0dac36248c5831a06046fa48bf8f4a3262362c34d003518062ff89488037238c87d806f00da00fc00d801900e201cc8fb817f0c0222e449c88fb19a624ea300c01b11c643ec00c817f0d8a18048fb88bf118a238c38c8035123633044ae88fd082255c433e8fa112c1231661082b5119a2364462898e91b3233415a804302e6231448081e51e31233601a8245048623da462c1732e120cf245fc8e323ee43ec61088d9118a22fc2d486df056a1ac4b0788cc8d631bcc35848e385b2238c8fb899a91c70b644718959184227ec01f8043122607946508e1a873f108c3628c2100da01c403985ff073d238e16c86c5184227ec036807100e64f3430b84bd141a266c2ff8088916b1bac9ec46c5984222d416c807100de01b403989fd11b247dc4c7861713ea00d4495803f0562241c362829f014e27c42fb8e20916b308401a806f00da01c403988b52896185c47191f7123d238e01a892f0bfe00fc2ae8e43014e23da45ac2d9116a2834a5997950bfe0d344ac8949122522d6868855d19b218bc2b787488f4b17fc2fa89fe8d8b308400f807327ba19fc37d92850ace0f6493946b98cb632ba27ac36f048a13d216cc7a5122a1b141b3807100e6308430b86ef13ba22d433d803500da010c15886b905b2241c4a388e31ee60d6c46c48e38d8a245445a867b13ba1bbc03880731842185c1b387a500da00d415886b905b2251c4838fb1008200fc13082df1bc10b6601f80430dae193c2ff8f7727be38847d782d919891ae635c89148f4b245436287a50d734c3c0b788b50cf600d435c968313991e9648a86c5116a19ec01a829f261e05bc35c968312051b160388073122a308430b86ef13ba22d43d280410086238c4b4829f0d8a23f447d86d70bfe0dbc464957505b20b6c75c48e38dde22d44b9894f11920d44471496993ba22d43d2803500da01c415889690d8a5cf447e496980e201cc48a8c210c2e22d43d289691982251c1b792c692d3010c2ff93ad1eee0dbc0f28938922b25a448a803500da010c03882b11ef125a63d28a0912d222d248ac7a5141222d44b4891492ab061c78e49158f4a282445a867b0082010c02286ef12f63b0c48a891113ba255436c82dd03ca4f7c4fc89878be255324bdc03500da01c41584969853e244248ac7a51412195448848e98dd641fa46fc03f0086481a464c2b5269922d645a80350f4a24c41b589a7116b00d448a87a51262308449588b503ca23da45ac0350f4a24c447b8035007e010c4648667123e559c45a48c9806a01bc036801b0032010c038807306ce246ca25817f02e63c62450c043008a5752422d0612ac25a6a40cc36f1031210ebbb93a88f4b1e94213c6d5084e4ea23d2c7a51219206612288a08f4b1b5401a892f0f4a19ec8ec889312e640ec421910513991e9601a892f0086476483089732ed2253a3cad15b21ca4ea23b7c14106251d3e454884b2da51b164888c21120d184e33686928b7b45f42dcc16f1e1d13160538e1a871f012c2de405b8cda590201ac03f008600d426285b90e9e1bac373805b19f627e40f2838f12f60d3c309836d1c21184e05388e8871f16e43a7805b19f61b9c26289f903ca00d401f804300e201cc47480a71c2e5e7450186130bea386202dc74f0dce1bac2dc84c5006a016c01f80430ede0db41c786c512d2338449c438f871e016c00d876f003205fc2dc80352d6a446cbc788c88edf210c3a786d3071e00d4911889b23924bb437386eb0b72250c4e1876f25e11d3e262881913ba255436c84c5103227744aa805b0e9e275401a84110f4a16e4330857b108a) (q (ReplayFast.packedGroup 6 0x1dda08fc0ff023d349e025950b07d248d2212c653109610944304d2582e60ad41a895590fae571a691c5830306578242ec5ab07822172690c0e10e1e1c2c486919e998b19bc2498cc48c47188c3109668887318d431e8439298653a268dc7210e3e186434e915e9a2f20cc41b91952b61209615e82fc875f088c412400f842a4dfc3b880bb001a003c1d7424f906a56e2125c681266e0f4c0658299049e092c4fe803302764c0268ac381045e0bf2689c3fb08da54a2687c50b0af134360b990709a032de456a92f117d90ce6357833899fb22ac9814cfb86ce0dac5bc4cf986d6293a48dc173123533c620890c7244533be06281cb0365089e11395dc99cb158c6d34ce1853e264266ccb2d20ce03244fe4cd3aeb227f2663d07b29bd278e37184f088431c0c34095e7224e0f5c10581410842278c29743d5828240dc106868326020f544fe80c72cad33162bf96050d2133060e581c9010111ce4b4847303f132c614f959a995f04ac656c02d03d932ae4e3839a992b1944991967e9327197464a4431806e00f44c986610861328e43e910d2415328607782b0993f1b7491e4c99839a169a64ac037007a10c2610c6af067930760a489a5293a428a5fac10102f10176080876d0f0a01746ed480f8df20f0433a84130982203c22f401980324362569c0192385284600c919c941b00648844a098032540a4b2c01912c9281600c92a294070064b9249ff80325bf24fec01926a127ee00c95f693f300648b044af803212ba161c019058520d600c883493eb006484649f18032357a4f7c019251527ae00c931a93cf006499949e3803247f24eec019244d276e00c91f890bf006442f4889803222224eac0192251273600c910e938f006489b49c38032429a4dec019213100ce00c80328103006404049b78cf626624d8cacb15de0d6450d49ad9c6209747bf49ab8e2a589a296c0190a5926a69719778934f00642039196934b052409749a38ada2b4a023c04f008d20aebe2882a838f03640e3477782021dda229c04f08a5267e32795ba93371b5cba549998dee484a3e3c65b0f8d11862468460932b1c5c94c48178092205a4c8c2431959263e32f97ea931718f4bb649898b6e5e8a4c3c6dd2f5125ee33d908a903b1b5440e43c987ca0f224b9c2871345084e109950692d3034c6ed49618dfe54724aec2bd2ee51336266969092b319b45fa494f81a25c5a4a5c6eb25210bf637582fc86071bac181494780963c2a4a2c2ad04060a3a4a1c6eb24b124fe31e969692771bd4b30484d8cde5b3236fc6df109924e636b93e48007052c0014935807a5322498c6532ba524be17b94be925b0884a1945c18dd61702023c0e1008d24ae214877c923f0d841ae8a5292370d648c44915a69622a2489d68523ba4eca488c62f0c6a1202486c15502a61c3a180c6eb0601241e2b490e2920700649a8912c92030af448043d180320f42480c70525ed02ce01b80b291fb034c60e48fb829e0634be190ba80231dcc3fe80bd00220f0a47bc38d07ca0e92478c03701a21d42471c0d901c238f23f4c12f0fd20dc246fc705028214aa46cc3c1268522fe03c80770c2921562e9885508bd213e18992dd062d1e96065868923991df606c877c8e8300e401b8ddc8d8b193c3798535109d185e379853527f91186207866f08bd10ae071875e85c3527409942d9892e599213dc655047e0a7c13240899da206347184073805600bc0bf407181d64d9a037c3ef074101b604a817e808b00ec988401d83060072021c14b0261010624b848d179900fe3ee9195223e227c8a98556806b0934148401f8032014c8de401d806e0364a68401993ba006200dc06f1d29006616c801f003600d40208043007e4574039801d00da0064498892d0ca21bc477487411f25007602180450b9655ac2e4401980e60074038803505b24574107806f003101ce16c915d00e201cc30a406fa00609f47d4406d85b2457445f803e80330064036803500de0334740801d00e200d416c915d041e0064036806f019a007c02080431cd6398c727827505be0b747398e7d06ee39da01fc089007e27d416c915d0f49022601f808913e900fe01f899505b201c4039915d1945022600d8a09003e46fc0f2890c807f01bc01f89ad00da01cc21184b705b201c48ae89ab0c2a17dc044403f80da01cc0378423096e00d401f804300e209ec497848d0562242c47b427b88c2198411f842b081e0b6400f801b04f6123450490611136573c94289fe84f701b401a8071056201cc0378423096e0064066803f05c20a7c13d825d0d8a3752170c661047e01b401a8071056219f4207807300de108c25b801f003601040218ebf1eea359c17082df207a56b4435889b0d2e1c74504442b80da00d403882b10cfa103c039806f084612dc00f80410086011446f86170d8a118411f88d91f6a3afc7ba8d6705be56b444d842a88c3006c48684611221237e16c801f003612342458a09121a279c36e835d0ace48f44e6442b808601b4039806f084612dc7ba801f00823afc1708d67003601142158caf207a21ac38e8a0913f2261c34a48d9808609e412e8f808d8b00fc70e82791c65185e036803500e20ac433e840f00e601bc21184b70032033400f801b008200fc02180451d0a37547308e4b1cde118c215825d05be0b8440692d31221) (ReplayFast.packedGroup 6 0x74cbdf4e5d9cba40ac1f590169cbb0fd41f3901e9cb7034406e8e6e9c0708bc11a82fa9bab27548444dd39ba6396c0688e029ba3375472e80dd01ae374272ece0701a239726eac0d901c2034c6ea4117938e13cc08b907ea34f054c0a38e98a34301440728080a33f034c746519d8bee58d28ccc5ff1801465e117823506014626328869710d61d4c9db4dd381b2034c6e9469b8816153234cc69b0c321a628c0c6510daa5eb26bcc6832bcd2ce6a118d7916710fe602b83f9010109760a681bc815f09740574e538092394a8b0c0d501b637428a9c0bd0eda5eda8a6cee9226e3c32004c04f0011451e13c90e2983b040460e4ca580265efa3fac6ff057a0c52005c14d0f1e32943bf800b0fea0e8289bc54d09ee44a6433931d26c1448e1fe851302be1532887c03d24c9443627e89c8a2171b2435e8316a2131e14a44510186fa0bf4a4c802929cd34561958d14a1cb012c07192369f3b18c432084509f331174a808f13a72e0f22055c0dd0ea21d743b6876929be122c0554e099c12062c78942f18dd60bc43684f959f323e5411182151f393e567cc8f9504323eaa7ccc217044a08847cc50e3837a46ac05d50df820e59f23e6d59f01621994a6147a3844a57b20f3c21d29421f2c3e687850f46079c09750d996e62e841b78b1aa19f0514a529488a1934af401950c78bee32c2437c277032221ba295c7010a5542c696685c69c0b17fcb2d4ddda06e55bc91580312b0d264615a834f132259dc36f4ccb8312062c6ee42779c0a332a007c277001d429e0c181811bdd42860a59338a023409472284292021426673a845d1f75424e6ec845d1c754236728845d1db1422e10e82211ef1233646689ada40e26b24aac9551c4525f629a897ca0ff0ea401950718cbe08fc209867d20e22184419889b21aa1a8496150718d561a7c898506da1ca4b0a822c4930cde104c22f91812751410e208842ca073230c1ab88ec9f6b1304926918e9f5f3ebc98f4a218bee502a508ca212f5d265650889949f5f0f3410580810bd208e418a442d8ca6212c403842d2dbe1a427d4c6eb0b661c0c9af4f818dd6588a7bac65f2f213dce263854509e13afe24b84110d2e21ac88896d92079006602880189d5b075c0f64ea187e60a4a742c6bb0d9e13aa31dc63b0c8a1202740c6410c7212021e2c45d2a024e5c1e24e7d887e553a73bc155235139ce075805102d60f42735c2872409399e2bf8d210b01398e67b90ce9cc301ecb494e4f891a41da725c6892e3138ce4ee91da8fbf05cc19e87df1e1d38860c08ee69a5f01f40958d2e9c3b19ac5604e19835a06bc06585789c2b15f47974d63892e358a4ffd57913fd384e2d58ac082db07240b64df581d202026f1c0db01be035470381a31ba934b675a8ea91bde34b474d4dbdaeb205fa6dbcf491f9a15f47e54db58cda5a926d9c4b301f136ae07380e9070d36a620c86810901369e029805506253696a0d81b5035e039c0404d9f907616026cec055045a02026cdcee703023daa6cccab1114a45fa496c1531259365640391110eaa2c1a6c8c1d903e512b60cd8384895712b425580809af74e348144d7996b612345a14d778af2068c4884d75892e122c53e4d6b8316391a6b4ca9314d2123453b4d678b522b026b1c48d15d1357e407834f2d81098613085bb101d349603c807f0561348e02092ff17cd01060208bc109262ef2610cf1d1e5e1a3c79c4ac186aa2b02586c26119752c2e01e803b006e384a584c1732d052bd6a5f81f5055a0a42568d4d329aa05fa560c2430cc218b2558d059222205ccaac85530c563082510c8ab0eaa40e2484c3511191203e4078b0d1212288433986790cf6358a510c80f161a1bbc5588ad1144205cc2e39683114a2bd488893451a4a2b02558cab10daa1b645858d2315812ac64078b0d16122c2c89f930f0c8609340b78ab10cf6357cbb38af49abf203cb418b0c9a47203c586913f049a2ac433d930f02de190c38b89012d062bd2584c80f1abe2c32583c4110ca6125c691855485830b040f74affa5ae1c82575d0af0601203e37f87430d0a2bac8ae8b0716124dc42b7960f15fe2bd42498535101d0cee122836f0675346eb97911f113a346a6b2c34d2965358e5838aeb04962ac244ac583112a1c826afc13f21de2bd26aec5f325e113e637990e110724b842e984f90e15356e1ad8ad89aa34db431797549a9f06eca534659a55a43ec32c91af06ce52cc333976717562e245d08d4d85b22ee26a4c18f1c1d2cfe166817b06892ade36b87f7107216fc38681e1063a0bf232cd21b059e43ec8d783670cb252cc333976718ee307c6318ab705b2410a32cd1570ac20d9c829865921f62cfc32c81e5156f0b3c89f825103e60d9c829865921f64fd4ab38d488cb3455c87d8b0d0b520d9c89f930f20a608f40b78ab71a9a15845728659082243743388b169a9b46bc260976715f9352e32a823f0ce20a7c34b886b22225ab481e4d4994522a7c554856b0cb6564259fca73183e309c59f835b0c0121d611f88749a8b56a44544d4380fa4a826a0c653092e5b9269cc65d2192468a103d14d0c922754103952c9a6f19cc89c4d35a0e6224a699c2b519c534c629a90bd0bee3482125c20d049534beb5f84ee96c711a42bc47bd8ce619b45b142a984b6035410d82790552424c3de4d2d8306)))) (q (q (ReplayFast.packedGroup 6 0x100c87d8563212e335c84891a6999709cc8ae81a71fd6332a948ce5d233e46c26ecc0d301b23762947c5771ca54a2e0c68e22a4f754f41c3524589a241ba91ecf61242738f40c68edc9ca73da472290251ca63b8a139c56f04e5470e347900aa2c306040c78f288ecf1d9c3be4ef5828a053c77a4fa588325512788cfa51f893a8e7178c211d46060478850c581be4582696c3b50cca50723c1cd2d24e643123b4c187031238c2154d59d19ae1d0a139d4410ed249ec3b4915d271648842bb9213248a0aa44b5829723ee108c8e18383106a100c1398ee91e723db480f9015029a03fc0c08782a3870aa40d0837d1fd618468ae8cca886f1afc3c08436855351043b4927b25c61bfc3b4915d271648849228feb2882184414b857723ee1c543a1925723860e141c0923d0806567426884dd0da20c9417c827305523fcc77482df1f250aa61398ff31f8a400c74a82a91f2549ee27184df2b3a4bea922c6ff248949ce696818124b3063470040bf9c923ba47b680bf1e7149367eb8fc52056407c80a8f0d0292038c49a52458ed2491484894411fd60a5c3a1924d05620e1a92bd721127d493631c871502d6153420184572b3a470c26e84d124b149167f5923d03420de493a8ccaa3233c34779868f1e093e967cd85d11f753e1631796c89d1b3674189400f9f7a3e947e58f051d1a03540074d63807a00ec7c249dba6ae39123b4cd630b1213743b489da9ac715bc6b14e0b94e2123453f4d638ed248dc2bb930b1ffe3fb479a9025065e0102462c8c51c163d324edc563232241523b4cd630ed215bc1bb837b02ca153493a896b1fd61354acf89db0356332a4edc1ad26ba04144ed88b49ac748dc6b185910b12425c20591fea35b13947be50c99c4639243478e3c9ac71da491b8feb0c22139438a86ff1ef9332e97191ac8ed31da4665858921912b6e8e99199180201044c88d6315b51da69268ccb248a162491b84db0aee495c717923124e64c643b4915d24a549ce66585891fd648dc308924d09a2137438a838724b30c1c0d652578b1245749c5524d9996162492284db052e48dc0b4923d0d3649d42bb8c21246202dc9269253a44e51ac815524dad52466477481871c91478e8f18ec2a48b332c2c48562999715bc66550c9a5c6469a665d0c906f648dc2bb959f19963dda91ec59126f548de203858f246b350c2a651ffa2ba494c1c351e39dd21a3c76e50c9a19216442c7854922ba0e1c9299096a1930a5c7d5915d2716425e8128fc10d1e40ca83fd2571f893eae20384bc8c2316cc2d886112fd13dde91390249ee308cc93b4f1596960f045a14f119d861a3c7744ecf9ec23b740c08f2e9997332c7b44ea79dc63da40c08f349d47308471781811db93a7e76181811e3938be84b8f449c5b38b426e84d109b63e743684e2d893a47fa176c2ed24ed38363358200908b1064916400f8292003a14ac2950a462112703c41d013d326e8318e07245923164628e2d03063c9a462c1851e291da646287690d1e326a575caeb2cb1381ea5f898a9bff4dbca354df99c5e383264dcc9b1bf23a9a462ce9f118a060c6f04df9831a37fa0e3c1c729b937a64b983128ed31da46fc8de903063a8a6fcc181031a37e23b4cf111c0e061c3b44eaf8c62190422642c185820bfa755c9cd20fe310217dd429167e4322160c2c105f53a9616182fe96df2dbc24b8b749d3b50a40194e53831a489a6f9c04b1ca537ae7bb8eaf1ee2087c7d54ccd9f023aaa665d1e31d4a060c6f541fd83fa3332437c65119cd09de4378277199637cc74e4e9f918a3a7a717d5a71c5e06347674feb80fe4e226f6c1531269161e641919d0ca2161c3904c9b8302060c6f64c97ad1e325c0c08c9a9efb1c1c17791fc9ecf08dc6fa4f15832237f2705ce0b03163c527a7ca2f092e28d2765c22f1be922ee45d8e809d673ae41894c01980230dc600848d1829390e7b38e4303223faa758cecb1d663ac2765cecb0322063c6f54eb3ab56382a706cf4f1d66064c7064e979efa3a5a913cd691aea124c532521387fa0f7a8ffc4d3089d42fe0c090bea3fb05949204437886e335a8fcd1090ef147ce32786d727da4ff28f0c66d2b314776373976499770b340194cab89ba13441834c41995600ca139cc830bfe17dc32886d518ba5024620425784ae09cc65d50bf84ba42fc3c74adb95b62b7c3628adca3b75b2c40751d98ca250148df4c838bee17fc64151bf8dba5dc28b4d349045e49dc3684eeb881645a26f3c039007a00dc6f34eab83da0be48df4e53809e394a74bceeb1d2e052475551d3ac52124cb6151cf93aa11f27bbceaf1eed377e01c803b006e377a8e6c1c70f393e361fe91e09ef73dec10e82251f19470e2bb93e299b71aec66d51c18c6e5d128d6c6ff109d469e6928e610a993df60a691a69ebf051cb2581bc815f0fc42dd91ad015d3abe111821b04423f3c7be47699d5e137c7af40a9810a00dc3ae88f10ed20a7c0544f779f9e3dda8dfc5b70da13f3e108942f1f293dde10e82251eed23c6478876d269d3dee7bd821f1f9d3ae602a822901013ade75c8ec7043e3ada75cc21d044a3ae28d6d1ad0ed146f60f58032a35b1fcc1d351ab81ba03847075199a33246728cfc0e1233d46a62a280809dd7053c0a681451dd537d60288df492573c74711892b1f71422602a80809cdf) (ReplayFast.packedGroup 6 0x1e143c585470a8a44dc025803909b6432494781871842066c72d8deb1d12470a1d0d38d0846044c27b9191266a142c717844709be478c4338e5d23861e1c3f883a1071a405c80f868f1f7538be99a9191022643242a2854709be478c7179137033a3b660c38c209c5f13dc8c891e310ce1e143cd90c905ca38ba75ed39b241206d275dd2a722d537ae1bc8dea9d134f843a84e8789ba4b3c954480190ce00443c541fb9c5e312422c849c815b013c3ac80630fe220040fd40a99c7602a47118fbb1f7202b473a4e3b9c92407c80a80ad1d2902a66f39237044602a4003814d1bde3b5c72880ad879202149cb80bc800f146c3ae80070ea21dc43fc80bd07923a1a054c51b1db238ec0568e89029a02a23a0ce491dd25bcc74a43a39c7602b49ab8e88871f48dc11180df009e379c3a887590ff21fc480981fb871a4dd41e340ad9db2063471d40458e82012c7078eb51eda3d147ac814510ce088c06d90788027051c0258ec31c463f147dc886701b206341f8878b26ce01141c782cf1ef208641828f9a801b037c0a38423270600347248ee9031a4f9a006c0df028e012c9c1843b1bce108c11190bb27da37bc76b83f10eb61d643a887ad234a1fc43c28131001a004c00a80ad29520e8c14f8ebb0be642bc0fd8ebca7db051c0258867031a1e2ca848e38a177037c0a39383084610ec85d93e71bdd42ee11180df028e219c1c7878507e21e6c85d8e38a7cf06f49f2c79b0f3a1e148d294cb02614f86a8283f120554f76080876b02614f660809458a77346ec23f47678ece42ea9dac50b1b414e966e091aca74711c462453958cca56ca447d1f70dc612cc4478faaa71f4b4c6ce9126911f1ca4075888ea71b143c99a4cb38de232ca6f1c0e31bc5027604e817ea6a7051c0994cb18caa32c23d5c6512dcd0a3619387aa812f025c146533f828a4e5245dc8bb26a5477626491dca6271bfc98944398c8a10e2569c05115a5133620f84cca53f1abcba8427f8ce209fa173c6dd05cd08ae11c822aa39b15ccb9151a180724a7a7bbc6d7267d215633a88548167036405943af81c60eba251c6d90945257e335895e9ce730fc2468c1a822f530c0584113822e044c1bc82f309ca138c9ae94c526f206bc2b9850d1892113498c8e53a5ba3dda089c11706f2044a24ecf5b295e3d62089c1170a8a131c089805102d612747399369047242ac8d08081018a394a739c1170226425c24ec4c71ce631240758fab25ea108c855939b04775844a358e491eda3ba48e682e48227045c1bc938d04764de49a8849d098e045c089909726d21b9c6e086d0a71b08ecac993788477584411d534d88b24bd4a35934d1c91451e0d9958d021a00ca11dcdd31ffe39147718f691f823a440a69146822f08ec08b84e51b8236fc7be538b8e265f2c7be536d83423f0a25ed1f7016d10f68fb93188477143481841d78c66191422a4117a6da0e1c0e581170282151c2a283131b3a425a08bc49d0a8a151c2639389097a15cc855941b01025c6c236819f019252c4b5386b30d7a1b0c66b860d022e10f423381db03ae08ea1c9c6e324c21ca427983930c5e0e4423e514da8d645329c4c40726ff03d425d5379835a143c0d85373a68a0db29a4cee726923f529b6d031033a0e1a663ce451dc63a447848cc710cd4d9e77987751d8531260758c48a6a7190431c84829bd73f3c6f553518a1a14540d952cf8e2e4b3a9a7c1410365451e0429146a38740548e18fb8a69b4d5c74a534b9cbe4d5c707534985ba3e4299ad02926f23f0a5afcb05053e2d7a4edc9db1d2149e676e94871e09212634496632a8916fe42485bea1571b9c9d1428d851a42aa2f5d2790bd642bc9dc533380ee07ba87bd0f717e343f430945b58b6a16cc320863917e14c967d4935c852318bc31b82909e6727f4afc4eaf9fd23ccc0c28f64889b3abc7be86330c8a1132991ce411e66060c7b2531fa5120d2a98ec4191222113298dc10728420afc0bf4f81a6ba06b275bd06f197727bc88342f984223adc7c082f885870b0c1b682cb19754c469d28696a5ff193c32a880e9caf42dc18b4e4d967e50e40954dd79c9a375c0c38e56868f4a241a352dd9ed239140c18f34a49b041c0bf51a7a34e4932969c40b0b8a183225bc407096d4b36205908ea57b3a7c7a252a989ba56fa953c0d701c639d2951c55b0b4509ce1399370a54317fc4075235880e48d294cc0db01ba3ef272dc0db1cb502260448f50a51f4a847175259a2a2495e85392591d5112de07584b69d3737c40c68e9aa18b19443298a709edf087410b8f6e9ba743146e952538322063c6f7524f8b2a12ca91bc3f107d640128ffc14d02a63b228cccf351dc6061c7224df980ee4ddc92b42a9880e113a139d7e70dfe0aa438a84e51efa15bc13982971fd6067484882b107092b6e756864a855309cc56d82a90b120a5c90442a984e606742b794411bf20aa41398adb080615340b5927a9bf315bc139829726b22b6a665d2e3041d2b6e56d856f288215dc14b925725f52b6e2b78273033a47fc8ae928f199648dc2bb8073249e136c91892532532484c8cc8adb06d637e2947c273033a158c91b928ea54343240c691e2a5333db48cc8f60a49f1b8c93087290c5e1d0c360924f19ad47fe8ae840b211e47fa8d3d08b1fad332e2b7923722ba4e2c665816b0a9a)) (q (ReplayFast.packedGroup 6 0x88c1108fd2883b3f3c7bd42a988060aa2101c14104060c4a1d1cbf7176e23245b4400787ca1174003439380a2015c23f438f841600ca176ccd3062d03ee37a925b22fd02fe88a91170e3d02b6839883a80c309e42cd40458ae612ca009cd6113e50036006804524aa0d341bb837b2cf6181403080131b7d0186002803d0b6216cc27b8d551afa34f4b3d8daf043e054c030919d092e02b49da8dc6802716cc96685310912101c9c1938709be47dc2d885b31c5e50ec009404585da15cc02282ed01f602fc8fb86e3098e151439483930c5e18d49c5851108f902fe00680fb05da0dec26d80bf12e6014426680c912050bb61d185750746011400682ed0dc6151c2a2850b0a1a143c284871306ee498439495530c5e369c4c483130bce2774a1f42ed8a620e8c0228561001a1c4c2a285090e4a1c9c26d82ed24621074acf850d1efa0dec07d837706d645a41c7441d83ba4cbc60040af815e3b22176c237259a554c38085cd05da1b421d1c00d06f6151c2a283a30a2a1074ac689dc883b0decb0a43a3801a0dec2a384c70a8a5e9c4ee83a1828258521c7ce3d1ec23b747e588fb1f150d06a869355129d0be62b192dc84771914b0440cd883a03320eecdd31ce6124c603406da6a63c22022c0450ae6450c022800d0a8a151c07d837b017e3d9c97a80c9241a15cc263841926fa11f42898511035e01b426d84671d0d02fe2b993b8808b00341bd837701f60114acf80bf1b5601442a2854713ba033404a85631ca502fe00680452b3e0dec07d84f723764d440ee850f0ac64e9405f41dd801a0dec9a741138a8a151ca6940bf9d22406c812845d198d01162a2800d01f60ddc1bd80451b56014427b80bf0a1e143428581a90a8e277475c8f6727c648842f6811309be1394271844c8227453408991ab0f0502fe006837706f601146d580510846151c4ee8eb91ece37d49f180cd2c2a48846fc80950a2a17a405f84df03b902fe05f946b03c70e848a841d79dce063472341139ec23c1447192131ebd01162a281130a1a143c006837b035a54f402284e309be075c8d64045801a0dec07d953d1ba2142c286850f0a12108c1bb84f71d2e078c022961109ba136c9678de708ae119c24e8c492c1238b41d1866507ce001ca5795531bd60be2022c0452695078e6e8926b008a484c846818d2125044e006837b0366003428a837b01f606c4a9e93730e2e0d048d68e2c81f7151c07d406da442108c0d9823b020e42941b2806c81f7003420380fb06ee03dc75940fb801a101c9c391f70a1e40c4006815f00a6269c11785150a2650b44fa840701f6143ca9e920106f64e1c20c84590846122414d834d0a62110421d84df0b92004c0d284870e8219a48c48c8281f7044c07d800d080e48041bd838f02ca078a1c7c00d080e044c07b8eb9001a0ddc18941e39d4e15cca89411381f6143c289888f0225077628a93a48227003420380fb24024e1c07b811306da0774162931e83bb1c5c28a81dd058a134a0eec41908aa18dc883411382be3ae428a965881f7003420393870ac200342039387087611049c1920106f6108c07b8489069a14c426e84c70a8e137c75c938f017e449c9108587233a51ac0dd93790ae6032cb459273115e372428a813d03ba1b42006c00d01f63884bf4840702264e0c2d885b706d607cc6e5958f254103ee089800d1c425fa420384df270603ec00285b10b660d342988c97071e372c65b81e307e2161c683916719d10e3ebf484072706136c31c864109ee143ca3b8ad3273a121c21193891ade372c69e8ce91b4205341c74c97801a3884bf4840702264e0c07d85b10b660d3429884df1c5e325c2c3967a9c5f16c42d9946b2cf53886089800d09b61adc31885b325a510ce16e8f78801b0034205843302d2072c6ce83790edd374e24b8e72999b3a0c13a82791cd9312680594af202d25567d68ef3219e3b0a1e2c3e70789219e76a8e37030e3cb2347c9551d8511ae102831288cf18cc32284508867044c26d84c709ba00341c393692dfe1c042198325130a0db2219c7130e4e0dacb0f86d08743388479b41fb871a0f941e341dd886610ec6248467073603240ee8032808b01140de40af831a38a2054d28b1d8501163cd879d0f0a4694022950d27ca3952022cdef10ce37c2006c113069a14c427b83a10912101c26384db001a06dc9c4952f08b24bd42b98423088248842b085871b9a4054a57901f0a261444235846d036a54cc743400d82260e840068e2f0ac61c4c25984591f5603ac067807709b6131c26e840709be4e0c27b80450a2a448c66680a91c7644bc95040458742003425985731f5603ac0d940138b0e3db2006c11309b6151c26384dd0742101c26f9383069a13dc21192210ac2004c25d9377019e07ec3808141008a00346f88f0d1de63c046848e9b015e3334778400d880e4e0c00641fb8742044c2a384db244213dc0a0840709be4e0c72d80448027108c20384df2706122429884f708b24bd40fd8dd3269a1a3c2c380a90a26004a0fdc423080e137c9c1846d03f638e40d28e5ba29a004e74d800d801a004a71cc0bf24ae51aa717c4db2462158a6f5c18d1c7101160228eee8d1f1d047b643a18282044c26f85470a8a0e848f19191226e1a3c99095851d451a3e08984df23c6051407e84f710ce1e1c3bd8123059e) (q (ReplayFast.packedGroup 6 0x4cd461d4df386f6072c21c8e7b1be650e499a8c5718fa30ec5d38b0127f2463a73dc37b06d64dec7f58403097a47dc99a9231182e2a4c9828b0103ea029c70b4df386f610e499a8f37152605cc5f34439a9ae10e2488c9d5188110e621c81a302d239ec2bb937b1fd63e3434d840312224fdc488923303963a0c7d28df29d07158c81995f31db939ee298857904e639ea6f9c2b1070110e6a6b837b034610e47418eae909321242bc443983463a0c2bc88bb08b23a2c743837b033a06840b481cb1d6610e49bd84db1f1a1a6c1f184bd1be635dc24092330ac61a042118edd1d2a3ba47eb902b1f8a3c3479c80d700723bd460e831f1d893b768ce945a9db305cc5f54eb39d0615e47458e8706f60d340ce81a102d2136c7f58f8d0d3635dcb06856306ce57cc42786ed1d6631fc5498b5b210a2f9a759d1e323223acca434117816e112c08b4eb3a3c63b648644e8b89be3a1e7418e870af20dec0d181691d153abe0b485791d173e344244e879d0e3a2c271844f06f605a434d90972022305a74ccf091fa23f0460e8f349d173a0c745857886970d2c1b64e8b83423abc74581691f1a1a6c2f38e989d5f1a047458e999fd6213a745c6c10d664a52743ce831d0e068c2bc88bb01da05a49bd8f8d080635dc31d931d2b453a1e7418579034611dc990929326393a0e2bb82730a6239ee8ae8c7998ae30ec63c86f907823ed26eccdd901a2397a739c005073a3e72716c9ef0695385611881ec9af714d45664d3380fa01d425d4c719db63f2416d8fe08e63385478b472f9af63daa396c08b2fa909560a5815102ae3a620e2c1db0506095204dc0e101a63a2a008c0110136071439691630cce1cbc32687311d5e2a5c5f1ca8315260964534473197c61cc47f44be3952e2a3c76e8a9289d7314c73d8c14813713ac82084eb038a00447f48be317461bac82f809b13de4a947394be39eca3fa4ac28e4103223caa5d1ce831dde3a1a5abd2e516e913ae97284ea8e633d947168191020e571472044eb838a004427545ed811e4932275cb751fe107160e28731002207148b184eb0af2199c39786e30bda19345d18beb160a2d5c54b4ba38dde223c5d19685114a44445f18c53234630525f1c8a7107222a48e485ff12861b3cb624ba395262f9c5abc35502e63c9a2f6d1630cce1cbc32685ed17d62a5c0b98eb28bdb17b40508b57118a2a4a2f6c6ef0bda2d5e3778edd17462f8c4078c53182a1304208834f056a1b64464824312762d5c1258c708bdb2f9c62b8ba7160231cc98284c1069e090c69987b304d513ae0e291630af2069c75191630cce1cbc27586cf0d82132c2f684ed24920c5a275c6e3228213ac08385ec9dbb1b5c2ff866d2d0a4194454831d10964f1c1bf4eb398b62fac5d58c1b18ee1bcc26084111a6620c42ab4e7b8982569248ac5ff12293006b468734838b00446009041038a4e6c4628a9714b615e40d580cb1d663b720e2ce9b1e9a3f940aa8f271cf6034c0e2879b0eda3bdc99d4c01835200440d38efd0af211646008f2b1dde0c94412942b06fe0c4c117963e9e572a5454b92ed15053bf674d81a718023bde22c85789ddf3a0c1af8361157d3a6e74d8ee19dc20d841ac8ace9dc32c0c1aa8be898033f947a681551e9a3bdc73d80d31802071276ec47108f23fdc7958ffb1dfa3fd427e8ea09833464c60c4ed396964bb45ae4eb386de28d2751c3252cbe209274dca952a3e287a744c6f318b53a1e524835d143d3a0e5818a9506b62ea25bacb751d060d748da4b7597522dd41ab8abe9d072c0c1a78be8872b0e54a2249db81e2276caa74e358a6a28726a1c03d00763cea008c921070a004407b8383046a5f1c00f840109d92d8e11b89bd1f4a0ac2008d0310af200440d684711241276e944936a911303843bb40118022069c8184011a06224844ed88890af206a45b184590706507c1c2969507c638d40084889820e023c4449584998f17c434c488982fe50a473988891d560ea41a18b632381276e81885790352116466384231a863ac44ed4d43ab262482663c9211a8615e422c81a916c640b4784901b09fa331a6a1cd43124139cea148b3f006539b627e88009cb752fc756952c80233da48168e911e12406c0aa80d3037a13f400887a09ca71b04275433f86de0cfa6afcd5f14b938ee5308a51069e289a71cca5f154e0d5c51244cda44e133271acfed1c5f3da40c88e449c5b3d940c78ee09c435ae452f4df98d6654626fad6b915aa0d6c5bc4deb8bfe292a6e9c6510caa289a6d5cf75143935f6555891f145135d6b7a8b7d06b22eea6b7d2b1149e2a9c1a98a5e9a8703c49ac4ce980f24eba669c1dd0939325e106831298931bac9af4c01a70a1e6a56fc0d322a52b4e2fa939e941b44243cd49f388020fec1cd494f86520c9c04048fb86c22ae2471c35706ba2902457c6ef21d21c32447cb0115e6096456f478397ae2f0412c8be68e8319b4b4085568e6341f40be817b0e5e1b8c333857903521cc4a148033138e466c27789111a864292302c66d2d0517b61c8807302fe511406489108b37077463f4587a22a43ba28ac6430d9a28341a54513a73602d4aa780930905144694b97ae8a1f3b9c723818d1ed5078e0f184df2645134e7698f2b030e38d2266cd7514dd1276613848b189d11f6332958688cf197c12187d4889b) (ReplayFast.packedGroup 6 0x315a456c66d2cd605cc19e87db0fb2465442b884b107222b488284a0905b229cb4245b580b61b8c04f85e50b691cf60b990ca8bcb1c0c81b936f1af2092c1ff919b07b10cee02d86e30ac259c42f2967109a2016c389888f0676090c39e80cb0d12251472d89bb105a2e9c5cc8259170526ee33187271dba5d22416d04d1dba1834b3d8f932bea079472480a718291cf6b3885790966300481488a52c52416494d45e58e06016c2b084d1013e16d481b936f1af2092c1ff922b07b215e42598c01073240a4453962910721b642f245b59d061cf41b7882c86773a0c2da882d02e60cea45dc4c12d551cf6268873c905b2c245a5473da10a1cf2350c5f719451a66381820d2cb117969b785f12e6e1c34278831d26ba325a21cc5f723010ef6385821502ae0ad41de85e480b7016c6408beb06b2359a02dc43900b6315c5f38481a73e19cc584405b89a212045f48ee100b5120621c84d1105a316463d8ee10bee328c61e96851152215c42595db10ca07dc1dc908516ba1a24065952d2c36192414d848109121a6219dc36f20b60cea250c9bb137e31542fb95d72bb63c6c43296d30e16085c215c15707d210aa02dc6d500b510e635089e918fa2f9c1ac843904961282350c6a117d23b84ac546a1905a3b8462c84d111760af4b4288a7104220e48428b5d206e55fc98083b90d4204b428348bb93da134404f8ba90db223245ae936f206e092c2f883ff24560f6483284c9063a555cacb8c96905b0d64ac545778dfe27ec75b409f813e09cc298915d0aed1ee6bc488932292463c3dc47fb97ce05cc62b8c7d17ce13042a9911f2ede2c023dcd2fd187507160e283128eaf1b54287ca39261913463778e88898b188cb41409f89a2027c54b84d506ce14c4268809f152e13541a68a930cda1bbc52d836b14921b644648a350e6a131445344d58cce2f8a262c8390e1617c42fb9624813f027c82884d0813f134414b809f098a0d3433384d50a1e02dc462450f89a213141a684d50cce0a5c04f84df016e09da26ac4d1098a0d3433382971fd6027c9ac850f0e26458c75892f3284213547218fa91db9143e14b84d1098a0d343339359013e137c6a444c589a20a5c04f84c523ee143c26f9259052e12f2287c0b725b913ae0b28f8c898b134414b809f23ee4d646f981a9098a1b94a109610898b3facb8f829723ee4d6491a86e30e26136c26f808906d61c9c0f6958725e613ac60b8b01260a1312275d3591be615e445d807302de4a3c14d82b10d1258242758c5b17d62c1426082430f7113ae298888f0cda5a1499788a9114a444482c8e8709d656c4919840d27221202268cf2b0a1e13443ab943917451d5e268809f12d60a5c287817d02f60d34904942907060e147178033138e20d42b1841b23c9134670c850f052e25ac04f84d125ba3a9c26a8ee489a3143c70c809f12d60a5c26884df0ff63b9485391d08a1f2d5c2878d670af20a5c7f5809f105a3bdc96e8ea72fa60594504875701963e9405b4d679db2359a77bcb571c3305bc3fd482d96ae143c2bc809f0ac610643fd816f1db21d5c70c815f224615342038e4a8eaf10e441696850eae2fa23fdcd670ff631643028c7c8ff71bbc3fd4d6798b63204914930c96af027c1a68b568a1f40c404f84df052e143c9048d669a935a8c0c98d489ddf15848c98a6896bf0a6c8768b5e9dcb4c7c28a86bb0d8641ba759ced11ea206047944eaf8dee1bd462a4e8ba3da3d12743cbd723462f0239ecb290e7a2d2a741c66d260d20b60b984390c0a20b23dcc5530f72306a30cc6190e4139ee0b78604905b19b462c8651105937ce2878d9b89be40c26b3cd9b1e6d31e626f8fec91e3178430f8be485db563417644399526315c21c8c7e8b6b315c63f939f17ce2d6c5d386f91191027e298937b013e09cc93a8577a6e215dc63c409f82d21a6c04f94d706f24dec20183fd0b6a067482085791aee4fdc91983252be6359a2dac09f06f216d44784d6796ea3b747f945b586fa16d482048f1813e0df41bc937b08060ff40b4869b29ae23c46b3926927ed359ea6b81690d364dec201809f06f20df44789667266a315c63f8be718fa2d6c379867b0e6a0c9496d875691e33a0c99a91f724622a4c63f8be7182e2c04639968d1acd16d60b4869b29ae0a5c4b58feb0336280c73d4559809223c204fd4d7013d0e4e13c827d1f2d027e0b483930d36027a21ccbe70ab22d6a1c9d2fd087209cc942853118f1027e0e58439013e0e4c2da937b1fd6280c0cd819f019650e41658ebd1a4a07b499a95fd160116d621c809f0726072c9bd8feb1406032c2da834d06f64cd463f8a9317ce421c5ad45b59a4a0e0216dc47f07fa16d4039936517ca178c11dc4830c6a08ea04fc4391be6027c7438b3f285205f49bd896b07fa100c7558c410c6a192431e9233068641ac361931b0bce0b6a743c09f033637cc21c937b1fd60ff41c08e870e564f0433384df1a4a0b049b782db9dba409c7728fef1fa60b6cb144e87a0ea29dc6158c3f179a30ec61e86f32d1a0d6436a9640894331fc62b8c7d2d1a1bdc8af409f9be641046f9838108724dec741871309424fdc9e086670dc618bc31a863709a24794692932126de027c0cf94950625027ea0d81b50532027c4fe83110da13a0e74d8ff09be710e41bd8df3033639ee9bd83fd20ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bba581d1110e7927ee47f89fb18a22fec5dd96f515e71b6415a86f3098205cc57949fb8dee27ec5e9867910aa1cd2169c8390db2193c2ff82d319c52bce314873c93f72bcc626867913f52bce33689fb8dee1cd445388a522221cf437b8b950db20ad4313c4c10c4d23fe97688ff17aa2fe432889bf8daa502247fd2ed06b22164627888f8daa48748c748598ca20d6436a87d490ab23fc45248138ea64ea23dccb9312122d1213bd56f26de560464b802b00e633a41b6935d016209da02dc05b25fa010453b8a8315261ee4548885507825ac48fb885914d2204c230485580821ee45418a93152229dc54a86510cde1b54b5885f710a6438442b875310da222c38e86932ab6575a04fc41121b9010602d809f21f6016c97e87b9013e016c37f804118ae2f5c62a85ab0cd621548488b4a90ab1b8c12292fb23ee18bc60490550ca60d34316404180b6027c3dc86ff2122257497d862f0de6223c5f38201179a17dc20983c123ee010442a488f89821bcc4df89fb111e0d349fb49fb96b22d0c78a91f70bee104c59c8854911f05cc8fb966b111e20cc41b91952c6e1ab415a972d171926fe0b98c3b174e104c1a886d9056a099a3dcd15d00b50ce619c95ca89ab05cc3ea861d0aa9027e02d809f18ae31f436a87b916010c6e26089fb21a9027e26a809f063631ec02d8c5925fa30f4b588853222250344df431b813e016c18d84d495d317dc1b08a8f853e460218dc6d525fa1bfc16293a90daa226c44c8857107259545af409f80b613549429603013e0c6a2bbc66506d10c6eb018c3d082619bc2d986fb2f561fec5d482c5228a5e745d18b0316ba0a7c11f86b918ea1b9c84a85770636271a3fdd28713de252a04fc6510daa5e74b1e8ba3013e2a3c38e889b1126212c8a487fb231e41c457947fb98562ba4447956519624f1461b431ba50a082c0d3831a89ab016c26a8be902e631f497e8c3d137e19bc2098833106e4654ad88b028fab1c74449914902e615542a9862b0d5e1f5226ac6d509aa016c3fd835917ae2f9c328940916091fee3fd8b568bcb179440e47fb8daa1fec328871d1136224c8a488570dfe4bf438a965903ee576c5af8fa9097e5a225afc6510daa3154a048c3896af2f5c5f3865119ce2c1697e8bcc8bcb09d478d44d580b62dd42f287fb16ea016c97e8b0500b6489497e86d50ca2135454745e5a5fa1fec2f28b0598b22fa45d486f309820ad436c81730c5226fa2f2c6d50ca2027c54789ed0bc92a3e5cc9409171927b636a97711126420c15a81732c6d135632889870dba224c8a484d50bcb2f5ca048bcc89ab5134b839520813f2d2c6738b4280b7016c4f68a97013e0d9c26a409f80b627b404f8a9706d6135204fc05b14922a5c549866d15061bdc39a84c1114e27b402d8a9715061bdc52d82b519c62a3c370809f0db23bbc95d916315220d342f288c9146927b602d8f2a84cf18a42ab405b84ce016c32c805b13da50e41338c5b02de13045828c810aa6447c36a889d2f1127b61338c81160a197c4f68c5b00b62eac93388932292463c61f8b5f2e862d5c63f4b5f99022c1432f9267112645242dc4b5799022c1432f92671136475c1b08b5f23ea4b042688c7693f7447cb1d49ed84ce016c32c82671902016c2b18b0506c227b41b28fec93db099c62d8c1b19022c141b08c9f175527a636e8cde937f31648658c3c93771324952488f8982463c8bd8bfe894319ec8c94369876a0da2096c12d26510da6373958684cf016c25089bb04ce315c1b4957b1d065e2ca1c481581ae205499d426780b612844dd83692af650e40be866706d241ac11e943902de50a4741966b111e5a0c4e08b4b18125f244e3829f08221c5cbb48fa903c23154a918266937726ec02d84a117322bcc1ad8367243650a433393f518a607ccbe4975e9377016c4dd84a116022e9c1b3921b2852199c9fa930503e6559c60b49bb8942016c33683672436199c44784c1220a22a44529111239245ec5c18c150f6b17fc97844a180b612843da8c5718b22bcc1b093b71136475c4dd92b9169526ee62c8af306c2315c13d81e12ed11ed637b87b518fa2c0432f8361098241ccbbe47b58942016c95c805b09421ed415f834d064a4b9c68a83810fb3072c15847b58cda1bdc64a8b5d16065da411f87350caa0a7c0f087b5115112865d1805b0fb2315c62c8b9915e6194483086dd017e226c44c8c2b23ae215c425883913762d2c6798eaf094126eeab2969b04f6314c2688c088fb3016c37b87d922fa05bc4dd8c7d257e2e9a4ddc05b115b39ec8be47d98dee2e8c74187d922be31f23ecc7d917463a0c37b8ed30e6a22a48eb915f17522c0c13d88a103c2418c63a47d99d061bdc5d1915f183116d61e0885485d3092c103405b80b60ba45f58be72d0a229488891f71d0d13460f09062890305cc3ef86252d050cee15a86d90c510ba6268805b013e0cec62d8ed909820ba45d5836b0cce306cad2883323ae0dac15e832505fa0784bba8b0485d30d4415a86d90c525aac60d8561160a090c19e87d90f8a338c63b83b520c60ba4276433b80b60cec372833b00b60dac97586670e2613647d4888f0b6a120462b45b58cda05ccb418c551c26302219dc05b067659c42da91f72ce2223c12188ad174e2e0c5d2866d2cd616ac31648ad89a20ad436c88ad0fbe) (ReplayFast.packedGroup 6 0x223e5cb8af104923112437d0372ade0e647d4484d80b600fc04f855d039a5e548fb90d1109a2166377843da4324bfc86891f70cda157439a88a91096216496e8ea7087a3e0242cc1a92b0a148cb08829b28421a5c24491de909b16842d185492e5212dc29147b7ad361edc88144f596122cda133c24506de463204fc55d039a5e54a5991f7243243441a6864d013e13d46278b6b184e19f413344f58dde13d48428b5089eb1bbc31681730982104445d84f506762c72316cc0310aa2e1a04fc9590c9a027c3168b5504ce304a316c9590de609dc1338b4910aa2c82133c24502e61044316869f04cd09de3798c0710aa2e2204fc09f1ffe0dbc86c8b4d04922aba04fc9592326027a124c5ff1321027e5818276807f092497e803f013e092402d8bfb109a56845e38bdf098245ec88f88ab09225e0a426c03f013e016c1248bfb166215b40e6884d07762f1a426c4a117bd027e12492fd013d1d6e7a88e3103063ca204fc05b049200fc04f46d3992217dc64946a59906387a350c35106aa2b1230fc6c109e1092e065958d03621a840d9409f813e15b40e696b52c9a5634b8f8073021a275412589a2813f027c24ac56d039a0eea19fcc6f1916324c3798938813f125404f8b6d16a647a4584409f848a12540b9833f192631bc6488c290ce2194c26085ab013d0cfe8f4908106de05cc39b88a522224164686833f0d5e5aac5714495892a2db45a981732d0619b45b44495892a187c346c17318de30a45dd86f3098222ecb7a833a8c3f05cc1b7867b0dde24244cc8b9e8bcf324c6488c290b56194cb81450786de05cc4db403f84924bf401f423b8daa1c2a01fc03f0492016c11d8bf90daa194402d871b113220e444d884b17c21304379898312fe15b40e6850704021a944b1881d1e36575c599853904ea24b47a94507839a1b54328871b1126452444d91c9113215b424a8b7d05a62fbc8a58bc92b4a05bc0d881af26324d7492c423b8476141a248c7030921141e9768bdc847708ec10093b10dea224c81d915a847719440e6856d092a4bb45b986d50dde0d7c8df889b1132212c41c85070e06124434085b30ada0734ac685f10bfe531c2f38bd9040a187c1e686e719b2020425580c5047606c2283d6d30e1614c4b6e43bb894e4a8a16dc66b0bee576c2e981f70772332201fc2490776016c12487030922073424a850705b617c41ac803f18da2d544f68ba0807f0d643468b6b177213040b982b5007e58da346c3590d1a0d6433886d50de64604bb8829b113255f41c342db839a1c0c34095e70ada531c2f3820507a60f3466c84ab0102168c2d280c509ba0b6a283c05b092a1c0c24892ed0a0e1c0c24883590ca220649d88b1b11260ad40b99083067a090c55742db85b606c21ddc05b039a0d642b686a507761b4c6368c6916aa1b5433585f7048a460448d827510391b4e1ac8859191e1be436a84c102e64c346788899184e20e4253914b0ab632242cf85f524f917e6612914b0ab617e4642442b8ab617dcaf843bb8f7a1b4c21583bb16a110ae1ac86511032248c4928b4f27621b542fb889b1132460440e896310ae212c41c821508562192369c7bd16111a962b681cd2b1a5ad4b2686a180e6043410346278daa1bcc15a8627256d1a3659086d50de60ad431391be8bf317fcaf8450796a22e743778908892b1c0c2b681cd2b1a0af4b2c951d165a082c10284ab0276275450244919af2092a096d037025a4c0222dc27d25a1099e35586a50d5a099a1ddc6d5048a0dbc48d42778dee421459a424980b6411c13b8249092231b46378be1186a31a48f08359082616ac9db889b2d8e2bf2123c5ab0ca21b542fb86f12ee2460444d889910ae212c41c95db0ba61a44aeb870b042a0eec24a845b02ae1d6c43087ad048a091c0fc4491849209dc2488c3318ce2f7c148917e8923092413b849106b20ef428380bf1861141e1ac80bf0a03194437a86731342267436a85f72ee246044b1881d1136226410a8857109620e42e9842bada610acaeb449197ba53845e543bd817e30ba124c2770d420ef46488c51141e2fec64983c10cea1be42d584c108261cf441988311022215c410846508be213443e85010a0e1a3424885f92a925cb4afd8771049202ea1dec6a104ee0ef46278bf906b2223a230d11f113a4c321dec3bd17aa08041e08651231e20cc408885708c25cac43e940917922fbc2f886d3243d0ef61ac886f0ca2478462589b9136a1be436a85f723021c7444d889910ae212c41c84f92bb6174c34883bd2bad1a8697686a1189a19e45fb96810e791a86976827711fe2f4c350820091ff09dc8f08b08897312e4b42483785363c6a13bc05b106e09dc6368c6f17c230d4328866f06b205cc209930d1136224c42591490aae1aacb9688612c622d5213bc277186631ac5ef968505232294888970684ef09dc5ee8c3106b202fa13bc65104ee44645e542778ca20d6440c88ff26de17c410687030cda1bbc36a91810e3a0a6c44c81cd2cb20a4441c82772e6e377247fc65122322d02351c6a30901189e44991490c4e226242ac4c102e60cec39e483791fe27ec42a8c5117f6324c337817308261cf44198837232a56c458c4855960a2f4c5fb88552d092c1637b8b051607482c58188a4960b313438196590cda07dc1068b4706de1cdc45487bb10a2)) (q (ReplayFast.packedGroup 6 0x389c7a38183031a3c848528ec6883f1b4c11f8c930ce231bc3798327065212ac2d285a30a62136c388888b23ae179c1d78665014258321e6cb19058a15b40e6958d0a2a1c0c596817b0be22524645860b095616942d186e724890ef6162856d039a5634381838f165a222c0bd884b10fd082601883dc83f3016c25b812d03f2082495586d50dde4c3444c8839071e081c877842b1739082602d84b7025a07e41de86d50a025dc444d884b0412081c2158abd16362e6c2fb8cb08413140436a9771113220e444d884b04110ef697681f8840f15b40e6958d040d07e625b805b025a15b40e6958d058a07e42488703165a05ec2f883bd16aa31b42808afd0ce22a3a1dec4b700b604b41e692ab0daa1bcc1de930c83f312dc02d856d039a56340fc82079162032c8768689040e0ab4833841f0956120a215c7bd065a0d7c36e92b721de226c44c8893109620e481d86ef0e6e10ac1b88b5112462d3c49287e30ca220744b185f72bae3c6c10a91d906425542215d2b7113647242158c6515f216ac32f823f2c865c0c62f914b181d10ae95b889b109619442f292b71136475c57b95652d3631748a58c0c83f3016c0e6856d03f22c845da8bb9158e19dc57441f9a56e226c42581f918da2d546348afd0ca2431a0fcd2b71136212c42b88990dba0d7c260842b16d624cc5b3893725c21944aed8f1b0cd617dc4b182b7042a07e48ec853b2c7110ae95b88991072226c42591d723921b7425c855708562c5cb21914b191110ae33b86f90ca210aa2abc6770b562b842ab8c27162e08fcb8145578cee16ac42588572bb63c6c138829f2e062b9225cc6dd06be323c58986510ce21bccb4c85f8841308242b681cd2b1a0b14381838f165a1bbc0bd8b5510fe2bf2104c56d039a563445880cb0f4a5624104817d228e0f4c6ea43cd80b6194409684b70daa1bcc38d83bd913220e41c7c56d039a563434082c50e062cb40bd85f10e1a0c7418a8317040a082c2f0813b0956473a0bdc703228a57cca638369079a08140bd813b1b490da638195f3298e0f4c1c7412d80b6411c25b83bd06d212e46498c6f18a21bcc20984c122fa05bc2ab88331062215c41096b1025a324225cc369096e4ae425c4763a4421a9225cc3bd097230cc6358b9f00b62bec3b186ef0db25a1445488a7114a472441c91110f6a435463084bf11451d8e57d8c112206335440146a78be2488462144b9877a12dc25c8368825b0b1409644b992da22b46264369896e016c45083bd06d212e22dec57702de0b2a25ccc9318a22db46378bbb231e20cc8eb886f16321edc4268c2886d30ef425b85bd18d630cc2098b53173e5a7c39e8afb047e0a7c35c8c610f6e304433284b9286e05bc16583688ba712e42aa45bd877a5a7cb7583bd2d3e2e545a38aef10b2313437b84c12cfe444c83988a70822211c3d782d3180a1d8c62143bd896e174c95c84b70ba6016c1de85bd111e31b45d08afd20c2224c8a488991072226c40391c90dba440c3da8c1318c6435425f86a71147156cb67488fa31e447c44e88bb10ab4c9c563469fa0c25d7457245bd986a2e5c57885bd20c10ef61de896d017e14061af836115790ef62e984b70d3e14043778b8b15ce418444c88390dba12dc162957f077a30c234fc5bd264e4adc55d45bd912645242de45d3896e016c450805b0ba6073434f8ba1186a2d54636835f0dba104c328871d1136224c8eb9149111e0ebc45186ab1a76060c2ab469f89822154209918f1066447c44e88bb16422ee4328869f158d22ee44e906124ce194458b4855972e2d24627865124ce226c44c91c923ae212c37982d3188a215491085f119622bc242acc072d362bc22e9d2ed10aa174c58d9071157921566188b8b06be215234fd7890d3e228a450c1cd25cd223e88c89bf15f921fe2f88cb090df2eec1ad8b1890b32e541ad8aee90ab4edc449903b2d0a30d2426c27b114207848318c8a8ec7134413d473d973e0d6c57d450198660d8457343bd8a020ef22e9c35f017d12de04f803f096e016a289c2432b5e1ebc8a4908310fd092e248824a896f15b42ae91f721a218bc28997950ada07342d08263ac22508496e409f807e016c866809f007e098c02d443d8be217fc9108bee875f195414f823f04d10a4642584130cde2efc246899f085a2f62131c55d039a5e54a5991f7243243441a6862f0c6e0a4467d8bd117f22f145ee897512e22b545f686790dde103c26080a720ee0794ab8918f09122cbc41988310b4e2bd48e491d7104214c479e8d0104c6140c0a383ae85235e542ae91f724320a440e684b70ba610f442c8be0887b47dc26086f3087a2f247278ad8887b5e540e6843c8ba70a444ac85d316662c9c12c8b228ba7104c2e9918f177e2b345ec957116e5174e419911f23ae22acb428bc916fa5a6c56c44b78b42168c25b954f03664d74b08429197aa2f2c12c8bbc813f00fc02d90cd013d09de2ff91f2813f016c01f809f0e2609dc1488c4f18da213458b886f0de6323c2d583c10cea104c39e8ac11066447c61388570ec6174c9e28c88909b0a446368c4f17720d445794291af2a1bbc8fb94b3069a213414897ae909b30c45c98c0302e6130419d88ba84ef016c01f884d039a5e54a5991f724320d34447827718c62bf41248ba084ef1cf43798277106621544039103158d) (q (ReplayFast.packedGroup 6 0x130483988830e1620ec2bf83f50bee05c21b4d21b06ce199c59f86d90a6a1bdc22c84c120e61ebc401883b110616042bf870b0e1e06dc18e837f05360e8c1b484310bce265c69043698be2243c587914506d10e8e29a86f7098241cc41d857f11061c2c1fa8581036e21a497f913b02e10b560f2826a823b081c01286f7023a14d42609073107616040c286052555047616a80250dee04749768b7b210a366458f849117650476103802505aa14d42bd811d25da2edc99786050b7a2eba16bc5e5098234d216ac025040e1bdc29a86d905aa1304839883b11060b462c0870f030a0b4426242d585aa0b5c012433f9076220c73342d786da081c29a857b08b23fb47f88fe70ac63fac4b5829709be108c20c83a31cb647540b5894f1f1a129472542d5804a1b6410385350dee15ec22c811d0846130497690731076220c2c0857f0e1617c41fa92210d4a173c0b88a0b140e34820b8c6f7098241cc41d8581037219b4b3f8605222658644538171082a208494f41c39072348208ec5632c3a3fb4818902d1ffe48d413181c906f206741bd81a30d363cd47e08e91212e1074396411b86b223ea012c43323ee0092081c489108900961038025177621544ad8957158e1b5444c889d0de614d432f882110721d5465e934322ca1c3c2c083eb029208946a74025840e10cc012850f0be2120c25c86dd24420f0cbdc87d50879009610384330846009401b86f30a6a1b64260860b014a030441088392686140c28290bd0e1e0fac0a485f1063e48848b589350f160cfc09792b70206070a060c831107e17ea012c32d040e120c219857b0de614d436c84c10c1603047f58297004a4824165931f0aee0acc0e1913519263ddc64540258906391465a8e3709be37bc08d811d093e0b5c16a8e1b1c5207d40f680252441127e26086d90de621e430c881f04de1fa48b240c1865a108c22c8e3f205a3ff49cd844708863a3c807902301ae0fb41b987e50fce1fcc3ff8773074e127c30080c08c33070c43d91350f66324c1d78b6c8c172c6458b8651197a17c42ff9221101d10ce10384330c1635345c4460b8cb21b6434986f30c5210ae15a842a8867182c2198619242e189c5e4460b8c162eea219c2070af6120cb0e85350ac6391421980a718524c34449889d22921d542fdc5fb1e1d1a4eb7c8d5a8d1b0d6c12182b502e61f5c19e4677892e029c811954f1c7d0cee0b9833a8a1f35d42878bbb261a1bcc29a86d51471143e6ba850f0de614d436c870b15622212287cbfb0de614d436c850e87471bdc33b8d6f25da0e8a33bc66d0cee4bb45848b7a8cef59fc4558755114a1d4c4538839104219b437b8987098218145849113268614d4b5b86d92c321414281817112f210541f385810e1e0524698929e887b2fec328843d1979141e2ab968489eb1bbc5df855722b5128627a84a10cee141c58e467786a21202250cbc509422cba27ac57b0cda59fc455875509ea5adc327cb0916dd13d6b3f88a71072208433686f70a6a1b6485e8bf30be217dc327890909e9193e1009343077257ca2a9c1730de60cec2a9462997f20b645e446198d1a2fea305d217171117ee0c185808bf348849ff88448bcf56bc31291928bcb18648af4481856a1202280c5010e7916fe2d186a116f5168e1ad835106be2b5a2abc8a9114a3654455451595f22d446358f7517b912e65fd8b19056a090c3ef443388662b1a255cc6f17422bf46368c130ca21a7c05384971136201caf0448390de247c1af8ac688672c6464f8ae4885705cc26086291e1d107e2198fac878735d45fc8c9317725ee41e143cd8c9e16fa1e1c6dd0fa90ef62608740871f45f45a8417b82f60d9c25b42b9816a5c4405b42b789964f0a115c0290aed081e02d817b03f3456425b417b81f64bf409640fb80b612dc450812d096e016c103805b025a12dc0fc83cd039a15b40bd908123d208ac1c78bb7140e282c6358b1516d24aac646823f0b56130436c910501f640d47b588a9114e229415c82b70bf617f48eb8839222224342a894330c3a105c20a95c104d10e3e02d812d096e07e41e6817b078508ae11583871a4a423a0bdd145058a15b40e6958d0a2a1c5c3408703165a05ec2f8841f2eaa33a4058838f190e2edc6358b1525e207944238e171e7e45240c18f0e871f0e3c5cf8b1f158a2ebc37b86d707790e3e97f866d0ada0734ac682c50e062cb40bd85f10dde0e3c44588832392212c81d86932cfe476c3da8afa883f15b40e6958d0c16182425589ff010216942d183d311e233bc6558f3287870f0c5cf8b1f17662b14b3f85f7083d0f0e8f4908108b210ac4eb89d316a61cf457d8c670db2195411f829f0b5617dc30993df10da21ac18f832121c220e43d8903d10ca1c2c1d7841507d20f0c05294fc88571304b3f88a9114a4724888917b08562d9455a8b3d1aba452c5b0442b898259fc452911122f6229c454884b23924204169842b0caa0a7c6588f1b1906452c611442b95c6452c407441fa1fa32c21c7c6d9071d0f361e6820799e6081a1e6cc93163219544379145177615b40e6958d16da19c414f83cd0da62524645841f063a0e1c7308d25211e10ac24484a70d2a30a443587b12d3510ae2d285a309b648ccaa68ecb10ed107e6498b6d10de2eec58c86d31292322c36c841f070e3984692920d211e) (ReplayFast.packedGroup 6 0x7a48c78831223e20e444e928d083a2eb436a9217217a4f145c341e9804a04b406081dd03d22e4436a921716fe0904162d0bd197a221430e93d4848317c42fa9221171d07a65c986f30daa14d432884c1275232f444c85f1104249fcb0340c1804a077406081e9025a0b541628c6718d617dc24986f10cea16ac20986d915f61954348886d10d621a443990e11072444481e880b0eaa576c3869437048208fc2318583042e11ca162c41318d619bc1628bdf02e65c1c68b8afa858b04b437d8c6b092619bc13992850826276438a8501058a5e7457d8b2d16a6352c14f823f10ea1ae40b78c1118c238b492142d583ba009406081e9025a0b9c95b8893229250dc0b7970705aa0e3c5ee42e786be1b743378651130e124c9d393d7112a224c8ec86af229250dc38482e685ab41c457c41e9825a30cc618835f261a226441c86dd0ca207a4617881d2bae07dc18e839f0faa2f2a0f4c65106be4c3444e87551126452444d884b23ae201c8e486dd250a1f545838bcb17fa5e745738b410f6a09ec6588c2d03c217c433285c92456581a060c1dd004a03040f482d486371bcc43e925f0e210b56096918f1062208441c82d5083a236464642d58db24d0cba090bc83d30c6c060c02503d213040608bd306a2154a060cc4d025a0b6460285350de6130421e87b3106220fc06091851e1e1604315861d02de0b2c0c28aef0aee0b54621443d8db21fdc41c82d30d4e1c2a0f4c1dd004a07a21b4cbd106d2311a0f4c35f0dba4adc449914903d210f426a8bd0887b04b495b88991126452441c882106be1b7426a86f30a6a08ec9a18963086317c41dc9607040107a695b88932292503478741dd83ba00940f48b8b17422e7c28080be83d307740f48025172a25b45dd41e983ba009409681e90862161c01281dd03d204b42188ac70906197c673443188462e5c49e89410dee10c436a8535250215fc2c08d21110a41244414431992a0d8455d41e9804a07740f4433f8daa5c3a0f4c33f0b0e2e2419f812d158e120c0f49134867f2dfc55d83611a71077601281dd067e04b4619843118de30ccbd788a9109631acade8c61092615ec21188ab0eaa229488886d913a6275c73185830a7a14fc0dd9221076a15e42f8901321aa130c832831f24c910c663797af1152201c608917515f50cfe01281dd025a4adc449903b06be0cfc05f968518610cfe95b889b109630d419f8c1318da1eacade85f12442318a19fd2b7113a1d5444d880706be1974b5789e883bb009421881dd067e25b437b8bd306a21b64215433f804a10c40ee896d025a1bdc4d989af0db214d421e848108461304839833e890304b42bd8c0515de587405385790ac6390221ec5350db259fc99788a7188620e485e85f124422fcc6024433891620148ba4431804a04b40ee8c5119261076249897c83bb1b7487781dc878702e48f741dd804a04b436e92b7113220e44499149113a1d548c7857b189e42f4b5b86170be207749108c44874717c43d543698df210aa103d44d17a907a644d880722e9070e1a8842a823b17c43b14025a5fa00940e18207023a2e8455e8b9d2d0a22942ab8b812ec62dcc1aa8ab0823b04740f483692ec61bbc3468bdd0cda1954b4288a92392212c3da83a317b10da657c9685114a199c1a6836715622b320f4c11d040e07a41b486ef0d1a13d45ee436983d2486c1b3961d285207cc1b48c0f18162454b424369aace07942838c5e83d32be42838adc823b2bf432c8c6d0d262f8415a824302e60cf43ed87dd2392212cab487b5023a304a0e1c02503d2070c5cf84271739070e01281e906d2070c37786d90d1a2f743ca8bde8387081c01281e90786108c22c86ef0db210740e18c6b2d0a4cbc453896f18c1070e36c86ef256e1e54940857f1132273c4e581c30b011076103802503d20f0c20c83690a0214f429f841d18d65a1445491c910961ed46308665244226542f88cb116a5107636c86ef256e197c3ca913925024afc44d8899139e272c312867b02de475c41c973b05962f3c2bb92d8878715ec28085631fda0db4b0e8e4506d2029c607958b18210da657d8af90dde1b643ca41e9840e31bc5d092b71136212c8e48afd18da12ac3da811d98c62bf4910857720c617c40f48cb11cb62d52012c025023a081c168834d0dee13048398535107616042bf818509121814b418f0f1bea254c33d883128522cfc58e882113aa5d3c72542d18dee13048398883107614d436c82d0823b0da41038025023a1bdc22c84c120e620ec44185350b0215fc1e184232ec610745bc8951129a1a8c690441d8dee1304839883b0a6a16043d7866d265e1814584911303062ae45bb862b0c3a134413543c3840e009437b811d06d21304839883b0a6a16040dc81bb0afe200c3d7857b07861284137841d0cda193a20ecac316f225444a68b870486144cb8a926f20ad0f0e37b84c120e620ec29a8581037206ec40187af24360d9ca14961d03e60f0c5618951129a2e1c8c980a70bce5c5433d926f1c210f0e9978bf317090e8e2b085f886d3081c012811d06d21b6429a86f708b20e8c21184c1090205c4839897512e20cfa1d1c207004a04741b486d90a6a1bdc22c84a104de130424090730f5e20ec44185810afe1c2c38781bb03720fd4112817112ea25c456a8bc50f86179a0b8c6f70a6a)))) (q (q (ReplayFast.packedGroup 6 0x539c010932102ce4e6c22585450226270c11c824f268e1a2c6c68d8f298502ee219932123ee000421994e7005238540768379068e0df4990808307ea046c2f1842327365f342238e7f1fb63b447d88fe71efe3f8c7ee827901ae02ec0a883f3043654fc3b84433804a05049cd81ac87eb4e6c000935d2492009ca7381ac873f0454ae2435b843a08947c94039807200f476b42ed85da5a8478b42ed830a064470042d19e923c8c0c18e2883bb0384a8240af83ba54f40578f488557269483d8dda83bb47ac7a44189862625cc0d64097a2c2062478b40898112494c70781931d6901866ec8e0e800301840008025012e07240e581410e0a0c4c25085451d7105167f18e3d03163cba04bc2ed00c30514030836700020dec38980250ae615a4b0784c723ee1b8cacf84b302820c4c4b981ad00e60aac0ee9611073e348c16887270dde242404b8079055e127c59c87b90a622d6c59d843315650aae189870509ea395c46f807d1cc208341ed416d830a3aa20a2c025027e0db4030409786f60504189822921ce1b3c35d82c91b4e15cc04b816d0b91025e0a0910b28861c142b9812b235a01f41ad849f03590186000802502820c4c11490e70d76369c2b983830392072c21e8cc0800f0ed437384f0800300940a08553000e47dc1c381cd004a0e04155800d03963eac2a28531097a1b8c1b387130976072404b819b15a25c7c039821100c2000439384db284a07cc20f821100d2583c27b870521ce0c4c10289fd29621b346ce939f010654cc1dc81452faa19a46598e511cf2399416e8bac812f12f41b38713283606d48cc87270bca1c14873831329621b3404b42ab804a1144003c381070e072c2a984bd0976149c0ce8025039a00340d191f70892136c6f385732c1e343c25981a106ce13dc433868f052207741108de3073e348c168836f06420aac00389770f810e461c889e2828b3bfc76a90031ff2051407e83f48bcb1c1425082032351178e7718f3503123fb22e4c081087b151421e45878b0e3ef225dc02509760e1a2dfc57d2cda3cc227ac71309ca137cbe584f4830333ac68f81811a7d144e2898d3e80c33f047488e4500c23ffa2decccd1f663e6c13e8e74800f3c0c7808e55000e3c122d1c11b0eb5166e08d81e88b0f3eec73a8fb91f323c72224c4491c49154e012813f2305149e0128387039607242b981a121ce1aec21e441f92aa107c76145139a3e060c65c450f87d20fbc80242b9a3ee0ae21c7c4c7071d141674e817e85db009409f8705028206bc03982ec8a071784b394501898e13ca27ac50d23f9134e1c683e5295a0f1a0b6c54702d9112626984491bae088439697d5010a37f2268c8710ac5131686088de89871c1442744bbaa1e509a000c039006e00046f28dcf2faa3782255c52700ae279a236c44f2b3a4e6c76043f587ea4392075c0eb08d904f6ac681410e0a04f223ec47d095640841f89006897312e47ae83ef1ea912e61f983ed1ead11f61f984b8827b5d6409e4475995234ac0c68cdc823716fc2d1811a88af3d2c23e8f2488a31c14250429588ae0a52066d60d019a1142236c46d0675025e4c6809708e912e61f683f5201912ae1f783f7201104f6b8f89e7027a05fa250c1412662439a24fc1a70ae61c1409f83132886237cb0480730bc60f6a24ec32706520fe446f4481994e34a21add479062620ac46f435186b60d446fa8693159604b4567443d898e1c1446f8e57087a13c223ec1831c5511ce09f836c88d705040d641d99b22076423e443da18211ac1fc442b8afa3a821d1d3c312050e7e669859a871f4d7426f852886d30fcc3af435fa8525c7a168c2d12c510cee1fd84ba85cf47e499f42d18af6474c96a42919d923c8c0c38e2883d307a4794424182c24902103d3db0466199456d41e98ed23b420e1d16b02f71e2c4d2412d892633dc2c140c1a0e6367a04fd1f7096500960608025025a01048ac809e82e315e4814412d818247dc09680c1004a05ec87d915d02e2303c6188bdd18ca2be42d58675158105c60608025025a05ec8ae90fb02e215ec2598dad03862ff45e58c2f1c3a2b9a0e1c025025a05c42bd84b32052077415c81c31c7a3f8c0c8818b1ec2067479741dd83ba3b3c99096a883bb0674ac2923c838715ec01284b3018204b40b890250e4e0d348148daf21f61c4c15c8e3d03863cbc0c18583108220f455882908387067408390a5213e0e1cb3e86871cc105ee0b8857b0af215ec259902882e305c45fe8497186105c62499314825b03040bd90fb025a14d42bd8171004a070a0bdc12d02e200940ee896d02f625f20eed1f70181070e8fb84b3038637d44be86f30af6122c3168d228387124c139902282f7124c24e4171825a030401291f702e22dfc16c8b9282e303040b891f722ba43ec09680250de61b640e186d9177a2b2c16c835b06d105c6060812d004a05c45cb853502f62dc46da8b0882f7486c5c7932f172505c6012812d0af615e406086f30db205ec0ee817105a210ac5e841dd8de613045ea820706a20cea0bdc6d90cb20d9c333961d02e2391c60180a715d904b6060817b2966016a060c025025a077406081e917162e7c1208b9b0daa2e7416ac5f7275243fc3d542418daa2e7482293a90772226cb03884b074507a60608025025a07a45ca841d176d07a60608025025a) (ReplayFast.packedGroup 6 0x106428d8041034206dc00082cf0a624deca6b8feb0d363e3426d858107c6392c6bb8da92c1a00e441e80a129ce1e5c0ca8197005203fc77a8123041e1dfc7ca8ebb001d027601681a106f20dec04dc001059e3a62049cf311e0e3f3460e8fbe80db0674016403f8dfe42e2016c093007e00b400082f71b82139c26f82f300da06ac28997cd1b7634fc6bf8d571b2e36c428d8157233e0874a49857d238901b635e951d000101869cd863a805b01b401f800101260bdc17782f3038a00b426c88b500021bac26c86d109be108c167806127365f342238781089606b428d86e90a42010499283110af236dc04e860d1ede116423b847d0136055c19194a70f9606ec3fc8f591eb63db4a5b8f4281373d8c8079019013637b2030c2d12d1613641c38001059e4d147d48041031204140d5831109ce418c703851b03be3dbc58585790c1a2444aa58061095a11f4a53402d8002024c1798387007e00b496e80ef25c658bc3fa402d80da00fc000809305de4b749cd81ad01ae127c0208579005a2482083c6d505a9035e00086eb09c6127485a84eb263a15e204ec03d0076358c6a1857d1f0d01b601f800106d601b4acf82f880db000422b8092807f00040d38961012600041b281a905ee0bbc17981c506d601b40d3910b24f6069c08380010dd600fc26c84df013a1b44273906301ae4d146e8851b1616000416780411b6e0e8c189826308fa0d6ca5340d780021104325846f094100fe1c3927b0002035c22784e312424d1401f40d7820e0004375849d087a59f4332955501ad01b60d38093000206a417b82f306d60b3cac285631c8a3f447848f691d223e3c0f380a5028e52843e58785270a01b422c84f70af1035e7e8902d0e1240ca049c1c500020d941b584b901ae1c542ba818103d212ac1bb920d0052024c75387810d0e0af425d41e98ac602dcaa78448830315d438a80010dd656149049593073e1cfc3c0844881af12e49cd80010dd60b3c0f497cd09560ddca9e959f241a06b42258447097a010428d80af03023b3c26785bf1ec6397c06b824f0e12085c7b6953b1e85133e7f5912319423e942bc44bda6f2479a224c449008107a625c81e91d4d12e60008325000258441b592590ac6069c25c838689770c048cb94991a5a0ac225cc2bd0626547418090af0d821c0c00392cd244111ae38195dd060107160e2863f0c8e18dc78f84aa83d30004192927a838b00041b2836b069a11ac2558377038a496417b84df000213640ed86470c6e1bac167934506263ea402081ab05a2139c2e6860d03d21a9496b8721113a1d545858f6f0a3601842568709294e403c1f6857e895b054c0ab8f6280c306ec03041c58c7e191c31b9533034e0712255d4e3000112869a28578893f148497b446b88d64b7224ed0b52fa511ae000961106ca191c31b863f21bd115e179838688a354743609412849f3b3c12785bf1d6a12e48d08f6283b7191c114828303b63ea410743a382a60e8a170c2e12145112614b8920887b03dc237893f0965079e7e88f8f1e123da40a381e6886732dc69e81831a390fd62749240874705240ab8eec86a303d484d4347862650ac10742fba6ba4c4a176c7e306e1093e3988f3082db47dc12740979d66025c0b68eb4830f1c247248f39030e3ba2131c5df0c19093e371926124d907a67248f6d03063ce20a8c4571c1206440c28dfa825b0bb43ad40f980fa32ba061c6b30c3d027e37e8d191355022675690f503e900b623789da800302240e58000804b0bec0be8032800300040b3802d004a05043828327012b131ca588a090a510226044809504c600b409680248113025426f8025000200b404f80f902d604b404483670e4a0c9c9a7801902825d640d7958d0e26131c2a28ad100e605fc06183a2811300940168089025b4e6c9a7409f804a00040168095013e03e60b5823502821c1409f81af03665d640748a09099e14ba04fc0250282027c01280f908e612b207cc02d035d027e01681b2812b009401680f9013e025405d40f981f24964016935d035d03e6016802501f2023c05dc1410e0a04fc05d40f9805a44cc012409f804a00b404f40bbae3e12aa04fc13f027a11aa016c025027e00942b48573025a00040b5802d0352067484f854501760c9c568809f06ee022204fc38501f2027c1b6400984320022096c025000215a42b9802d213e06740d480bb025a0db41bb81e923ee36ca096c001005a067405d909f011102eea9e9585070a47dc1b6402d804a04fc000802d017600942b985690aea05440db837d06f2093c09680bb005a0544127800106f2166a127c0250002072c92480230a8a253a0a8c02d0176496405d802509ea137c1b688c4805b009409f802d02a200942b4800106f20df40db80bb0ae615d4127812d8e56505c09641e9898e12744f1412d83d223346fa8351157e2b1c0968aba849f00040a8802d06f202ec2cd402d82a200942b4800103960de41be81a302ce02ec92484c71c9a00bc0168023004e253c46f849d12060f3c1fd95950a460a549fb856302363fb20a8c0bb24b2009409f80250002131c924802f0046009c0a886e30e2615cc2b4809f12ca59eca24945c82a302ec1b685a2817702ec000843306f2044e3339320817700942b485730aea02ec687843301da00041bc834707ea046c2f180ed06f2)) (q (ReplayFast.packedGroup 6 0x5c2a138ca8d14a61304379941905a605bc54f81af19761b9cacb423d8ca20b441cf4195a682092c11e8194849729cc9768a66832b4d0436a857b032a12fc36786c109921364678816f064a59640d88301019246f485741958daa4ea444d880713264d04125819504e24bb41818a8684e32a3451f8271154906563818fa92cb219140ca434394b24bb4531423d800a1b549d488991072226c425865125721feca1c928706ca0d2c89d856b0d8205bc11e864907360f4c536867106850e8e328856d05a21b54539839fa42a2a321c4c2a506d315bc2d243038daa4ea444c88391136212c3288963103a257c78d95d7009a085424d8302869750e41b2817d0a090d0e2088651275233c495a889a84e319c442588570ca616ac2fb85d51e3609c4b81431794420802181c15706d10be62688a8885ab092c51942d1a23207a453242a58af6134407d429597e245fa148ca7123262a2a133c84b2b91098e336867914f90986253846c84ab19ec13341d98d760762127c18326ad02860508dd883fb05049f541f38b1e4e8a0f4d0f91786456a0f3c51b252102ae02480aa83bf211464d41c58d023eba0cbc6531d7d065602a8a04830f188cb0c411f86f6440208ec0d321c504160a58d268073369c799402d8d7a10da009c21d023d00166df86bf0d96001403580510042015400980390b2e4decbd3819d29ce27c2009c00500ce0194010806b00260654016811d0a9a158405881050ae65bdc0c3411d800a004c0ca8065004202c4082811c805b0014009802d032900e600297d70072015c02a80530b6636e46838d61221a36820cac03900ae014c35f86cb0b6216ccbd3896b1a0627144e485f51b8500b60ca8005004200b4a408104832b00142d885b311da2374470811d0daa4a3437885f50a6228e2082c013000a019c032806900d6190c3668003020a0d0c568411dafae00e402b80530b6216cc46788dd023a23820c3c05100ae3a0401c85b10b6623744708195119500b60098005007251c4001802d09be077c1c2402d8072015c02985b10b665f5ca2489c1005a23e2009c55d000a00e402b805500a61afc36585b300265e9c0c385951a0610120cac5f503f9061e31c800500a2190402b8013090e1b2c35f97a70af61d2466797dd01f6232a009c58b000a00e42c481872fd2015c02a92550025061ebeb803900ae014c2d885b313a227dc500811d8bea23e2002c0051b8d02360139426800b001408e81a1011904760ca84df2fbe514c0ca9461023a065cbef97cd030d0476bef9471032e18c435b9055032a065c08e81c4832b00140cb819503bf1b342d885b700025264181400583be5f7c002947100021afc0c0c1a12a3904760c0943d03cd01b61008a2306ae2a8a002c197023a060426f97df28e20e24a3080052f9a01b2002c5b12fd251246398c7d16020d8400241e79ce6158a0efc197282904760cb85b10b6618340ef86cd0b6216dc08e81f283bf1b34181800128a235b46c58d53265a096c50a4197afbe060400194708303060426f81970302165c4b38194832f06042c48597273606c42ad9584823b047417f41818aba06020cac5b10b661834a38418183be079c0cb86bf0d9a06041be8316830316c42d981950c1a06020f3c1970ab64c820cbc19703bf079c1db419783be065c1db944328c25f7c0c341e7a6ba0c940ca41df832e0edca1e97df28e2071669e8d8d030a34720cbc3b70c861b340ca82f3298a0d2a0cac5b10b661834a294005800a351c2dd8d8a802700141ce85b10b665e5c0094187800a16c46c68dcb196e09846aa4181823a01b2091c27314dd01b6002839d0b6201b208ec005073a18c42db82312591046627e8f98820b329c2408c9d0316342a06bc57b0ad212da052c00100064b9204ed3450001026e85c882506261c0cb0b4093864a2092016c9e10bea2792001c003034200b2036d7972b1e203a01cc06b00d25dea001c0030d9a16c42d980010c1a00e41bb9255060236fc26f94528073000c35f86390e8600b4000836b00060d3401c8dbf2f9a069c21940398b6216cc30691af2fd259ec9cf86a5161e1bbc69b402d8002000c35f951c80070004167802d00060dec1bc819d1a3e35c46bf8c1d03423422007c2bd217211ac1894003805a00041bc80030e0a312428c90b8800700b4001800103422582001c02d034615e41a6802d00020dac1bd800f05ee0de403682ef00721bac26c86d109be06842b184230232072c0db84e720c6000c05097cd08964a2408b8197215211dc3cc860d113e469c57f86a48007418c2118001059e00b41bd837903420dac049851b0dda01041b281b7069a2c2c04d80032c1a0a544858d77254e0fcc04e80a501ae46448e18c210296040409887870f161fc48b583a7054a41fa06bc51518d902962ee860c813b14d4049400388b206840db848906a212942c1883d0ea61e5c6d38703226a065c660860d023a0294108901f00063c3204dc34d1af6203c04e883d114a160c244960d052a193404d86db0fa902761a68ab0813735ec55a9317163100e60d0809a801f00b40e481a100da0de41bd800106d60d34375809d0ac6003c22881a100020b3c04982550ac6146c0e581c905221a3c01c96a9030e378c1f980d71bbe58ca06bc5790b86536c6bb960c80730684375843b09e21b04a8e400f8af2) (q (ReplayFast.packedGroup 6 0x6fa290c5211f7e3f04293c5891f85148676185131e8a03847e0853107e64e6c0448e7500ae3eec84c8e6c8a330bd4a5f4515a92e48ac73a92a708b24cea289cfc10a0b16347e144f5861206947d98f9b1cea0a3c13e849a89d713ac779447987e60f9c1f68fbf1f763ee423c850b245513ae0d38fc2847308e44de413982721c142a3852889a322a4453884b10721a44b98870a898b0cbc5fa40ab810a012406c8037015646c2232c279023909ee29a8c7c8237046c13d426581121682122c65f0902558413242418aea016a0b3c5690aea059c2758713086613420b3c09d0ad215cc9a28a770ad2292420997af115219e437784eb0ad215cc0b3849b06de0914464834d0cce29a46b484b31526194cb2941678ad2235427585730dc6131c3898705069626240a084650346059c120894519823dcc2a284c488cb0b2450f88d5056a104c452905911522044121834f067a05bc0d680b9018e11941dc90371d562a4453486612bf513ae2b48573268a000453b8569268a135c19684eb16ea02fa275c0011529135e9a285690aea13460008a9682cf1a0c10685e9266e325c11c83ff10be059c4de80e7051d133e33584388137134404d824d099e44fc608409b94ce026c2bd84b689a32cdc26b8b81099e304404d84d122b22efa268c4d118261bbc4848a6689af133c608979501351346823809a899f1c6404d857b208e03ec53344bd8112167a04dca670976304425e809b177e2b741afc3590e46090cbb7833d223e5d3204dc4bb0ac6299c0008c1128720d9495c835f15ba0d847f481a7013512f6533800102de05cca1c8bbe89772b746078a6709764b7c1b596e30c5e302c2ff92ad177e0d540498ff32ed6570cbc0860c89770004533445b92ba00021e0d15d08b658041e08aa1097a12ecbc38a9088b70f0422d92fd14f5116e9b883c115422a1c20e856f15210f0625e90fb099e090c37884d112ba4bec9718a4f1c4219a4342849b0db20ad453e960f15120f042d584c1082621e4a668863101a116c30d44d1ac1e12f497d92e30c5e434425d805a899f289425e92fb25c61a149e48a1b099e2874bc384bb143d133e42e91f7143112f687d820121f6285c52f866b23ee295497d92e30c5e126c868823f053e065c52d44bb893609142bd867123ee4bf4b079227096609cc81185351c6a299c14f8196897316a42ff885a895b447c3aa88231e1e16042bf888922c9127624f8a3f145a4f3c8778a33095a0d4c24e44ad893e28fc9e790ef146602fc38f8a31112615cc81d84212795126e24d8a3a895740fc2e3449b893e28fc9e79685114a1d4c24d93a91479126e24f8a3f2d0a22a48e48a130caa1bbc24d8a370f6a17fc515836b057a250a24dc49f147e5a144529059222222a43368a2d2792284c24d834d06d628ac15a833d0a9e45ec8fb8a2e8937127c51f866d0936199c5178f4f2085128629888de893f28ecb078a33093628d416c8a2f23ee28f432894071979126e24d8871146512769a28a2a8937126c8238a3e8937503c3e4426d829209b413e87cb0f0a1e9c65289a485ff1b3c26c82fe81370c9404d4487864a0002240c65f0e3911de37b9105098237da13bc66f101107e613b85430af607e213bc55d0dc61ca431792fb0aba1b8c394864d20d247dc90c85490a96150c298915906d6073413b8aa914522a7c531824914a509de1b5846d069a1c6413b88e5151233e45378a2514be104426086d9056a2324121893b0f922a84ac08e3284ef09dc12c847684ef28745238a8503ca09da23ed187153111de9978a6a877b10440b783bc88df104c1de446d8dde1bcc546446b8cda1efa13dc27b1c75115e2c48088854b27741c3423d89223772062c6530cc22892044c55d018a02242c59370827b1be42da40898ab603142c582a5027a022411e42a5811204fc11e40898ab60a92002c00501110fd600283f4840f00141034241800a0902228c0052481045e0028116889700143fd42f1800a0bc2224c00513b511060028c48887b00143e64437800a39aa219c00512010c1e0028306880b001438343d3800a53621e3c0052ecd0ede0029204875b00144a543a7800a530a142c005050904560028114821f001408743a3800a41ba1cfc0051169042e002810a873700149b54389800a42721b4c0050c950d2e00286d0818b156c0624343827e2a2a17cca2920c2294a16ac1f70e0a472a09ec13d2b99092e1c683c6838b0d643ea40c586d20714062823d847a092c5388a8b098245ec88f88ab2d0a2a9a125c23d0dde0b4c12588a522b50b4e9778aa684971d4c959824a847b2a34555921714e5031611e80c509ae00042b7975283df0eb40f742d18af615a407d4291abbe15aa13dc8e3142e0d4c50a427194b20d4c523423d8af603ec0e2c5690b490096a148024832b0a6c1c340c586d203141528aa715524bb417c40c586d203141528aab0cda134414840c586d213441c486d5049608f49d4889320760e8c2bd819504e20d0c06292ed21860dbc16a40c58af609c41a184110daa4ea444991491136472444c8a8d14a613043799419056a0b4c0b792bb153e06bc0d88aa50dce4d7406280c909e21b3c36089c7165a0712138c6d52752226c40389930822224c8a4884b23ae472444c827125da0c0c5238a8719e615ac50e956506ba32c413d8a850be2) (ReplayFast.packedGroup 6 0x140c2f08208802f002c7e1819d1e3a4db4779810100ba3efc021878b0ee6068c73a80171f7a54047dd8057254e3ecc04594c11f36376c137807100ee330203dc001155101de1ff83cf1f8a089ca518f7880e33f0c0ce8f1d26da3bcc080805d1f7e010c3c380171f7a3a840d18e750f161dcc04592a7017a122c24984592a023eec3f8814b0a2a3ee440b807107fe3f141128a89090e3eb2038cfb91f7e0f641c5806e802f3f0c7d981a31cea01dc00b805500e1005e00b800b1981005e03b936d1de63f0c0ce8f1d020201747df80430f161ff40d18e750116012c005805307c6102420083fb1f723eec01e838d0792092c00b84590b9e3c440e88ccb0af101de02e807707f6131c46f40779f8603d49b68ef3033a3c74080805d1f7e052c7d981a31cea002c0e48cc121123e6c147827d116e05cc3f4405da6da3bcc7e1819d1e3a04047d981a31cea06dc00580531ae214c40b4807700f6122407a808121123e6c147827d1252249c02e81350b0a143428487791b4e44b409f84410f1a20fc18e82b309fe000448b87ad0f8a0cbc9b0821305c501ee7e1819d034601dc005807b00ae330203dcfc303463ef4953936d1de6067473a8fbb0b0e162c1f388010b3d01de203840307fa161a038cf9b051e09f4493400b80163c742c785a28017002c7a2936d1de604040388fc326da3bcc290814909ee04c43c687ad01520c7403d807700fe068c2858e751f66480c1198d9d1ef23e6c13e8e6e80e3002c7a2936d00f601dc290831d00fe01c4746920280e3002c7a2805300fe4dea005c0710156002c082c4431f81002e0bd8e7501a6146c290815300e202ac0b780a90422014c7de81051f7a108c108857d1f823efc2238fb907da137c0058ec2820b016c27b81c31f823a7c223810509be20a47df8fb70a81070e27b80d3236e11e20bdd39b00e1041622184471f7a07747dc40718156108c0b785211c4601c47a28e8b02a61d9a038c1d31c4602a429082111cea04147a2936d1de605240808071104e05ea038d36d1de6052406880711f7a0fb41f98fb91f7e4ce422c922b0a163f0a082ce750a36388c055842301521484108807700a6054c127946501661164247833b1f7902ae054852100ee01fc02981051cea070c05584b508d23f0a055cf4502a605bc10880771f7a114c05b8f451c463a2c05544799de6147c7e141c3820a39d428d936d1de604040e193211c45070e290858901a200dc290936d1de6052410881c308a70fb41f98fb91f7e136c7e04105820a074c7a241058152014c6898fbd2632388c1088fc303563bcc23c94f4815301dc2b580a9016e388a054cfc3006e14847dd84531e8a02a478e936d1de604042d2878b0ee615ac10881a31cea034499d9501020a11647de94cf1f7d16969b689a51de5114e0548fbb009e148410881530b4a388c8f6803701b2114c7de83e722d9114e03f8077042214847dd856b01523c742d28e2323da3f042298e7500a654ac7e1445381b200dc0a985b108a63ef22d8c3e70155114e0278053096a116499d87710eba114c2d845b38eee3bca2d2c56b00ee02da054cfc10b4a15ac7dd807726b202a42c78f448b630f947df84db1f7102a67118ef301b216c427e8fbf09be3b0c05494868b631484779814904224d4c7af878d00021f4ca7745a5a6da168e290831d2c9e3d122cfc4e31d85166e73a81ab1f8515ae2b58fc08b1301c47de456b9f76013c29082110ad6388c01b85891e8a4db477981490b363ef494c83e722d6163c3c58f1d020226922cdc5210b123d149b68ef308463eec21d8fb907ca0e342c78f1d0202269491f87868b1f06747e145898ad6388c2118fbb0a4208440a980d90b123ef421d89351f7116267dd804f07ce02cc9c98f1d0eda1624a6f826d84da39d22c4c26d213115ae2118fbb0a42110c2238fbd1f7215ac2c48f448ad73eec290936d1de605242b581d3254d162e0e990988b13054c070856b842224d2297ce231e8a02a47458191298a3ec2290c3271f59107e78e826d83523f0a038c0711c46545c0388e2304da4db47798f1d02020524108812f0f1a1f4c19182cf103509b69b68ef31d8614bca43407180e24db47798149042201ec03f80f50a423f141198d9d1ef23e6c1368f1d020204bc3c687d329ee3b0c2738fc084db0c749b68ef3033639d47d9841f04da0b3cb894521863a08449b68ef30ad63b0c4aa8521290d15ae27187091f7d01c618e82111f7201c47e283f10ad6000416785890a5e3f0426f92028b1300dc9b68ef30292012c0cd8e7501a2529a2b5d36d1f823bcc38494871f7e137c76141d383463f0a038c07b00fe03d46ce8f9b26da3bcc038810101fa3c74761819b2e2639d47d982cf04d901c69b68ef300f601fc07a8d9d1f3608cc7bc81d3006e0524108804b025e1e343c387ad0fa6084ca7b832304de3b0c167971302563c7401380871f661d3413e838d1cea01c47dd452f8d1e149ebe68fc08a430b3c000451388123672029cfc100a6149c7df4505896e03ec956800089eb13d41c340538a263bcc02985310a0a0222289cfc10a263ef42c58fc28a2714847df83f30a5e39d42898fc10af6022402b8fbb09fa4e64a3645218a42137c7e0452f80a214bc290455389ce3ee2297c5131f82137c04445218a263d1407081470af63b0c29080a9141a))))) (q (q (q (ReplayFast.packedGroup 6 0x6c17442318036269a109c01b07a1083600d852c8417006c5014209803612ba101c01b106907fe00d89f483bb006c4f741d3803645ba0e1c01b13d506f600d89dc8323006c42f418f803627520bfc01b139905ee00d89c682cf006c8594033803600ca040c01b0101051672283411d21035e29a80ad8de612b2035cab710d901a60008069255a035a034c56f05a1019e0b9835e8037006c1928da68037000400d40658cda4c4202ac7332cfe33fa028c0ad0afd008e81797a1203900866a290c28037008c0108167028a0194035806700d2059c00d88ed0782369c19288b911ea230c02a805106fa0de4147872b093623741b7955d1165059e00d88ed0cb20d9c0b3816f0cce231c47284110ba5059e00d930f11d9006e00d88f511ca19b432893ab00aa01446d3968b06fa002c1478ccd093905160bf968a80372394bd588e10cd61c6402a8051003622dc343828f053222cc14d824d207210e200dc0692f5601ac30a88e10bee0154028801a8273197c40c849c826b19bcb6b41338dde4fc486141319b7a06ba088c5370a661d42082c6650b8903f62d5866b0bee0b6c42990e1207a21b420690d2817b1dcc6ed40b98cde103c24684628157163422b40a98fb622a439c4071906622a4482855080bb3cbc7f18145030a4c847b0405380b6235438983c1152e1bbc37184c7143e0f1c52d80530d8610cc524834f00ba0c1c1938329119228d40b3852d07aa14a4a5880950a8a0f6c0e5807313f101761e38a5b0dc6287c38983c1152e10cc524834f00a61b0c26386ef11aa232451a81670282080c09c8529296228242a281cb0549014e263870506950126176879a807749241188cac80331acc7294017809a492a005c0491cea107c0248e7500763ef400b8f4500e2388c06c8019234a002c7df805d1de6051c029810103061df42118d131f7601de3b594aa807701c400c91a500163efc02e8ef3009239d400b8f4500763c74495842b09ee13f47e194971f7501c60058fbf002e3d142938fbd0afa014c03b80491cea4c640058fbf002e3d1402e8ef300763c7421581051f7900ee024826c80331e1c00b8f4500ba3bcc0248e750076107a005cfc109be012473a80171f8606a495e80171e8a012473a800b1f7a3f0c0d48f1d01c201742d9400b802e3d1402e8ef3009239d4005801902ca3b0ca4487850f360b949cd8e2280bb166c024c07100ba3c7400b804909ea3bca024cfc10092137c7618071290d012602484f700ba3c747e181a71de6005c7a2807101a63d7a024c05d1e3a005c7a28fc101523ef4a9a8e23010a3efc0aa807115be02ac02e8f1d002e3d147e080a91f7a54d47118085006e3f0c7d981a71de63efc0aa80710092002c02984590af24b8c24f915d04fa552c7cd8fbb041e13f40e88611150e04cca6283bf0f0e3b0c07e874c8157005c1c240a9802e3d147df807101a6014c2be83f31cee01de27b805a80e3017478e84eb002e3d147e0805300e23efc26f8ec3031e3ec40018fc280e3017478e80171e8a3f040388fad0a5e54d47de805300ed01c600b8f45028e00041678fc100ba3c74069804900a601c426f8fbf00ee3ef4a9a8e2303223ec417b908b0fa2524c2a94077828e15f41f9804109ee46e4099407180020b3c1738ec280bf13dc9ee405d80e2017c0b780b9002e3d146b88fb3035a09f47cd831106123eb40a980771f82000402e84e909b22094177834a80ef005c7a280d3011605bc05c81b1035a017c7d9827d1f3601dc3cd876d017a11643f180531f5a02a40a085790e660dca054c0171e8a034c038816f017206b402f8fb304fa3e6c03b879f0f9e0cbc7d8892f21165f3c1914077802e3d141848fad02a606f2038c16f002e3d140698ec3257a01c43bd879d04b901c676180170f1e3d1202fc0171e8a25a43b8878900be00ec779405f80be005c7a289690eda1e6c0b780d30172014c0d883091f5a054c08881bd00063ec202fc0b9051e3e6c00b8f4512d21dc43d482131ef2126c02ec16f002e3d140008e9f030a0bdc7d8403b828e4cf200bd36d1de63f0c0ce81a31e3a39d47d9810100763e6c147827d002e1dc43c487a9134a52241098fad1d863de417a80578002126a00bd36d1de63f0c0d1819d1e3a3ecc00b803b1f36015c7df81691cea09f427b80531bb64a9cbe88fbc80af39d413e84f7029613f499e8fbb0f1a1e2c3d687731bb6017c95381ff1f7a173caa5403b802e13dc029805700764dec7df403b80ae00ec00b84f726da3bcc7e1819d1e3a04040d1814b09fa3eec106812f07be1e2c3b9807080af00ec137801726da3bcc7e1819d1e3a04040d18e7500ae3efc0a584fd1f760fec7de92a729d9015e7e181a300764b8c00b84f700a6101c1fe884880773f0c0d18e75033a3c7400580571f7e00ec10785cf00ee101c20183fd00b901de0b4801709ee014c2a6403b80ae3efc0b4801709ee4db47798fc3033a3c7408081a31cea012c029803103a207547bc803b04162f947dd854d0116101c2018fbd1f7254041c6923880bb3eec7de8fb9071a0f1202bcfc3033a3c749b68ef30202052ca79801709ee4db477984fd1f76015c7e28fc3033a3c740d1800b00a61dcc038805d07f63ef495394a31ef2075403b405d80ba01de4d4857880e339d422c846926764a9c7de405d8062082c1ee405787fe) (ReplayFast.packedGroup 6 0x284445480650a7a14fc06f88071022212c498845f27a623dc303926282e31b8c38c84150846079425983ed1b5a0f040b8800d204614fc1b3836b0e320fb4010840f0cde105432981350fb620cc42088a90b065ebc5318a2914a6155412193d102ee065c81e84650173203405c41e5882a03f4393801b084640a4927946f011103f61a680210cde10541e0836706d6095c39492610c6e03f450b8a4103ca297207ec40f0cde194c124825501fa126a124ca2914a62a7c12185a90ec21ed207ec1cd01fa28a45298249153d03f6207866f0ca61bbc07e8243101e1b5c2ff84d12c8d03f633784b914960ad407e884b2b9e11f207ec7db106622a419e95e301f9095e21184b3082a409209ac40f0cde194c40388111096218421791ef04ae04d2206c5f30b69008650d841f082e295c540840d082a194c010849b087233b4b69402186de0a7c0104417882e414453f441f882e0f0453f440d882e29fc336840c882f1c6420a8423082e12cc53b92b3113a1d542c1857f036e14c42b18920882f1b5420f84170ace485453a44398be217dc9b78a7a883f4dc420bc1e9150110562119227091a105420b8a81083e159c90b8a74883f123420b93711501105e0f48415891a29fc21192270912104420a9051039a105c93085a7130229e220bc66d0112444c2a1823c882b1234206c3c1150103f6905866d01fa45f40b7873508265e4a1f6c05315290e669b78aa285db3ea49b7903705da12441cc956c87cf17c46ff43cd8be24dbc27043a38daa0f3485e85f107461bcc29a871b07a312b444e43cd8daa22148888753253a46121d1c65d0cae29cc138d221153d08f65448271047a126a138c19525c62a3211ec23d032a2a3452c8a8b0daa4bf453a82678ca24ea4898889b0d565cb211ec41f032b2a2407ec19507462a0c5238a5901fa126c11e8a8b1aca59ba11ec271032b03f424d8a5907da103207ec3cd032a291c1d18a83082a296437781cd04e22a2c50e82430caa264454286e10cc649842af823d0036026c54380fd04cd09c6336865104e243c20cac3cd07462a0c20a8a590cda0fb45458a1d06ae0c948c081cd03290f3650e92b9148e0f34545865108d50f361e691591505099e377866114ea2a2420b849b2c8e22a420a8266879b0f9c1e841e58db217fc0f283cc8857124424d44179512105c54183c107462a3220bc417083f0f045464417951219f490c94b323ee2a141a6809b081e287414f823f0d720fb452343298ade073419485a0804b2cfc01244158be217dc9b78a8687db0e8cbca805287475a1445483a307ce126a1d1c3ed14b241445459685114a1d4c1f68a591152212c3368a1d053e32c483096d50be2291c04d86eb06ca48841d1946a881b36ac54543ed86de5a14454884b0f76287432a829f10a232c409a8f1b03ee17c453a9363150d0f9e1f38a870bee212c42b866d27a6219404d83b9143a19541f6869114ea122420c8e4a87db19542fb96e687cf20443368491206e29d41dc93f284c315b413043df8b3202221edc135150109de209827687ab0504bcf43c78bfe46021e2c415082e1d2a166c4cb059a0d2a038c33b00e10efe20c899480d717fc03593d28747417c38181dd07450c0e24986f517b50b6e22d83c0854717d42fb8bec8377126c02b82a3164e0b6c594853503762cc41b58b2f06062ccc5f9866716450c0e16d8b2900ae06ec5988b2f05462c9c29a8273279a2ab433b8b2283770c0c16d8b290daa015c16782a3164e14d4379891d123216042bf81b903760efc44c88390e1e42f411293a086071b5441e87532f122ab216dc57b054612dc24d42a386060a8c59982db08b62cc2181c2a3093e2cca151c2db16620f142ae82a305b62cc41e388a906050f1e597884b24c22cac4cf91f716450f1659783c7040217dc15182db16622ca4bd788a910963504ade84c70dc60f1459143c785462cbc3368701078e5ebc45482db16622ca442595bd16561b84389833b1646131c2b08667076a0d2c0068e84878f2cbc37782db16620c0c45488a7239220e42ae84c70dc65b1490c8b2a86075ebc151cb2506061594151940304010a8e1818b25165e0b6c59884c703f219b437787351152215cb4e83b90e0a0a8a181cb2f06060f1c1e8c8a92d090f1e16d8b310dc6131c2fb8b2909ee472442b884b2d3a4f4ca578b2327660f162b086671656003491d4303964a080426391cc85b70b6c5948b2f0ca21b54263871b113622644498857109620e481d968516660c5c592857106065c8c70643178daa411408384310f550c0e37e85712e460c5a16dc3c50af62cbc27b891905b62c8c88d8b2506065c0410042db8a860f142b481cd05b612243778b2f0ca248bc24a8b2b164a17fc3a79646878b5e1c59943bfa64e2ab21afc56904c90a8e2b28524854319c424b81970afe160c15182a10a7e14f48b643418866026a19dc411092e10b2122c35704860912194c1cd2c1e09cc0444323a7de42f2177c84b2be10bb60a0930085d329cc52a8a191eea29c2173ca71078229ca162c67b0e7502ae36a82c48037006c05542e58036115a132c01b04c90b8e00d83d485b7006c25e408980360222012c01b00490b4600d8cc08587006c22542b380365a52008c01b00210a9600d894e84db006c752425d80360b0a127c01b1881093600d8eaa8497)) (q (ReplayFast.packedGroup 6 0x3fc404680a48083116423494df1e263f7a00acfed09ce3f74718808d1fe2005421184291fc6014c0228040802b3fb426f8fe709ce3f741f7808d002e3bec7a8814700a6010427b8015286902367f882e51fd9005600a946c803f363c06f80d901a63ec47188e7f26324f8c21a84450509005e7f881a11ea2025c085810f0af6050c7f391fb1fda036c1c181a71e523f6c0d5815d02aa39fc04584651f62007c0ff8fdd1fe600f408a8ddb0ee2005c0464143834e3ca47a8810b1fda42fc26f8ed0821f3d4404b8d8f0706069c7948fdb021e06ac73f8143029a0f4c768414391fa045613e808c821f3d441c181a71e523f6c08580971fce05540df879b0eda06ac73f808b29820232085c0d3035639fa04bc3831b1e069c04b935d1fda0c3426c844081b70fbc1f48fdd1fbe3fc421d84690965018e0a584fd1fba3fcc1f580370096036c7d8810b11ee1fbc3f587f903f60f242e785d10bfa11647cf810f00c5042e0258ff31fba13f40a580db1f6214c41f5803702161fe4b1686030ea203641be8f50821f52540688e7e81b70fac01b80db04461d643a887f10ff223dc085c5f503f504160a1814901020c9c7e340e582fe57ba066c1a31cfd02361848f9e80fb3fcc18585c11b1e0454085810f09965442030c7130d6a1c5c363807d00c203941b6811b1b0a04140468d2b019a504c278847508760c4402940cd8e261c5c08d836d011a34ac22c8d891b0a18cc21184e71b020fbc0c0960d08e203320c0c7172f9a4e6c2f68d83198634442be8814811b1164389871706da046c6c486c70d6a108c0d180cd28260234a7341058e261c5c072811b06da361a072c07d0d921b1c35a80e5020a12942548dc1087613c40948d15010104160308715000e18346e68edd00fa36ec35e8dc91b6215f40c08d3e81cb001c0728061894e156cb5d806081cb183438a8dcd016651ac5698a9a8167000c6e4407d8e2a1b2438b8007016601f42a285430a8e18340408dcd01ca06dc08281f3069a00349cf82a30bea2a6c6cc8c8883e70cacb7882fc820b1c5c389836d0209039638985450a8e020438b8d3f01ca0cac1bc81058236363a072c6c921cd01f603e84a72fa6108c22c807d094e1ad407286c709e6110c2528007020a1b240f98301215e1af418a41f382d61532082c7170e260db408d8d8903e60332072c07d08461294253843f0876138c07284711b91039622c937b19a232e4b089356819b1c5c389836d023600046549357198501f6059863300fa0ff444883dd2656583203ec633083218ec725939b00fa0332030c6330ab601849de40b38c6612a4059855b277a150c030d5b511220182059c4a90c660a5c6e4850b0c760394b06807d89b656ca003d22101661b9c1da80070d8e13c42058665040d001e003807d0209081ea128614800f199437383b5284a48840ac960d000e15dc01488bf0161070e2de849a82cf0be45554007876a199491086e7284a0564b06939b0166418c20c81eb020a01e420583ff2512001caa281c30d825962082c3b50dce04120acc40909520202059c2b709be158433286e7076a50949109063084608ac20484a90886059c0408143025205640b08577297e081c38b8cf506da5c7c08d8d851a5635cc6ac8d811a2232a410b83ef0165081e83192210812199437383b5284a12a4040812902c2059c20c82070d1254c41c3422b876a418c33286e7284a583403a8caf24420bdc17a88bf04550c462be8d8284574e6c5b1838080eb01d4094822b01610ade33286e7076a5094910917108121852150c43b01124e1a0f7c03103dd09c62d785ad2f49095ea55848509fa07ea123c541037e13dc020401f846a100407b801e83a708dc0e9424186221012029c053268a016a029ca1f04ae296c52483ed0dba014c5ba898f112640ec1208a970272016c17182708483095c0298b750dfe095c52d8a9307da23444698241093619c402d92fd250629dc1238a90848309049624271a2fe2a4212bc13f00b50956162897b2279070e89282b70385079633787190042079453982571afa294c12a91d884af0794514802114e6104c33786d50ca21c6412a869110d644443a997712e664ae424d918b28721aac82e42558be217fc1384249ac1e09cc19441e58cde1b5432881e50d22204c43541e5804245740b8c5f70be251ac9108a6c826b20e43fb86eb2d8a1b3c55b4021882a00840b8813503ca19bc32982490daa488c44d884b0d220f3424d977f1451092620a802102e204d488d81e5881e19bc3298aab0dde591c03288a91022212c231869103ca126c13c88871b2657a20f2c5f10bee0e620bbc89b1152210a09ad371004210542118135096605dc207866f0ca6159c959889b11262044425914908be1a441dc85f10bee581c8d18a86826b4dc40b88021082a05dc09a81978ade090209ac4230af64acc44d8ce5026905de9b881710ade09042ba82d9151505c61e080b982e252cc0b887190042103c3378415084612cc1f68197085a20cc42088a92f5e23bc479865914c643542aa857f0b061aac0bb853f01720cc419a8fd88173103c3378653054240f408e80b8832f1054010871907da065c010871907da1b14ade886920765ebc54684c70ca6103c20a880b0cde17fc662845f0a620ee446f4197881e19bc3298a9f11ae236c37797af1a0a) (q (ReplayFast.packedGroup 6 0x488452540ed88562932073ca7100422a9a070c5ef2ada17a206dc6e30dca1c4c22880db0802006206fc6e50001036e372812b005e132c0b640d3886612da068c57b00e612dc8ef944524e1033e287900f07ca406202fc36d00bd013e027804d1f4500ee17a803a819b120c6be4041808238e2052c2bd05d9023620d93ba810f1c5c16640858b2a0f7a03bc2c9110101be1c0803f0705018e1ac84d480b303bc21e404b841a092a01fc04b06fa016401f800080b3012c1be8059007f4dc40d0803e80b3012c1e0837b00de017a025c05906f600541be829b00c6000404283132a3a4fac04981f70d821c0c0ed8227050e0a240438041009601dc10085f72bb6438443688a70c2659fc32a865115f501de1ac835515f601dc588408586f64ae415f8d150fb1018e02c837b002a0df41468df906260234042872b24221f6475183052b3e25cc710826f192e018ca358f931d2a2c34724408da852414c1a3408580b2021414687d8810b01641be831303ee0dec00a8c971c72046cbda806d27d608f403bd67f1152215caed405986f600540e680f306fa0a6c0ad808500ee02340d0819f0332014c06682ad037a38e408d97b5014a374c9b786ef00ca3cdc800903500b2125c197946b25962952066c085033206841bd837d019a024c9ae8096819b08bc3ec40a583fe26f423f907514fe295c1ab89b0811b0dec0cc904080ef02140cc81a106fa0dec04680770e5645e404bcf371dce3f540098f90811b0dec0cf935d25be18bc31b8093010f0dec395822f215e0a643ec408586f600540cc81a10002021c9e6959f010901de7018076810f00041bd837d25d20dec00a80f3039a056c000819928723a6c375819f0342024c15e8085045e5b6c990811f2062108c92e83b109be5f344de9013241e41d4a57901c810b35ac79b407d898e15141e7852a80ef1cac160406fa1b6067498540638e56183202fc11b002901666e9829b03a60fe41d985eb00da51ac14a404bae662b641ac8b18808737d4710404180820d641aa8b1480832b541b08bf6807b156c1da922d0cca5094104401f86da0052004d39b1e6a466496e8e450316002400082cf05e6067c1bd8e98803b102c6ce4017a16e4fa200ac015002e4bac0004017802a3b4400b94871df5005600a800900823ca2004c0171df6040400a801d1fc603d4004801f080e0414097401f802a00747f180171df63f9ca558ff11fbe164c1a84009803e002473f801503463fc2004c0171df6040400a801d1fc6022c004805901a203547188fb1007a3f7421f9320807b00747f1801502c207fc7f98787002e3bec01e8f9f00863f7c1fd81912c55010e2e88256807b005400e8fe301ea058400b8efb0096363c75c822907f63f7c1c682570e9a173c0e8820f05120a0c1cd954e8013022c00b8efb02961e2c3b987870202005400e8fe301ea05840258ddb04de010c7d881ff1fe6528c7bf822f010210041fd8fdd1fbe00f41c6825700121d342e78f9f03a2083a021c0171df6052c3b98015003a3f8c07a8161009652ec7cf85131fe60fdc1119493104e3f7473e8e30803b007400a80171df6010c794805f019e03cc07380ed001639fc7188c791fce052c1f9806308b211747ef922b1fba01bc3c3878b234a1dcc41394b5053a376a037c0431e5231e47f380171df6052c99e4063802e428477d405f98f23f9c1f980171df6012c02f814b00c638c49c9878500864cf4794406380be3fb47f380171df6052c0218f290202139c7ee939b1cfe205ca79405f9fda3f9c0218f29002a058400b8efb0422139c7ee805f1fe626f47ef8119019a3fc202fc22500be3f1a021c0410029007600a801d008306747f8401d9fe200540208f2900c63f7c7f6851d0a2e005c77d8101003a3f7463c8fe707de13dc00a81611b1e0fd437582f100860e247bf878b05d63f1c18c962d019e26f411b838080c73ca400e8fdd071a005c77d810118f23f9c1f784f7002a010ca3682570f0e1e2c3f887fd00de0e941e484230bea11642458ff31fc603d4b43404588660002020c58d1fd9005600a801f98f23f9a00ac0151fba00762738fec802b14c47a88ff1003e005400b8efb028e0fbc00e8fb101de01040228fc702c6018c11c82131fbe47ec27e838d052650d4794842326b1018e7f9805f843e08647bf85191f3d007e07080d31fc639fc238801e808b00540778d8f044a087410b8ff31efe3e7c0ea85db087a42ba00ecf5101be0104110801d1f8d01062988015011a01048fd97cd1fd9010600b8efb1ea2051c025949310521e841f78246803b088c10d82151efe3e7c17a807d249100567f880171df63d440a38e3101b23fb426f84e71fce3f741f7801523f60104794812d0202011402f801d00ee3f7a00ec00b2a96007411182151fe617847cf401d802e007477d405f808a3fb426f801523f63f9c2738fdd07de3d4471880d9011a3fc400b8efb028e012c07b805f09fa3f7c23483fb28620f6415984b51fe60e2c7e38423044a443a02fc0451c62010479480871ea2005c77d8101025a4f643c3879102f20cb411e40459c6201047948f51002e3bec09680d9028e017a020cfed09be00548fd84e71fba3f9c718808d1fe2005c77d8f51028e06a473f8085008201147ed84651f6203dca18806321363f7a020c0171df611a4a8d8040808b) (ReplayFast.packedGroup 6 0x3b436c872b0dde4fdc3269051008619b49ef85ff1abd04561c28113822a00fc19280ed0db20de4395800b063a0c9c096866d025e044c4d6880f0bfe22ba097c3790e5607d2096c115064a0de400a90510085045608a803f00160c9c1a6832501da046c096905f208204248298ead0336126c2eb827905be3992096c015064e0c9482f81091d5a3b5416f8f8282570a3c0e1411f8be202aa08ec00101d904666f782dd1c3504561bc8014822329cc532846f14dd043e1ca84ec821751aca274109a13e4924084834481f7037c66b80010dd61404085857b0e8a03ea085c0010dd613cc363850119ae336c276810b02d25f42085c0010216113cace951729ce0e9c2f183790cca2baa085d321233203860ce903081af02242d3409f82824fac0004075944a038404f805300ea47dc06b8a2681df48841da8665245a11542049380813f01d4514871500c2106434280ef0cca0ed404f884481df01d4070810b01de289a085c075078228a2077c80f251a226441c80531452185c23d8a1c81c301d41248a2880eb289403091f7144e374c07092210be2418c1da866d0dde5a1436a88a9114e212c41c86910e165b3c2448531099648b422784ed02fe01d40f5812a81c328948fb8a271ba619b4030880f0dde5a1448985ff265e128c878839d0a6203b41a68e85128502b61b28014813f112422a408ba97e0382036ccb10935018600f806100da022c04f855b00a61c5c21983a31519027e030963d011703b4030801f0ab6014c2b0808b1452059c44d91c902162a3455487b5130a2a7a045c06d01da1b74030801f0ab6014c05690611136224c44e91c9102245243aa80ef01161ed408592fd14ea29e426386e7076a418c0ec809e8117104c2499071274e19bc2aa84630b06022c0aa811c81df418444991490ab6014c0858a8908f629f4209907105221552056c6dd144a4ea444e80d708f6287471a80ac81af286c24981e480db156c029856100c2007c55580d70685018600f855b00a615840308aab00da08f406bd2fd14fe1074553406d898e1584030801f1556035c2b08061003e01b455540d7873e046a036c6fd09ee1c54219836d0aea05041c78ef922523b32030c01f0ac2018403680d72f0a28a4540865f04864c349eb88930d5609dc55440d780da01842ad805301ae0d5c077823d261a042e379853507a103be12183570cbe131cb00849b0aea1bf436a930d1136226442b979b1072582c334867f14f6288453e40d780da01842ad805314361b540778a1d01ae2892077c6d5015650242f8922125ad035e1339601093501b6030801f142e298c52b855b00a61b54961889b10960c5c52f4061803e01b403086d5258622742ad805301de035c11e40ef803e11ec53140618ab6007c036805306ae4bf498683a311362a348e484c70ae65c8c0308007105e2a7c978843301d901b697e8a28803f01b400f80ef021e126c32f91190dde1b54976810b209619cc0b7917d14ae277c11e410f8cf6042e36a906d0b8d03be50b92ed027e2872036c561003e29842ad80530dde01b424d813f0cf62a2c2e38535015312b4455406d8ac22a9c2b0801f14c2289c6e9968511524724425855b00a6158495c80ed0f6a2a743329221077e17c4b738a7e803f156c029856101de289c12188e711d60cb4211806d003e4c0c67e80a9114a447c3aa91d720b20ce419b93d102ea1abc35482bb01da15441e2861d0eca5ceca72826904d6086c9a28195022212b200fc56101de01b4196810b14fe25b411e9345003d042e1b7849b0ac203bc196820d0922065400391f121022a8c2608a9d0ce645fcb4188a706661b5c43d406d8ac203bc196811b064a042c1b7832f093607f40ca896d2d0629fc339849100d9042e2b0832d0236156c0298cfd268a065437b8535095903be077832d0ac2042c08d934525da0652085c32d01fa08f4085889320760b148bf849b041a0b8c53d410ba26a4edc51240fd8dee0b5a077c561065a25b405f823d268a046a076c10b01de03b437194b30aba157c52780fd148503be02980ef14a603b452286792f5e22a445288ab102244443aa810f1486468ca00917b209e291c1dc84bf0941043e8fb810b820a03bc52980ed148a294408d80be820b03b452280ef14a6414452884130cf2444c88c8a470cae261452540ed81de294c0858a4701da4bb452840ed81da290c2b0810481db03bc529810b148e1044889867b0ce603b2085c5730216014c0778a53028210840878a4d036e45fc45587550b0214c49ad410f821e04fc520410f81de294c106849b04aa05bc0d7410b8216291c0828543039a0222085c10501de294c976855d14a104160828a41149e4144528810f0d3a042a087ca4f01de294c0828a4120a229440bb884b03d2290c328866d021e1e52082c115020a294208ac0ef14a6293c336865103d2290c0bb884b0216043e36d85f91495042e0778a5321de1e5452386f50ae610845264105949e04140778a530cda5a14454884b02160cec6f593d2821747dc521410580a6041452184a7277d0416029810514a2293c329841101de294c3369261142a292c12182590972291c24496ba820b293c07781e914a503d6bd790fd2b7903be07792fd148903be07780f3a08e014a077ca4f08b20084521960f148e124c8ae8a4d08261be409e840d0be2)))) (q (q (ReplayFast.packedGroup 6 0x10c16941498086382a066c043019904c602190c48083010c02041218086374a08ec04304b9043e02191b28203010c51340ff80862a2a06fc04314c1036e0218aa281ab010c53f40d3808629c2068c043154d03160218aaa8183010c63540bd8086313205cc04316d102de0218c92816b010c58c40a980862fda053c04306d902960218bc6813f010c54e40958086158a00ec1690039024e9d4889b1096204432884932262221cbcc40858dce0212022ca65004229f2021c043008901d603a8a18811708fc8eb8425075d021683183ab011501c61c6910e8087010c2ae81f91931010e371855f010a48640fc8043021e13ba021c1f9010a5e5415c80710b26010a041c32500dd01f632b8a9a80ef1a1c8754043a4c2010c8fb86e322b2034496e407183f215742ce85a102c2036a035c00100a501760b5869a80a3052c022d051008a0004021404586d6199c02180450e2610cc028878300ba2f7428384ba80bb14d4022836b0126078437787130982030483987af00ba2f148c9867b0ce606ec052820080bb19b4b3f85570c0a444c0c181850c5618741358ac880a31c4c219805b00a25b8c02e832506d6024c38987031f520bfc6a8405d8a6a011402a88ab0eaa0dac049866700ba02d405b8029266501761b592eb064a024c02186e509be16040db81512e3e52641bf4051808a1c4c219836b0cce010c25d873302e6104412a9547216219b43398b51186212445d84043a3ee014450c805114de01742ff8a6b0086126c022905114aa0dbc96396e314850176022805114de010c24d86ef14320a7c32a90f706de414452a404380a247dc50c805123ee45dc52a804301da0d3c15a80450db229bc33682430dde5a140c388a9114a153cb22404380864f34022805300a21bbc3898a6f086612ec29a80a92cfd010e022805d06d6010a02ec55d00a20174035915714a901ae82884fb0abd017693080ed0db2014402281cd00ba29bc54d8a252b42196c1318a7d082601aa02ed261008a1bbc97f866d2d0a0f9c2684043808601ba028d05100ba01dc02980450e661c4c038807d0c42098c33d867300a2126c9cf80a5023901f620885c7222642c4454823d02de2044006814100fe06b41e18a7c80e31044336807080ef486402ec05d20a2011439980b904c629f454d8a5f018a2894207806a80bb01f403b905106d6014c02287130106017416c84331509017632986ef00b9020e02280530dde1ccc38982bd15361b5c2198411032a14d488984ad0cf619cc446849b2afe4e7a03bc04500fa1bbc07686d920a201dc52e82b5030e1aac02840778b5203b403e805180a60114028823d0ae608340a0807f001a108438280770261014620886d90dde14d426086b1222603042568051056a19ec4468cfd0932230445e8371217a1c3c48687a30fc901f62ae81f9039a15b42d0406b848616a4255405d857a01aa022c0450cb20b6c03e80950172020c33190d100a6017402982d9041a08f202ec04505b628a403e849b053e19c402e80ed0cb2298c1a78243056a025405c96d510d6416419e816f00fe0b6454640838cb2011416d8a6300ba03b403e8a29153e5b8415a834f1c0a020c67087c70dbe03fc19081210ef21f8c1ba407d808a0b6c554405d808a0b6c5549795008a014c32c80950e260b64219823c808b011432c871301a60002022c2db00ba2c5c02e809505b61c4c16c804515f9017604a80df0af60b6c2118659014e01f4000836b2dc6005402e83552f9a2fbc2ff96fb1c9101f632c82db00fa2fe202ec423092e0174ac28e3c812b0b6c8fb8095183e5b8c8fb871900020b9a04ac659012a0b6c8fb8bc8812b0b6c38c91f705ce0004bca871923ee0b9c613871318360d04a2692510c2d020e15a87b504860d3cb2e407f801a0f5203ec35500020dac00a4017899a014a006c00d00de027403e800d002a00fc005960f09ee025c0e5812b002e096c04a819d013e539c041807f1f063bc47328f19098a09e406a80bd0f25027e12f92071be252fc28c82cf0eea37ba04ac00b02563af4903807fa68a52fa03ec1c900fa01fc0d1809703961c1404a407d83960a9200bc113145100360a481a3033a073404f8379012e00fc00682d1002e002c03e826f0202052e030856282033cd47e88f091d22040406a82aa817f3ffc13c8e90802f003416881490346027c1bc8097007e07241b5812b297e005c03ec07d0985005e29180bf098e15148fb80170722237a05fd0f30dc21824826400d80fe05240d18573039a027cb078379069a025c01f81c903964dfc006812b1b3a052c53e8aa9017e2a9a0a5c4f7232244a400b91e2801b05242b9800d06f2025c0e486e3098e1dbc00b820511be43048f3400d829215cc0e6809f00a6583c0db8531001a29f42888aa88293072404b837902920dac08e876f002e52fc9a44149a68a11ca04fc379013d04be0a482e0812f025c0cf803f051e06840a5812f093600040cc9439037605cc79b409782ae4d74000814d06f206640d094bf012d055e0d08dc9029a0de40cc81a10296067c01f82cf00163a4c13c830f1faa3a4c79b80d51bb61dc43e790a302ae053c81782411dcd0556077815924590536184806e829706848004143860e06ca097c3931cd209d4738412d83de4b2208ac64904a609441274043864a045414d831d002a) (ReplayFast.packedGroup 6 0xb3c3979031026e07fc01c81b9031a40d47ea82250e12529c76f83f109ce403a01ccf491ec61c247b64033834a54f40af80332062014426f8001057a465c14b91230d3639740eb80af056241d47078eb51cbe3db4137814f044a1562019c15f2fa100c6007803f036200c40af872f00e234ca018c03f0362003c0308377006600c401482c712e600e418a86bd012a15341ee90310e5e013c90682a1019e013204ac03f036201844b980e906ee0f8c692903101960a2c08b83e1009e013679b8fd51ed63e9c7238153042e0252019c13b007e06c4007806106ee013431a86450c7a05fc04c818f086e0edc2598033055a06f4397839726320f8c34d81e31faa3dac723812d06b6013c0a980372da1013601f81b1001e0184026854d20621cbc150920101d60324127404d807e06c41bb83e31a4a0a1c0638f371faa3dac7d38153009a085c9068e47012b00dc0c196d080e3032c730406b86ca01aa030d031013a0142007d3710212014a006c00d00130024007801f01b605a414b937b2fa21a6c201809724f201c4030844f19b6545c98f4071807e005c99092fd012a425c808814b184d003e06e80db26f60ff405d80090002100c1f181690d365f447f584230396025c01f80df001601c420c8e4b001202ec00740718af23b9c77a9029202640744a3844d01c601c206fc06f00061d1c75e937c81bb002406d937b0806025407d40db8b22165c81840bb839a02ec203800d26f502ee00681691fd60a5c50480bb06f2016c243811301b6410459f942902fa093206dc37902d22824089904103360674105815881771bfc9b881a1033a4be4a8e8001003d01b60368a1c8117141407e8a1c80e704fc28240558006007a025c505003f007c11e4035806a034200fc055003e012c03980d3092a25b406a40738096034409080a3003e01540368243004244842b68dc48097007c02a806d01463dd437b804b04c6471a025c1cd0936032c2b696b5036601cc086804a80db289412c807480ab01b4554806d145203140ab86d50902226441c808b093613dc23688f311de028c02a84e1154a08ec386866b099e207429d8539042e13e415382b5294d015634c8042803f01b427b8053017611b4021801f018a055c554853501161d5c24d869909c1007e05d80a3003e1b5402a401f80da010c05d80d1006a1a6400f405586ae1204449903b0cbe1bdc09c8cbf2cfe01542488a7c817701b40808a25084e28a2036c0bb01ba4bf4823915d00a601b453e8aa10a6a266c06d406d81761944823805322ba037421186d50de614d4036871d113220e40b8870a81bb4bf427b8045208e014c25980170a6a0cfc091902281b72a6c08f922081774bf406a904700a6457406d80d101ce124c20980bb027a4f1404f40bb8df2103203ec65100f9028e06f80bb14aa037453180a301e5041e2a1835e81e7037453180bb14aa037c88d8a56817702ec08380f314c5041e05d8053020e295c2ad914b04c229741ce891314bd041e06f94e114bd037607980bb81ba02ec97e8a6281bb295c05d8a6301be00ec11e80bb14c6037c52f9283020e0802051d2b3112640ec05140bb81be109c52f40a381be1b5487785c70fda08f2036c0a3059e046a01ac0db0bee1bbc06e80bb01be00d406a9647194622a407f906510ae0c7416a95da806b02ec06f85f70dde19b439a88a910ae212caed81f700da1a2401a8121106d01b6036810081bb036c2fb86d90dae03b404f934501fe328c06a800701a603741de943881bb1b6407686d7013e036c2fb934501fe328c06a800701a6040409085ab01be090c89040bb82420cb42fb80dd00a60c8c0ca830301aa0504006820d0ae601fcbac849b01760dbc298813281bb048419681cd105a17dc377866d21c220e4aed95d10e1607dc1dc8531120e022411e887d01aa1cd42b682ef1151028e05180ec803f1bbc24d829f0caa19c400f85f1196243dc435836f0ea6037c83091811482028e1a68082803f1c0c377849b053e195403286ef053e195433880a301be03740a8801f24422974ab283c70bfe29041a68cb1026a21b206ec02125ea464c11e40a3853e195411f8f752cea0dbc454827f275a1a0404f92210291022e14f8655047e19c44778157018a23cc53183c70daa133c8c08245153e120455285f103c2226c8eb87bb10960ebc34b80dd0e06418c1e58a730c5e455404580a30bd21ab40fb8467050205d4138410b8af6042604e850481570c941b2806e814b44443a990d68127000c81740799a4a39842a692011241007600e8bc9014a1b5403c90ef013501e604e8a548077130486a8831104202ac9a188d90861007605286d5178a4bf43288bbd003a502404d401d814a1b54b0081bb0126411c5e04009801201e40b081cf0a9900260e6801d00120584084827325fa153493a84e50d36138c298806f063a00ec0688a8914fa2a842e586d502160c6a084c00900a6007427181610a9a0ff40378113167e04548358108822708f408980e18746031200ec00906f2366c26f94d70346067401f812b003a002c7488fff20663cd47e89097044a1cb2004c009090e01ba004c1cd09be038404b8009000606d2004c19b09be00220acd0750089017e11781ed0596029a021c04300bd055e02197b481cf010c073415180860ba20a6c04304f5046e021811a8297)) (q (ReplayFast.packedGroup 6 0xb42d381a71e12150c00f832d1ed2051c14d857b070e04943ce877b0fc24d84771802905ea53141678f8f002a096c1b1402d803606a4034802d0ada00140109593017e0512016c0690af6065c2b6856902de1224002802b88da04840328a81151a104c337912b283100a684f9713070d009e07f957715190066010804e802f0c94019400f89360a7c0804009a08e001400786870c1e4ae4b00800104e6002403b80c70352453c984834d00a21aec08e89bb002d00268238008801f003c37f82c300ad005e00292fd0002582c073804502620084673809a801f1bfc7d0963d208e001400080210012002c14f80748013003c8b9400781b2071a002c009000e00142bd801700e62aa200bc019002d00761b28325005500660048007000a15ec0394017800a0734083814a801300144388007000a15ec0254007a08e0016002960f000d001600b8007001200145dc801d114a43e43a9928d00310016003801700f6002409f801d114a43e43a980a5251a0d4c002401d80121b54377904b02de171cbd7917f0cf64e7c171807f1689005e9a28006800b2fb4002801c800f009c02d8007003e4bf400b80090daa00a42308062802f002400b8bdc80534bf40048359005a005e01d8bd0800f009c37f82c300b6009c97e8001151229f4003897d000a005a013c029155231b4004802f004e34e41b08b16805f000400486570db64a340e2889317f245242dc9438805300240148a89000200b468d80ad17b900b6004836115f100a69768008804f309c0028c8880332e1c0028bac800f002403e8105151229f436e94090011001600c80270062418c9108233076a00142ad8cd709da152c775820903bd00169108027000a418c00c83b500523bac2764005800a00c401380190012001c31e80ef00530004028400788460ed4017857924421b9c1d5956d203a173c80984d30de63b9c83182331d5a17c4042802d0186335c723853100a2064c3ab40058832009c83192210466001c3408004803300649109063046600a430a86810832009c002c009000a1c5c9578034803300c40139063244208cc7b894bf003200a430a802f0af2372438186e713160d2c26c80ee805f1bec33f80848053418c9108233004e03e200cd063244208cc013803101f2156c831922104660ed430a80290032059465740298ab6418c910823303da00a41da808503be3e1425880b0804f009c01780410ab6014401892210be2002401c8be700ce2c0201cc0090daa4c3444c88931072452485e806317b900be83181eb244208cc1da8665005e42ac27686c7099605ec205817f245a1154078809101023bac2a590a91a6500be83181eb244208cc3738127025205fc01e8154804f1c5c01892210cca00e430480270bba42b42ec83ad03ba0da2013c03124420ed43738365009a00bc0138087024e4d041368cd70ab60172026d063076a07ac1b282bf022a09340be834880730afc83181eb244208cc1da86151dd610241ff934101ca0454126808f2e8d00c64c2922f0062191401c80ef00a201040598014807313dc1da8423000e0f5c2e78da309a6365a01ac0a7002900c68318433244208cc3738705098e49dc1a5400981a2027401880d1001202e401a80b70cf603040558b09015100d606090470de6053497e80bd01a200048c789612e6a20c2004c0d1006200d406084b70a6a15ec1928033010600240494035a57200c600080d080570dfc012c011208e014401a8b3f004a50a400892fd208e00e40bf802b01ee4ddc01886cf248e0ac2015c0350072009401583a92e1a545201cc035167e009400892fd208e12cc00b86ff28520b0c076803924920bea01ccfe11db6477463882df03e23e2201ac01125fa00fc00f85752c020e82008c04d00de00440b580350072349409f854c809b01bc008816b046a08c401a8025009a00e401f8107277e3284820801502de015427183a903de039c4748105019a0d740364055a022113c027c1110135004601a8025009a00e4037803f0022014c02780d68023132401f857b124240c400880f70ae6426c04684b2806b013401c803f002a00d47ff404d807201bc01f804d003e041c028404f81ee5e3201ac0a3006a126a026c03f0e2e0094264978d01d2014404482e509ba050a01cc06f007e0abc01c804d00a202242a48202809b009459f92472af6132492486bb223a34bc1014039802a4b9408d403586de4b94087401380263d02019c06f001e0e1a018c9f32401003e018800f000600d40628031006a00e40078003009a013c01984d718b500ce1a686d52ee2226c425803100660a6c1ed404f89ee016c0188035001e000c070404d801e15cc01a80030062013454680e100d62faa026c00f0ae6000c196801e8073003c0018031155100d60078003006a034400780390ae61bbc001834d144a098c89c4039801e000c0a54035801e000c018829b069a19b40298039003e11b4090871706ca041439a8065115222942448493092e47243a991bf006a035406981010f6a1a0404f805100b24e5201cc66d0ae655dc06a80e72d0a03d424988a9013e212c66392208067194432a80b48063003cb0792fd007e000c01886ff00d6424402880788063583c02a800f807e003c0d983771bd1003e030800f06ee00fc0188033206201440d2953d1c8e146c05080370002) (q (ReplayFast.packedGroup 4 0x3f5444b822d137a008c0978f0a800701a40014005800a003c0148007084e03fa003c007084e003a003c029003e0024003800f00a6014481885792cfe22ac3aa82d90a6a4cbcb5b80d30206027a007c029003e0024546800701c2014a003c029003e002400780110052007c00980070ada006c007826507765874298836501da0ddc1a6829b02420024236849b0ce215ec196802720023dac7ea8e4703820c7c19080370f361e843f1837300ca011c23b400f8036003a009c01b007e003e005955f069a00a400f81210012126c00c800e800f00a400f81cd003a00a400f81cd004215ec0768025003600ac1bb8007002a017c016935d228a06ac9068031005e3c5c7a480131d6900be0e091ff0f3a46940174031823238a2017d50d28ca3962016c1cd002a15ec0c4802a800f00a400f80ed004215ec7b596151faa4d748a283211dce48340038e46803700a400f81cd0af60cb4137801b20023dac02481c08057126c014801f0012002c1c2829f001e0d340458a28804b0094aaf4029827e4d14021401b803e45f40ce801480330a7cb248a28802b00b400d857b0b4e069c8238543002a06a42b6801f001654f40b7800500220064010805500560ddc1b282a909c648ac74b8fd1076a374428d91792aa6377c72e835b03ce49ac76240158036) (ReplayFast.packedGroup 1 0x280010106001c00180170001000e00193710215001e00082cf001a0de401f80030016025c0e481cb0626)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34560 : (runProg 6 (evenMask 217) (s34560,get4 s34560 0) p34560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h60 h64 h78 h79 h86 h91 h95 h96 h106 h109 h120 h124 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s34560 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u1 Z4 1)⟩,⟨(R u91 Z945 91),(R Z4696 u120 120),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1857 68),Z5657,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u60 Z2680 60),(R (R Z6778 u64 64) u128 128),(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u68 Z174 68),Z3854,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1152,(R Z4858 u78 78),Z1152,Z1152⟩,⟨Z2026,Z5852,Z2026,Z2026⟩,⟨(R u117 Z2844 117),(R Z7007 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4142 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1338,(R (R Z5174 u86 86) u120 120),Z1338,Z1338⟩,⟨(R Z2210 u47 47),(R Z6218 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3039 121),(R (R Z7271 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z653,Z4418,Z653,Z653⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5354,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6540,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3418,(R Z7533 u95 95),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3719,Z7835,(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R (R Z4762 u78 78) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),(R Z5698 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2726 53),Z6827,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z228,Z3880,Z228,Z228⟩,⟨Z1189,(R (R Z4894 u78 78) u120 120),Z1189,Z1189⟩,⟨Z2055,Z5978,Z2055,Z2055⟩,⟨(R u57 Z2917 57),Z7058,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4210,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u60 Z1410 60),Z5207,(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2234,Z6294,Z2234,Z2234⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z7351,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z738 79),Z4519,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R Z1734 u42 42),Z5389,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2503 u128 128),(R (R Z6650 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3472,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3761,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4785 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1964,Z5738,Z1964,Z1964⟩,⟨(R u117 Z2747 117),(R (R Z6878 u46 46) u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z3995 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1270 121),(R Z5082 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6054,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u121 Z2937 121),(R Z7114 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4271,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1479,Z5259,Z1479,Z1479⟩,⟨(R Z2264 u42 42),Z6350,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3258 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4596,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1782,Z5525,Z1782,Z1782⟩,⟨Z2601,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2601,Z2601⟩,⟨Z3547,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3806,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1093,(R Z4824 u78 78),Z1093,Z1093⟩,⟨Z2000,Z5805,Z2000,Z2000⟩,⟨(R u53 Z2763 53),Z6953,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4032 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1308,(R (R Z5134 u86 86) u120 120),Z1308,Z1308⟩,⟨(R u106 Z2176 106),Z6146,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2977 121),(R (R Z7167 u46 46) u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4378,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1520,Z5301,Z1520,Z1520⟩,⟨(R u106 Z2391 106),(R (R Z6446 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3357,(R (R Z7478 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z864,Z4652,Z864,Z864⟩,⟨Z1817,Z5558,Z1817,Z1817⟩,⟨Z2649,Z6736,Z2649,Z2649⟩,⟨Z3599,(R Z7755 u46 46),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3677,Z7806,(R u1 Z9 1)⟩,⟨Z956,(R Z4714 u120 120),Z956,Z956⟩,⟨(R u68 Z1863 68),Z5673,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2695,Z6788,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z181 1),Z3861,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1162,(R (R Z4872 u78 78) u120 120),Z1162,Z1162⟩,⟨Z2030,(R Z5859 u120 120),Z2030,Z2030⟩,⟨(R u117 Z2848 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4168 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1375 91),(R (R Z5179 u86 86) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2216,(R (R Z6232 u64 64) u128 128),Z2216,Z2216⟩,⟨(R u60 Z3072 60),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z658,Z4478,Z658,Z658⟩,⟨(R (R u96 Z1658 96) u128 128),Z5362,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2481,(R Z6560 u47 47),Z2481,Z2481⟩,⟨Z3425,(R Z7553 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R (R Z4767 u78 78) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1937,Z5707,Z1937,Z1937⟩,⟨(R u53 Z2732 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z249,Z3884,Z249,Z249⟩,⟨(R Z1203 u32 32),(R (R Z4900 u78 78) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2060,Z5992,Z2060,Z2060⟩,⟨(R u57 Z2922 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4228,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5228,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2238,Z6310,Z2238,Z2238⟩,⟨(R Z3205 u128 128),(R (R Z7361 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u79 Z746 79),Z4530,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u106 Z1743 106),Z5401,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6662 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3501,(R (R Z7632 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3776,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4792 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1969,Z5745,Z1969,Z1969⟩,⟨(R u117 Z2751 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4006 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5103 u86 86),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6078,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2941 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4291,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1498,Z5267,Z1498,Z1498⟩,⟨(R u106 Z2279 106),Z6374,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3263 u95 95),(R (R Z7443 u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4604,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1790,Z5531,Z1790,Z1790⟩,⟨Z2609,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2609,Z2609⟩,⟨Z3570,(R Z7719 u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3826,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1100,(R Z4842 u78 78),Z1100,Z1100⟩,⟨Z2008,Z5810,Z2008,Z2008⟩,⟨Z2806,(R Z6968 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z366 68),(R Z4042 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1313,(R Z5141 u86 86),Z1313,Z1313⟩,⟨(R u106 Z2181 106),(R (R Z6166 u64 64) u128 128),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2981 121),(R (R Z7172 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4398,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1533,(R Z5308 u120 120),Z1533,Z1533⟩,⟨(R u79 Z2434 79),Z6470,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3375,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z894,(R Z4660 u120 120),Z894,Z894⟩,⟨(R u4 Z1827 4),Z5570,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2661,Z6742,Z2661,Z2661⟩,⟨Z3611,(R (R Z7763 u46 46) u47 47),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3684,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z970,Z4730,Z970,Z970⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5678,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R Z2715 u120 120),Z6796,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z207 65),Z3868,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1177 u95 95),(R Z4884 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2036,Z5868,Z2036,Z2036⟩,⟨(R Z2880 u64 64),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4182 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1387 91),(R Z5185 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2223,Z6256,Z2223,Z2223⟩,⟨(R u60 Z3076 60),Z7301,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z666,Z4494,Z666,Z666⟩,⟨(R u65 Z1689 65),Z5368,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,(R Z6577 u95 95),Z2487,Z2487⟩,⟨Z3443,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z4773 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1949 u46 46),(R Z5721 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2738 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3954,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5067 u86 86),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2071,(R Z6018 u47 47),Z2071,Z2071⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7078 u46 46),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R Z515 u15 15),Z4246,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1455,Z5233,Z1455,Z1455⟩,⟨Z2242,Z6326,Z2242,Z2242⟩,⟨Z3209,(R (R Z7391 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4546,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1750,(R Z5408 u120 120),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6672 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3528,(R (R Z7651 u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3784,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4797 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,Z5752,Z1973,Z1973⟩,⟨(R u53 Z2755 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4021 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1289,(R Z5109 u86 86),Z1289,Z1289⟩,⟨(R u106 Z2163 106),(R (R Z6100 u64 64) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2945 121),(R (R Z7136 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4299 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1506,(R Z5281 u120 120),Z1506,Z1506⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z6390 u47 47),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3323,(R (R Z7452 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z811,(R Z4608 u120 120),Z811,Z811⟩,⟨Z1802,(R Z5538 u120 120),Z1802,Z1802⟩,⟨Z2623,Z6716,Z2623,Z2623⟩,⟨Z3585,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3830,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1130,(R Z4847 u78 78),Z1130,Z1130⟩,⟨Z2012,Z5838,Z2012,Z2012⟩,⟨(R u53 Z2810 53),(R Z6979 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4046 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1322,(R Z5147 u86 86),Z1322,Z1322⟩,⟨(R u106 Z2186 106),Z6178,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R (R Z7214 u64 64) u128 128),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u45 Z606 45),(R Z4405 u120 120),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5329,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2444,(R (R Z6492 u64 64) u128 128),Z2444,Z2444⟩,⟨Z3385,Z7501,Z3385,Z3385⟩⟩,⟨⟨Z914,Z4674,Z914,Z914⟩,⟨(R u4 Z1834 4),(R Z5577 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,(R (R Z6763 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3633,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R (R Z7826 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R (R Z4756 u78 78) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1900 117),Z5691,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2721 53),Z6804,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3876,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1181 u95 95),(R Z4889 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2045,Z5962,Z2045,Z2045⟩,⟨(R Z2884 u64 64),Z7042,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z440,Z4197,Z440,Z440⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5192 u86 86),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2228,(R Z6282 u47 47),Z2228,Z2228⟩,⟨Z3158,(R (R Z7319 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z732 79),Z4506,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1700 65),Z5383,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2495,Z6630,Z2495,Z2495⟩,⟨Z3458,Z7576,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3756,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4779 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1959,Z5733,Z1959,Z1959⟩,⟨(R u117 Z2742 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z281,(R Z3986 u78 78),Z281,Z281⟩,⟨(R u57 Z1245 57),(R Z5074 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2080 u120 120),(R (R Z6028 u64 64) u128 128),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2933 121),Z7093,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4258,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1470 u61 61),Z5251,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u60 Z2250 60),Z6342,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7397 u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z771,Z4551,Z771,Z771⟩,⟨Z1765,(R Z5414 u120 120),Z1765,Z1765⟩,⟨Z2560,(R (R Z6686 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3534,(R (R Z7666 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3791,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1082,(R Z4817 u78 78),Z1082,Z1082⟩,⟨Z1977,Z5800,Z1977,Z1977⟩,⟨(R u53 Z2759 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4026 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1299,(R Z5114 u86 86),Z1299,Z1299⟩,⟨(R u106 Z2169 106),Z6114,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R (R Z7157 u64 64) u128 128),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u68 Z574 68),Z4310,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1510,Z5293,Z1510,Z1510⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z6412,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3351,(R (R Z7467 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),Z4616,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,Z5553,Z1813,Z1813⟩,⟨Z2645,(R (R Z6730 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3593,(R Z7735 u95 95),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3835,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1137,(R Z4853 u78 78),Z1137,Z1137⟩,⟨Z2021,(R Z5843 u120 120),Z2021,Z2021⟩,⟨(R u53 Z2820 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z384,(R Z4124 u86 86),Z384,Z384⟩,⟨Z1334,(R (R Z5161 u86 86) u120 120),Z1334,Z1334⟩,⟨Z2191,Z6190,Z2191,Z2191⟩,⟨(R u57 Z3013 57),(R Z7254 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4413,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u96 Z1644 96),(R Z5336 u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2448 u109 109),Z6514,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3412,(R (R Z7511 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z938 u27 27),Z4686,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1848 68),(R Z5583 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2673,Z6773,Z2673,Z2673⟩,⟨Z3642,(R (R (R Z7786 u64 64) u95 95) u128 128),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u1 Z5 1)⟩,⟨(R u91 Z948 91),Z4702,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1859 68),(R Z5659 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u60 Z2681 60),Z6781,(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨Z175,Z3858,Z175,Z175⟩,⟨Z1156,(R Z4869 u78 78),Z1156,Z1156⟩,⟨Z2027,Z5855,Z2027,Z2027⟩,⟨(R u117 Z2845 117),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4154 u86 86),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1339,(R Z5176 u86 86),Z1339,Z1339⟩,⟨(R Z2212 u47 47),(R Z6222 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7277 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z654,Z4419,Z654,Z654⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5356,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6548,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3420,(R (R (R Z7538 u64 64) u95 95) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,(R (R Z7836 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R Z4763 u78 78) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,Z5700,Z1924,Z1924⟩,⟨(R u53 Z2728 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z238,Z3881,Z238,Z238⟩,⟨Z1192,(R Z4896 u78 78),Z1192,Z1192⟩,⟨Z2056,Z5982,Z2056,Z2056⟩,⟨(R u57 Z2918 57),Z7062,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4217,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5223,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2235,Z6298,Z2235,Z2235⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7352 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u79 Z740 79),Z4520,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1735,Z5397,Z1735,Z1735⟩,⟨(R Z2504 u128 128),(R (R Z6652 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3489,(R (R Z7617 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3762,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4787 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1965,Z5741,Z1965,Z1965⟩,⟨(R u117 Z2748 117),(R Z6879 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z315 79),(R Z3996 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 Z1271 121),(R (R Z5084 u86 86) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 (R u45 Z2100 45) 57),Z6064,(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 Z2938 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z546,Z4278,Z546,Z546⟩,⟨(R Z1495 u95 95),Z5261,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2269 106),Z6354,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z7422 u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4598,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1787,Z5527,Z1787,Z1787⟩,⟨Z2602,(R Z6702 u47 47),Z2602,Z2602⟩,⟨Z3550,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3808,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1097,(R Z4825 u78 78),Z1097,Z1097⟩,⟨(R Z2001 u47 47),Z5806,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2784 117),Z6957,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4034 u78 78) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1309,(R Z5136 u86 86),Z1309,Z1309⟩,⟨(R u106 Z2177 106),Z6150,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4380,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1521 u32 32),(R Z5303 u120 120),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6450,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3359,(R (R Z7482 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z877,Z4654,Z877,Z877⟩,⟨Z1818,Z5566,Z1818,Z1818⟩,⟨Z2658,Z6738,Z2658,Z2658⟩,⟨Z3606,(R (R Z7758 u64 64) u128 128),Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3680,(R (R Z7807 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u91 Z958 91),(R Z4715 u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1864 68),Z5674,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2696,(R Z6789 u46 46),Z2696,Z2696⟩⟩,⟨⟨(R u1 Z186 1),Z3862,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1165,(R Z4874 u78 78),Z1165,Z1165⟩,⟨Z2032,Z5862,Z2032,Z2032⟩,⟨(R Z2857 u120 120),Z7022,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4170 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1376 91),(R Z5181 u86 86),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2220,Z6234,Z2220,Z2220⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7291 u47 47) u64 64) u128 128),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z660,Z4486,Z660,Z660⟩,⟨Z1659,Z5364,Z1659,Z1659⟩,⟨Z2482,Z6562,Z2482,Z2482⟩,⟨Z3427,(R (R Z7556 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,(R (R Z7842 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z4768 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1943,Z5718,Z1943,Z1943⟩,⟨(R u53 Z2735 53),Z6843,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z250,Z3885,Z250,Z250⟩,⟨(R Z1207 u32 32),(R Z4903 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2061,Z6002,Z2061,Z2061⟩,⟨(R u57 Z2926 57),Z7071,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4230,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1431 96),Z5229,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2239,Z6312,Z2239,Z2239⟩,⟨(R Z3206 u128 128),(R (R Z7366 u46 46) u95 95),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u79 Z749 79),Z4534,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1744,Z5402,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6666,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3503,Z7641,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3778,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4793 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1970,Z5746,Z1970,Z1970⟩,⟨(R u117 Z2752 117),Z6895,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4008 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 Z1279 121),(R Z5104 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6082,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2942 121),(R Z7133 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4294,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1499 u95 95),Z5278,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2281 106),Z6377,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3317,Z7448,Z3317,Z3317⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4605 u120 120),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1796,Z5533,Z1796,Z1796⟩,⟨Z2610,(R (R Z6710 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3581,(R (R Z7722 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3827,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1101,(R Z4843 u78 78),Z1101,Z1101⟩,⟨Z2009,(R Z5812 u120 120),Z2009,Z2009⟩,⟨(R u53 Z2807 53),Z6969,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4043 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1317,(R Z5142 u86 86),Z1317,Z1317⟩,⟨(R u106 Z2183 106),(R (R Z6168 u64 64) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7191,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4400,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1539 96),(R Z5309 u120 120),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2435,(R Z6478 u46 46),Z2435,Z2435⟩,⟨Z3376,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨Z899,Z4666,Z899,Z899⟩,⟨(R u4 Z1828 4),Z5571,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2662,(R Z6744 u46 46),Z2662,Z2662⟩,⟨Z3613,(R Z7764 u46 46),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3686,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R (R Z4751 u78 78) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z5679,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R Z2716 u124 124),Z6798,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3873,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1178,(R (R Z4885 u78 78) u120 120),Z1178,Z1178⟩,⟨Z2038,(R Z5871 u120 120),Z2038,Z2038⟩,⟨(R Z2881 u64 64),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4186 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5186 u86 86),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2224,Z6266,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7302,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z669,(R Z4497 u120 120),Z669,Z669⟩,⟨(R u65 Z1692 65),(R Z5369 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,(R (R (R Z6597 u64 64) u95 95) u128 128),Z2489,Z2489⟩,⟨Z3446,(R (R Z7566 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R Z4775 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1952,Z5723,Z1952,Z1952⟩,⟨(R u117 Z2739 117),(R Z6850 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z3980 u78 78) u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1235,(R (R Z5069 u86 86) u120 120),Z1235,Z1235⟩,⟨(R Z2077 u120 120),Z6022,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2930 121),Z7080,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4249,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1459,Z5234,Z1459,Z1459⟩,⟨Z2247,Z6330,Z2247,Z2247⟩,⟨Z3211,(R (R Z7392 u46 46) u47 47),Z3211,Z3211⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4547,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u106 Z1752 106),Z5410,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6674 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3530,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3786,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4798 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,Z5796,Z1974,Z1974⟩,⟨(R u53 Z2756 53),Z6910,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4023 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1290,(R Z5110 u86 86),Z1290,Z1290⟩,⟨(R u106 Z2164 106),Z6102,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2946,(R (R Z7141 u46 46) u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z563 4),(R Z4300 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1507,Z5283,Z1507,Z1507⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6394,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3331,(R (R Z7458 u47 47) u95 95),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z814 1),Z4613,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,Z5540,Z1803,Z1803⟩,⟨Z2634,Z6719,Z2634,Z2634⟩,⟨Z3586,(R Z7730 u47 47),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3831,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1132,(R Z4848 u78 78),Z1132,Z1132⟩,⟨Z2013,(R Z5839 u120 120),Z2013,Z2013⟩,⟨(R u53 Z2817 53),Z6980,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4047 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1326,(R Z5158 u86 86),Z1326,Z1326⟩,⟨(R u106 Z2187 106),Z6182,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R (R Z7237 u64 64) u128 128),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u45 Z609 45),(R Z4406 u120 120),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),Z5331,(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨(R u79 Z2445 79),Z6496,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3386,Z7502,Z3386,Z3386⟩⟩,⟨⟨(R Z915 u86 86),Z4676,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1836 4),Z5579,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2667,Z6764,Z2667,Z2667⟩,⟨Z3635,(R (R Z7768 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R Z4757 u78 78) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),Z5692,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3877,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,(R (R Z4890 u78 78) u120 120),Z1182,Z1182⟩,⟨Z2046,Z5966,Z2046,Z2046⟩,⟨(R Z2885 u64 64),(R (R Z7052 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z446,Z4198,Z446,Z446⟩,⟨(R (R u91 Z1393 91) u95 95),Z5199,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2230,Z6286,Z2230,Z2230⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z7339 u46 46),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z733 79),Z4510,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1706,Z5385,Z1706,Z1706⟩,⟨Z2498,Z6634,Z2498,Z2498⟩,⟨Z3469,(R (R Z7577 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3758,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1018,(R (R Z4780 u78 78) u120 120),Z1018,Z1018⟩,⟨Z1961,(R Z5734 u120 120),Z1961,Z1961⟩,⟨(R u117 Z2743 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z3988 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1253 57),(R Z5077 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2081 u120 120),Z6030,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2934 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4266,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R Z1471 u61 61),(R Z5254 u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u60 Z2252 60),(R (R Z6345 u64 64) u128 128),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7403,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z773,Z4593,Z773,Z773⟩,⟨Z1771,Z5417,Z1771,Z1771⟩,⟨Z2576,(R (R Z6688 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3540,(R (R Z7672 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3801,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1087,(R Z4819 u78 78),Z1087,Z1087⟩,⟨Z1978,Z5801,Z1978,Z1978⟩,⟨(R u53 Z2760 53),Z6934,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4027 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,(R Z5127 u86 86),Z1300,Z1300⟩,⟨(R u106 Z2173 106),Z6126,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2951 57),(R Z7159 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4311,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1517,(R Z5294 u120 120),Z1517,Z1517⟩,⟨(R u106 Z2385 106),Z6422,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3352,(R (R Z7473 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z849 65),Z4618,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,Z5554,Z1814,Z1814⟩,⟨Z2646,Z6732,Z2646,Z2646⟩,⟨Z3594,(R (R (R Z7740 u64 64) u95 95) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3837,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1143,(R Z4854 u78 78),Z1143,Z1143⟩,⟨Z2022,Z5845,Z2022,Z2022⟩,⟨(R u53 Z2821 53),(R Z6997 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z387,(R Z4126 u86 86),Z387,Z387⟩,⟨Z1335,(R Z5163 u86 86),Z1335,Z1335⟩,⟨Z2197,Z6206,Z2197,Z2197⟩,⟨(R u121 Z3036 121),(R (R Z7256 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4414,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1646 96),Z5338,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2454,Z6526,Z2454,Z2454⟩,⟨Z3413,(R Z7518 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z940,Z4690,Z940,Z940⟩,⟨(R u68 Z1851 68),Z5586,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u60 Z2674 60),Z6774,(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3644,(R (R Z7787 u46 46) u95 95),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3672,(R (R Z7802 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u91 Z952 91),Z4706,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1860 68),Z5661,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u60 Z2683 60),Z6783,(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨(R u1 Z176 1),Z3859,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1158,(R Z4870 u78 78),Z1158,Z1158⟩,⟨Z2028,Z5856,Z2028,Z2028⟩,⟨(R u117 Z2846 117),Z7010,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4162 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1340,(R Z5177 u86 86),Z1340,Z1340⟩,⟨Z2213,Z6226,Z2213,Z2213⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7282 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z655,Z4420,Z655,Z655⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5357,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6552,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3422,Z7540,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4764 u78 78) u86 86) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1928,Z5701,Z1928,Z1928⟩,⟨(R u53 Z2729 53),(R Z6835 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z242,Z3882,Z242,Z242⟩,⟨Z1195,(R Z4897 u78 78),Z1195,Z1195⟩,⟨Z2057,Z5986,Z2057,Z2057⟩,⟨(R u57 Z2920 57),(R Z7064 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4219,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5224,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2236,Z6302,Z2236,Z2236⟩,⟨Z3203,Z7357,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z742 79),Z4526,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1736 u42 42),Z5398,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2505 u128 128),Z6654,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3491,(R (R Z7622 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3763,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4788 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1966,Z5742,Z1966,Z1966⟩,⟨(R u117 Z2749 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4002 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5086 u86 86),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 (R u45 Z2102 45) 57),Z6074,(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨(R u121 Z2939 121),(R Z7124 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4286,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1496 u95 95),(R Z5264 u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2270 106),Z6358,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z7433 u64 64) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4600,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1788,(R Z5528 u120 120),Z1788,Z1788⟩,⟨Z2607,(R (R (R Z6705 u47 47) u64 64) u128 128),Z2607,Z2607⟩,⟨Z3566,(R (R Z7687 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3809,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1098,(R Z4838 u78 78),Z1098,Z1098⟩,⟨(R Z2003 u47 47),(R Z5807 u120 120),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2785 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4036 u78 78) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1310,(R Z5137 u86 86),Z1310,Z1310⟩,⟨(R u106 Z2178 106),(R Z6158 u47 47),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2979 121),(R Z7170 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4388,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1527 96),Z5305,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2432,Z6466,Z2432,Z2432⟩,⟨Z3372,(R (R Z7483 u46 46) u47 47),Z3372,Z3372⟩⟩,⟨⟨Z882,Z4656,Z882,Z882⟩,⟨(R u4 Z1822 4),Z5567,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2659,(R Z6739 u95 95),Z2659,Z2659⟩,⟨Z3609,(R Z7759 u46 46),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3682,Z7810,(R u1 Z12 1)⟩,⟨(R u91 Z961 91),(R Z4718 u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1871,Z5675,Z1871,Z1871⟩,⟨(R (R Z2713 u120 120) u124 124),Z6791,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3863,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1167,(R Z4875 u78 78),Z1167,Z1167⟩,⟨Z2033,(R Z5864 u120 120),Z2033,Z2033⟩,⟨Z2871,(R (R Z7026 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4174 u86 86) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1377 91),(R Z5182 u86 86),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2221,Z6250,Z2221,Z2221⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7292 u64 64) u128 128),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z663,Z4489,Z663,Z663⟩,⟨(R u1 Z1663 1),Z5366,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2484,(R (R Z6566 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3428,(R Z7562 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z4770 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1945 u46 46),Z5719,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6844 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨Z251,Z3886,Z251,Z251⟩,⟨(R u96 Z1213 96),(R Z5059 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2065,Z6006,Z2065,Z2065⟩,⟨(R u57 Z2927 57),Z7072,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z493,Z4234,Z493,Z493⟩,⟨Z1447,Z5230,Z1447,Z1447⟩,⟨Z2240,(R Z6314 u95 95),Z2240,Z2240⟩,⟨(R Z3207 u128 128),(R (R (R Z7369 u64 64) u95 95) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4538 u120 120),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u106 Z1746 106),(R Z5404 u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6669 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3505,(R (R Z7642 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3780,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4794 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,(R Z5748 u120 120),Z1971,Z1971⟩,⟨Z2753,(R Z6897 u46 46),Z2753,Z2753⟩⟩,⟨⟨Z330,(R Z4014 u78 78),Z330,Z330⟩,⟨(R u121 Z1280 121),(R Z5106 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z6094,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R Z7134 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4297 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1500,Z5279,Z1500,Z1500⟩,⟨(R Z2293 u124 124),Z6378,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3319,(R Z7449 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4606 u120 120),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1797,Z5535,Z1797,Z1797⟩,⟨Z2611,(R (R Z6712 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3582,(R (R Z7726 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3828,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1102,(R Z4844 u78 78),Z1102,Z1102⟩,⟨Z2010,(R Z5813 u120 120),Z2010,Z2010⟩,⟨(R u53 Z2808 53),(R (R Z6970 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4044 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1319,(R (R Z5144 u86 86) u120 120),Z1319,Z1319⟩,⟨(R u106 Z2184 106),Z6170,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2999,Z7197,Z2999,Z2999⟩⟩,⟨⟨Z595,Z4402,Z595,Z595⟩,⟨(R (R Z1551 u78 78) u86 86),Z5312,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u79 Z2436 79),Z6486,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3382,(R (R Z7488 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R Z911 u86 86),Z4668,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1831 4),(R Z5573 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2663,Z6746,Z2663,Z2663⟩,⟨Z3620,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R (R Z7817 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z976 4),(R (R Z4752 u78 78) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z5687,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6802 u46 46),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3874,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1179 u95 95),(R Z4887 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2040,Z5954,Z2040,Z2040⟩,⟨Z2882,(R (R Z7036 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z431 65),Z4190,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R Z5188 u86 86) u120 120),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2225,Z6270,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7303 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4498 u120 120),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1694 65),Z5371,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2491,(R (R Z6626 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3451,Z7567,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R (R (R Z7852 u47 47) u64 64) u128 128),Z35⟩,⟨(R u68 Z1013 68),(R Z4777 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1954,Z5724,Z1954,Z1954⟩,⟨(R u117 Z2740 117),(R (R Z6852 u46 46) u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z3982 u78 78),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u57 Z1242 57),(R Z5071 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,(R (R Z6025 u64 64) u128 128),Z2078,Z2078⟩,⟨(R u121 Z2931 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4250,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1461,Z5247,Z1461,Z1461⟩,⟨(R u60 Z2248 60),(R Z6334 u46 46),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z7394 u46 46) u64 64) u128 128),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4549,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u106 Z1755 106),Z5411,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6678 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3531,Z7661,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3787,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1070 u86 86),(R Z4814 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1975,Z5797,Z1975,Z1975⟩,⟨(R u53 Z2757 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4024 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1291,(R (R Z5111 u86 86) u120 120),Z1291,Z1291⟩,⟨(R u106 Z2166 106),Z6106,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u4 Z564 4),Z4306,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1508,Z5284,Z1508,Z1508⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R Z6398 u64 64) u128 128),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3337,Z7462,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z840 65),Z4614,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,Z5541,Z1805,Z1805⟩,⟨Z2635,Z6725,Z2635,Z2635⟩,⟨Z3589,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3832,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,(R Z4850 u78 78),Z1134,Z1134⟩,⟨Z2016,Z5841,Z2016,Z2016⟩,⟨(R u53 Z2818 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4048 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,(R Z5159 u86 86),Z1328,Z1328⟩,⟨(R u106 Z2188 106),Z6184,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3010 57),(R (R Z7247 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u45 Z618 45),(R Z4407 u120 120),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5333,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u79 Z2446 79),Z6506,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3388,Z7506,Z3388,Z3388⟩⟩,⟨⟨(R Z916 u86 86),(R Z4678 u120 120),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1837 4),Z5580,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u60 Z2668 60),Z6767,(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3637,(R (R Z7778 u46 46) u95 95),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R (R Z4759 u78 78) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),Z5693,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z6823,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3878,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1183,(R Z4892 u78 78),Z1183,Z1183⟩,⟨Z2052,Z5970,Z2052,Z2052⟩,⟨(R u57 Z2914 57),Z7053,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z452,Z4199,Z452,Z452⟩,⟨Z1394,(R Z5204 u120 120),Z1394,Z1394⟩,⟨Z2232,(R (R Z6290 u64 64) u128 128),Z2232,Z2232⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7342 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z735 79),Z4517,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1712,(R Z5386 u120 120),Z1712,Z1712⟩,⟨(R Z2501 u128 128),(R Z6642 u47 47),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3470,Z7586,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3759,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z4782 u78 78),Z1023,Z1023⟩,⟨Z1962,Z5736,Z1962,Z1962⟩,⟨(R u117 Z2744 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z3993 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5079 u86 86),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2082 u120 120),Z6038,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2935 121),(R (R Z7106 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4269,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R Z1472 u61 61),Z5256,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u60 Z2259 60),(R (R Z6346 u64 64) u128 128),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z7407 u46 46),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4594,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1773,Z5521,Z1773,Z1773⟩,⟨Z2581,(R Z6694 u46 46),Z2581,Z2581⟩,⟨Z3545,(R (R Z7677 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3803,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,(R Z4820 u78 78),Z1088,Z1088⟩,⟨Z1984,Z5802,Z1984,Z1984⟩,⟨(R u53 Z2761 53),Z6940,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4028 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,(R Z5129 u86 86),Z1302,Z1302⟩,⟨(R u106 Z2174 106),Z6132,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2953 57),(R (R Z7162 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4374,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1518,Z5296,Z1518,Z1518⟩,⟨(R u106 Z2386 106),Z6426,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3353,Z7474,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z854 65),Z4649,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,(R Z5555 u120 120),Z1815,Z1815⟩,⟨Z2647,Z6733,Z2647,Z2647⟩,⟨Z3595,(R (R Z7747 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3839,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1146,(R (R Z4855 u78 78) u120 120),Z1146,Z1146⟩,⟨Z2024,(R Z5848 u120 120),Z2024,Z2024⟩,⟨(R u53 Z2822 53),Z6999,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4134 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,(R Z5164 u86 86),Z1336,Z1336⟩,⟨Z2198,Z6210,Z2198,Z2198⟩,⟨(R u121 Z3037 121),(R (R Z7261 u46 46) u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4416,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 Z1649 96),Z5339,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2472,(R (R Z6530 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3415,Z7520,Z3415,Z3415⟩⟩,⟨⟨(R Z941 u27 27),Z4692,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1853 68),Z5654,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u60 Z2675 60),(R Z6775 u46 46),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3645,(R (R (R Z7790 u64 64) u95 95) u128 128),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,Z7803,(R u1 Z8 1)⟩,⟨(R u91 Z954 91),(R Z4713 u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1862 68),Z5662,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u60 Z2684 60),Z6787,(R u60 Z2684 60),(R u60 Z2684 60)⟩⟩,⟨⟨(R u1 Z180 1),Z3860,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1161,(R Z4871 u78 78),Z1161,Z1161⟩,⟨Z2029,(R Z5858 u120 120),Z2029,Z2029⟩,⟨(R u117 Z2847 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4166 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1370 91),(R Z5178 u86 86),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2215 u47 47),(R (R Z6230 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u60 Z3066 60),(R (R Z7286 u64 64) u128 128),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z657,Z4470,Z657,Z657⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5359 u120 120),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6556 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3424,Z7541,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R Z7840 u47 47),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R (R Z4766 u78 78) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1931,(R Z5704 u120 120),Z1931,Z1931⟩,⟨(R u53 Z2731 53),Z6837,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z248,Z3883,Z248,Z248⟩,⟨Z1198,(R (R Z4899 u78 78) u120 120),Z1198,Z1198⟩,⟨Z2058,Z5990,Z2058,Z2058⟩,⟨(R u57 Z2921 57),Z7066,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4220,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5226,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2237,Z6306,Z2237,Z2237⟩,⟨Z3204,(R Z7358 u46 46),Z3204,Z3204⟩⟩,⟨⟨(R u79 Z744 79),Z4529,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1738 u42 42),(R Z5399 u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2506 u128 128),(R Z6657 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3498,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,⟨(R u53 Z1041 53),(R Z4790 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1968,(R Z5743 u120 120),Z1968,Z1968⟩,⟨(R u117 Z2750 117),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4004 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5087 u86 86),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6077,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2940 121),Z7126,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4290,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1497 u95 95),Z5266,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u106 Z2272 106),Z6362,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3261 u95 95) u128 128),Z7442,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R Z784 u32 32),Z4602,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1789,Z5530,Z1789,Z1789⟩,⟨Z2608,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2608,Z2608⟩,⟨Z3568,(R (R Z7696 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3823,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1099,(R Z4840 u78 78),Z1099,Z1099⟩,⟨Z2007,Z5809,Z2007,Z2007⟩,⟨(R u117 Z2787 117),Z6965,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4041 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1311,(R Z5139 u86 86),Z1311,Z1311⟩,⟨(R u106 Z2180 106),Z6162,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4396,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1530 96),Z5306,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2433,Z6469,Z2433,Z2433⟩,⟨Z3373,(R Z7484 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z885,(R Z4658 u120 120),Z885,Z885⟩,⟨(R u4 Z1825 4),(R Z5568 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2660,Z6740,Z2660,Z2660⟩,⟨Z3610,(R (R Z7762 u64 64) u128 128),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3683,(R (R Z7811 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z966,Z4729,Z966,Z966⟩,⟨(R u53 Z1874 53),(R Z5676 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2714 u120 120) u124 124),(R (R Z6792 u64 64) u128 128),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3866,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1176 u95 95),(R Z4883 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2035,(R Z5865 u120 120),Z2035,Z2035⟩,⟨Z2878,(R (R Z7030 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4176 u86 86) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1381 91),(R (R Z5183 u86 86) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2222,Z6254,Z2222,Z2222⟩,⟨(R (R u60 Z3075 60) u64 64),Z7297,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z664,Z4490,Z664,Z664⟩,⟨(R u1 Z1672 1),Z5367,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,(R (R Z6568 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3430,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z4772 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1948 u46 46),Z5720,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2737 117),Z6846,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z254,Z3950,Z254,Z254⟩,⟨(R u96 Z1216 96),(R Z5064 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2067,Z6010,Z2067,Z2067⟩,⟨(R u57 Z2928 57),Z7076,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4238 u120 120),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1450,(R Z5231 u120 120),Z1450,Z1450⟩,⟨Z2241,Z6322,Z2241,Z2241⟩,⟨(R Z3208 u128 128),(R (R Z7387 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4545,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u106 Z1749 106),Z5406,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6670 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3527,Z7650,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3783,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4795 u78 78) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1972,(R Z5749 u120 120),Z1972,Z1972⟩,⟨(R u53 Z2754 53),Z6899,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z334,(R Z4016 u78 78),Z334,Z334⟩,⟨Z1288,(R Z5108 u86 86),Z1288,Z1288⟩,⟨(R u121 Z2125 121),(R (R Z6098 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),Z7135,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4298 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1505,Z5280,Z1505,Z1505⟩,⟨(R u45 Z2313 45),Z6382,(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3321,Z7451,Z3321,Z3321⟩⟩,⟨⟨(R u96 Z804 96),(R Z4607 u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1799,Z5537,Z1799,Z1799⟩,⟨Z2613,Z6713,Z2613,Z2613⟩,⟨Z3583,(R Z7728 u46 46),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3829,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,(R (R Z4845 u78 78) u120 120),Z1129,Z1129⟩,⟨Z2011,Z5816,Z2011,Z2011⟩,⟨(R u53 Z2809 53),Z6976,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4045 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1320,(R Z5146 u86 86),Z1320,Z1320⟩,⟨(R u106 Z2185 106),Z6174,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R (R Z7201 u64 64) u128 128),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z599,Z4404,Z599,Z599⟩,⟨Z1568,Z5328,Z1568,Z1568⟩,⟨(R u79 Z2437 79),(R (R Z6490 u64 64) u128 128),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3384,(R (R Z7500 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R Z913 u86 86),Z4670,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1833 4),Z5576,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2665,(R (R Z6747 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3632,(R Z7766 u47 47),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R (R Z7822 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R (R Z4754 u78 78) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 (R u45 Z1891 45) 53),(R Z5689 u120 120),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6803 u47 47),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3875,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1180 u95 95),(R Z4888 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2044,Z5958,Z2044,Z2044⟩,⟨(R Z2883 u64 64),Z7038,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z436,Z4192,Z436,Z436⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R Z5189 u86 86) u120 120),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2226,Z6274,Z2226,Z2226⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7306 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4499 u120 120),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1698 65),Z5372,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,(R (R Z6628 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3452,(R Z7575 u47 47),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3741,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4778 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1957,Z5732,Z1957,Z1957⟩,⟨(R u117 Z2741 117),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z3984 u78 78),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u57 Z1244 57),(R Z5072 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u120 120),(R (R Z6026 u64 64) u128 128),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2932 121),Z7084,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4251,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R Z1469 u61 61),Z5249,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2249,(R Z6338 u47 47),Z2249,Z2249⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7396 u47 47) u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z758,Z4550,Z758,Z758⟩,⟨Z1761,(R Z5413 u120 120),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6682,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3533,Z7662,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1079,(R Z4815 u78 78),Z1079,Z1079⟩,⟨Z1976,(R Z5798 u120 120),Z1976,Z1976⟩,⟨(R u53 Z2758 53),(R Z6928 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4025 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1296,(R Z5113 u86 86),Z1296,Z1296⟩,⟨(R u106 Z2167 106),Z6110,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R (R Z7151 u64 64) u128 128),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u4 Z566 4),Z4309,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1509,Z5292,Z1509,Z1509⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R Z6400 u64 64) u128 128),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3341,Z7463,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),Z4615,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z5552,Z1808,Z1808⟩,⟨Z2639,(R Z6727 u46 46),Z2639,Z2639⟩,⟨Z3591,(R (R Z7732 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3833,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,(R Z4852 u78 78),Z1135,Z1135⟩,⟨Z2020,Z5842,Z2020,Z2020⟩,⟨(R u53 Z2819 53),Z6990,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4122 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1331,(R Z5160 u86 86),Z1331,Z1331⟩,⟨Z2189,Z6186,Z2189,Z2189⟩,⟨(R u57 Z3011 57),(R Z7253 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u45 Z619 45),(R Z4408 u120 120),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨(R u96 Z1643 96),Z5334,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u79 Z2447 79),Z6510,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3390,Z7510,Z3390,Z3390⟩⟩,⟨⟨Z917,(R Z4680 u120 120),Z917,Z917⟩,⟨(R u4 Z1838 4),(R Z5582 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u60 Z2671 60),Z6769,(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3641,(R (R Z7783 u46 46) u95 95),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R (R Z7832 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R (R Z4761 u78 78) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),Z5697,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),(R Z6825 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z225,Z3879,Z225,Z225⟩,⟨Z1186,(R Z4893 u78 78),Z1186,Z1186⟩,⟨Z2053,Z5974,Z2053,Z2053⟩,⟨(R u57 Z2916 57),Z7056,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z461,Z4206,Z461,Z461⟩,⟨(R u60 Z1409 60),Z5206,(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2233,(R (R Z6292 u64 64) u128 128),Z2233,Z2233⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z7349 u46 46),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z736 79),Z4518,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1718,Z5388,Z1718,Z1718⟩,⟨Z2502,Z6646,Z2502,Z2502⟩,⟨Z3471,(R (R Z7596 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3760,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4783 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1963,Z5737,Z1963,Z1963⟩,⟨(R u117 Z2745 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z304,(R Z3994 u78 78),Z304,Z304⟩,⟨(R u121 Z1268 121),(R Z5081 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z6046,Z2083,Z2083⟩,⟨(R u121 Z2936 121),Z7112,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4270,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1473 u61 61),Z5257,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u60 Z2261 60),(R (R Z6348 u64 64) u128 128),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3254,(R Z7408 u47 47),Z3254,Z3254⟩⟩,⟨⟨(R Z780 u15 15),Z4595,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1777,Z5523,Z1777,Z1777⟩,⟨Z2582,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2582,Z2582⟩,⟨Z3546,(R (R Z7681 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3805,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1090,(R (R Z4822 u78 78) u120 120),Z1090,Z1090⟩,⟨(R Z1998 u47 47),(R Z5803 u120 120),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2762 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4030 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1305,(R Z5131 u86 86),Z1305,Z1305⟩,⟨(R u106 Z2175 106),Z6142,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2955 57),(R (R Z7166 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4376,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1519,Z5297,Z1519,Z1519⟩,⟨Z2388,Z6442,Z2388,Z2388⟩,⟨Z3355,(R Z7475 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z859,Z4650,Z859,Z859⟩,⟨Z1816,Z5557,Z1816,Z1816⟩,⟨Z2648,Z6734,Z2648,Z2648⟩,⟨Z3596,(R (R Z7753 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3840,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1151,(R Z4857 u78 78),Z1151,Z1151⟩,⟨Z2025,(R Z5849 u120 120),Z2025,Z2025⟩,⟨(R u117 Z2843 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4136 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,(R Z5172 u86 86),Z1337,Z1337⟩,⟨Z2204,Z6214,Z2204,Z2204⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4417,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5352,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6532 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3417,(R (R Z7530 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R Z942 u27 27),(R Z4694 u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1854 68),Z5656,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u60 Z2677 60),Z6777,(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3647,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34560 ok34560)
