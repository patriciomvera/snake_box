import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31643 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 140750240350270) (lf 90117)) (node (lf 7046832169) (lf 8486285987109820284958) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 126458199326806) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 7674674273965792755724) (lf 15906676909) (lf 15906676909))) (node (node (lf 1006739467) (lf 963865986829303854) (lf 1153022671488221232) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 98967589650476) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448521) (lf 9298122895628379537484) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 7305658328797149446158) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 117653516222471) (lf 140750643232836) (lf 12013723795)) (node (lf 1515577) (lf 138550143057966) (lf 1515577) (lf 1515577)) (node (lf 51132995575837) (lf 1135033558256975974) (lf 51132995575837) (lf 51132995575837)) (node (lf 3293449) (lf 1153018271562596372) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613777367054) (lf 983068) (lf 1153042465382170712) (lf 10551960982613777367054)) (node (lf 46734412128323) (lf 918833285667848244) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805324288167) (lf 1022435876628267088) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227973) (lf 972880883672088598) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204359) (lf 3383707) (lf 1044949473497514064) (lf 1204359)) (node (lf 3959808043) (lf 10604118046) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 17046683760) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 8560145011103226118156) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000834017446539126980612) (lf 13690830855) (lf 8560181059691454447664) (lf 81000834017446539126980612)) (node (lf 8781505959783715618958) (lf 7527109346167288709164) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327403610181) (lf 1144027563506171982) (lf 64327403610181) (lf 64327403610181)) (node (lf 13872496543863466033208) (lf 855787292823371790) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 47830836387863) (lf 1135024762902249558) (lf 140753059151976) (lf 47830836387863)) (node (lf 1414197357163462698) (lf 9371864819434403758126) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 14832836769) (lf 1022438071088152588) (lf 14832836769) (lf 14832836769)) (node (lf 3211543) (lf 1044938477575929876) (lf 3211543) (lf 3211543))) (node (node (lf 3422855203) (lf 963883575726948380) (lf 3422855203) (lf 3422855203)) (node (lf 1630279) (lf 1144013269855010868) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 6493893502061884063756) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244369) (lf 1153042460952985622) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1613957) (lf 10603446277) (lf 8117396144929766834212) (lf 1613957)) (node (lf 11068532859376786292772) (lf 927828390294700062) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854109071898083468) (lf 9371873833230728282170) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 140746884366348) (lf 974947) (lf 974947))) (node (node (lf 113811198713999) (lf 16912449541) (lf 1044938479991849016) (lf 113811198713999)) (node (lf 1466419) (lf 8486466138791496826924) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 1026938369496236116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153060609204256988) (lf 1153040261392826382) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 3825410069) (lf 1026907583170199580) (lf 8560226106682844512324) (lf 3825410069)) (node (lf 138551150149804) (lf 963865985822670894) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876195) (lf 1022438071759241238) (lf 1876195) (lf 1876195)) (node (lf 3227943) (lf 1153040261795479572) (lf 3227943) (lf 3227943))) (node (node (lf 99517413499043) (lf 1135024762163740700) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466154191170060422) (lf 117660227125306) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 6789077436038792790028) (lf 893027) (lf 893027)) (node (lf 3244383) (lf 140748629737510) (lf 3244383) (lf 3244383)))) (node (node (node (lf 79791760605869320014184452) (lf 11543814188) (lf 8560118003799113007142) (lf 79791760605869320014184452)) (node (lf 103915460010125) (lf 1035914783767707678) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532684431) (lf 1135009369001164858) (lf 131405532684431) (lf 131405532684431)) (node (lf 1108019663920054450) (lf 747685508603494414) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11879456911) (lf 927853682484691020) (lf 1153035866164822072) (lf 11879456911)) (node (lf 103916265447603) (lf 810743596075876398) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106603545) (lf 8486529212276024311894) (lf 48934106603545) (lf 48934106603545)) (node (lf 140754603131070) (lf 87970863104020) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 1302667) (lf 95665028186140) (lf 972886377472131142) (lf 1302667)) (node (lf 139650796044462) (lf 12080283700) (lf 139650796044462) (lf 139650796044462)) (node (lf 134706081079493) (lf 1022418281623388198) (lf 134706081079493) (lf 134706081079493)) (node (lf 3211577) (lf 87970997321750) (lf 3211577) (lf 3211577))) (node (node (lf 127005338443943) (lf 1144052852273938460) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270279) (lf 13825114190) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 1044923083876270092) (lf 1859787) (lf 1859787)) (node (lf 3309929) (lf 101165807943736) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 155655) (lf 3473785) (lf 990899680899203140) (lf 155655)) (node (lf 12416524455) (lf 98966650126366) (lf 12416524455) (lf 12416524455)) (node (lf 44535388921869) (lf 139652339056726) (lf 44535388921869) (lf 44535388921869)) (node (lf 1135037413527748780) (lf 8560117989505461846028) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11476770955) (lf 12080021509) (lf 936852088397889584) (lf 11476770955)) (node (lf 97318524510351) (lf 9371756731943835041836) (lf 97318524510351) (lf 97318524510351)) (node (lf 941365585509941392) (lf 9298185946023162839116) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800679) (lf 7674638246268285353998) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 8926396500) (lf 140750777450566) (lf 1220629)) (node (lf 11511308765289616048152) (lf 7896044228741662457902) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 2072797) (lf 138546787582064) (lf 2072797) (lf 2072797)) (node (lf 3260685) (lf 7674674278363839266836) (lf 3260685) (lf 3260685))) (node (node (lf 105014166282391) (lf 102260219002908) (lf 1153049062720471132) (lf 105014166282391)) (node (lf 55531042086981) (lf 918833287546896436) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394310) (lf 1022438076188426328) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260743) (lf 140750106050582) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 3506559) (lf 120957017243740) (lf 1597579)) (node (lf 11745468587) (lf 7527109338470707314718) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 7600977394952135344186) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718383) (lf 8560172032700990390284) (lf 17114718383) (lf 17114718383))) (node (node (lf 918813498284261508) (lf 15301640197) (lf 1153040263674527792) (lf 918813498284261508)) (node (lf 62125695688749) (lf 8486421102795223040044) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400632852) (lf 9298122896727891165262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007675) (lf 8117423154432903200782) (lf 1007675) (lf 1007675))) (node (node (lf 10256777031044749778950) (lf 125352379449349) (lf 1153035866567475262) (lf 10256777031044749778950)) (node (lf 12685107371) (lf 927837188266770478) (lf 12685107371) (lf 12685107371)) (node (lf 17248755921) (lf 124805308334094) (lf 17248755921) (lf 17248755921)) (node (lf 3326231) (lf 8117423157731438084116) (lf 3326231) (lf 3326231))) (node (node (lf 11476967587) (lf 113257751363612) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 9371909858729212428340) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738633) (lf 7674485122781442850828) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424597) (lf 792723705108496420) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 86870478979102) (lf 8117423166527531106340) (lf 581639)) (node (lf 97318390292645) (lf 86868935475230) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784583) (lf 102262635135034) (lf 52232238784583) (lf 52232238784583)) (node (lf 679987) (lf 6493920524759159963662) (lf 679987) (lf 679987))) (node (node (lf 7600842263877932630150) (lf 17046741118) (lf 1153025970560024632) (lf 7600842263877932630150)) (node (lf 12550840499) (lf 1026915280557473836) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 1135024762163740756) (lf 119311441649815) (lf 119311441649815)) (node (lf 1139544861982818492) (lf 140747018584078) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10805780631) (lf 11543085084) (lf 1153040265016705092) (lf 10805780631)) (node (lf 8523341883) (lf 9298185929530488422446) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 124806382223408) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 140747421237268) (lf 3375405) (lf 3375405))) (node (node (lf 125905692598437) (lf 125352379449372) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528773) (lf 12483231802) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 7969669056758351577100) (lf 909387) (lf 909387)) (node (lf 3514795) (lf 891809493980594224) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 94566926385196) (lf 8117423167627042734118) (lf 1646727)) (node (lf 6936768500368374268044) (lf 1134993975838441502) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071971074416656526) (lf 8486430127586663841868) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8121131093) (lf 855771899660582926) (lf 8121131093) (lf 8121131093))) (node (node (lf 14026940557) (lf 1144026464598868044) (lf 990893079400251448) (lf 14026940557)) (node (lf 101716973625493) (lf 810743597954924590) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691760790363645214744) (lf 1144031961552912470) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249059068) (lf 6789140490831622602772) (lf 17249059068) (lf 17249059068))) (node (node (lf 102265185779850) (lf 918833285130780700) (lf 1153049061244076102) (lf 102265185779850)) (node (lf 175926021652528) (lf 12080513076) (lf 175926021652528) (lf 175926021652528)) (node (lf 9003074085041039229092) (lf 1022435874480783408) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391803) (lf 747680007824130070) (lf 3391803) (lf 3391803))) (node (node (lf 1035920284480454790) (lf 774706002963824670) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 13825343566) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 6789194529629104635916) (lf 1941613) (lf 1941613)) (node (lf 3457387) (lf 107764757299268) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3375485) (lf 936857584882286662) (lf 286731)) (node (lf 15637749925) (lf 8486313008707584557086) (lf 15637749925) (lf 15637749925)) (node (lf 51132458639373) (lf 138553766936676) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 972880883000999948) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 918833288956182580) (lf 7969849220534656024624) (lf 13624270987)) (node (lf 105015240155279) (lf 11543412780) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 9371981929517390020684) (lf 14430134467) (lf 14430134467)) (node (lf 17114783959) (lf 1153018271159943182) (lf 17114783959) (lf 17114783959))) (node (node (lf 83418980732527781374738436) (lf 8053751815) (lf 990910677894529112) (lf 83418980732527781374738436)) (node (lf 101716906541208) (lf 9297996778346138517550) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232641437727) (lf 1022395190134030348) (lf 52232641437727) (lf 52232641437727)) (node (lf 3244303) (lf 8560117993903508357140) (lf 3244303) (lf 3244303))) (node (node (lf 12819095695) (lf 927853678659469340) (lf 12819095695) (lf 12819095695)) (node (lf 97926681115943860034904068) (lf 8486430114392524308532) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870067985174806694) (lf 124809334472796) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440973) (lf 8117459187627968741398) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7158066364012550996100) (lf 1105948) (lf 17181179998) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 9297996769550045495326) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 918836586618650682) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992464) (lf 8560226075896518934540) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 43432789811215) (lf 15435874311) (lf 140749300285488) (lf 43432789811215)) (node (lf 7583703057) (lf 9371864818334892130348) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 1035941172046774350) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756252) (lf 7969885230639977381902) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 7895918115861830975622) (lf 138546787581957) (lf 990896377935134782) (lf 7895918115861830975622)) (node (lf 103916399665325) (lf 963865983540953134) (lf 103916399665325) (lf 103916399665325)) (node (lf 140752254075088) (lf 140752723230734) (lf 140752254075088) (lf 140752254075088)) (node (lf 3359007) (lf 8117450179329202356244) (lf 3359007) (lf 3359007))) (node (node (lf 1351717) (lf 7516880924) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 9298194940028278063156) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807456308923179341512744) (lf 6493920523659648335884) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359063) (lf 90170691665956) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1630343) (lf 86869471903749) (lf 1153042461892509732) (lf 1630343)) (node (lf 95119232770189) (lf 8486466131094915432478) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 963872582892437562) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007251) (lf 7674512145478718750734) (lf 2007251) (lf 2007251))) (node (node (lf 1140973581) (lf 927843786880041018) (lf 1153029269094957112) (lf 1140973581)) (node (lf 837768498751226002) (lf 94566053969964) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270019068102) (lf 1144039658134208596) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14093884496544902398014) (lf 7010438369321756573716) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416393365) (lf 1026915279751708700) (lf 140750642462788) (lf 12416393365)) (node (lf 69823216705583) (lf 95665565597742) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598382910851810972958756) (lf 124807858618438) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3522861) (lf 828750302433181718) (lf 3522861) (lf 3522861))) (node (node (lf 8412490009117514285188) (lf 126451891093532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416069) (lf 13690896460) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 828750301762093068) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457381) (lf 96767761432624) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646725) (lf 11677319173) (lf 1153040263003439142) (lf 1646725)) (node (lf 8707709974640019669132) (lf 7527055302971760164908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 963882476215369804) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566517) (lf 972865489972428814) (lf 8389566517) (lf 8389566517))) (node (node (lf 7674638256168252850316) (lf 113258624057422) (lf 1153049060304551992) (lf 7674638256168252850316)) (node (lf 134702859460757) (lf 112161863598126) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564384921) (lf 1035953266137808996) (lf 14564384921) (lf 14564384921)) (node (lf 3449251) (lf 6494001592850987663380) (lf 3449251) (lf 3449251))) (node (node (lf 1279072873654419468) (lf 12482723868) (lf 1153040265822011472) (lf 1279072873654419468)) (node (lf 4765294659) (lf 7527109350565335220276) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 17181409379) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 7305739397988488773654) (lf 3522875) (lf 3522875))) (node (node (lf 2751782949) (lf 774706004842872862) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 14362001492) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 7674638245168773726220) (lf 7584194605) (lf 7584194605)) (node (lf 3441009) (lf 12617777246) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 140750777221190) (lf 77978150488493595035746308)) (node (lf 8560118009301034123428) (lf 10603888670) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114947084) (lf 138553901154406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927727) (lf 140750105968652) (lf 7449927727) (lf 7449927727))) (node (node (lf 42333143965709) (lf 98964099989509) (lf 7674728336952530599984) (lf 42333143965709)) (node (lf 7010555477762724118670) (lf 11543642156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972369477) (lf 1135019264605880396) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528440164409) (lf 8117396132835138928654) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 810731505810817156) (lf 1035945571099918422) (lf 1044956072446328924) (lf 810731505810817156)) (node (lf 34638576115755) (lf 7896125293534955274286) (lf 34638576115755) (lf 34638576115755)) (node (lf 1576312102153994270) (lf 1022413881831981068) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3277077) (lf 936852086518841364) (lf 3277077) (lf 3277077))) (node (node (lf 88521290481808) (lf 112158239719452) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412634141899923931268) (lf 963869282075836468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273498665) (lf 140753059471464) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457359) (lf 8117540252421261557782) (lf 3457359) (lf 3457359)))) (node (node (node (lf 565253) (lf 117653515763719) (lf 8560081973902582349860) (lf 565253)) (node (lf 1417261) (lf 918821192918990878) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 7896134307331279798330) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974965) (lf 1153040261258608652) (lf 974965) (lf 974965))) (node (node (lf 81605370651179753903570950) (lf 1106032) (lf 936852088934760504) (lf 81605370651179753903570950)) (node (lf 97318457409704) (lf 9371873825534146887724) (lf 97318457409704) (lf 97318457409704)) (node (lf 52232775720983) (lf 1135020364117442638) (lf 52232775720983) (lf 52232775720983)) (node (lf 141304224719037) (lf 8117504219226196017166) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1253401) (lf 918821190502694940) (lf 1153049060707205182) (lf 1253401)) (node (lf 103916332548268) (lf 95665565368366) (lf 103916332548268) (lf 103916332548268)) (node (lf 140751985574048) (lf 124805308399638) (lf 140751985574048) (lf 140751985574048)) (node (lf 3227941) (lf 8560226080294565445652) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414891845003001860) (lf 1026938369496236060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 9372080995515052818484) (lf 127008023044291) (lf 127008023044291)) (node (lf 1049465172316979368) (lf 7231790286609372577804) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3227993) (lf 103365234393126) (lf 3227993) (lf 3227993)))) (node (node (node (lf 204817) (lf 1144001175831429150) (lf 846773498109362214) (lf 204817)) (node (lf 130304007577765) (lf 8486529181489698734110) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858300559) (lf 1026922977138868282) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023603) (lf 6124994650483552600078) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 102263507779642) (lf 8560181064089500958776) (lf 5435957261)) (node (lf 31339638464533) (lf 98967723868206) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270018969750) (lf 139646433362004) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304358953151) (lf 855771900063236116) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14564139161) (lf 11677319196) (lf 936857580453101638) (lf 14564139161)) (node (lf 140200551866543) (lf 1144009971320422446) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307766132901) (lf 10738229342) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391797) (lf 891800697216483350) (lf 3391797) (lf 3391797))) (node (node (lf 56628003266595) (lf 138546787516444) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047094345) (lf 13691125836) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 891800696545394700) (lf 1941675) (lf 1941675)) (node (lf 3408231) (lf 855785095008075832) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1384601) (lf 927837185984806917) (lf 7010591507102250238000) (lf 1384601)) (node (lf 34637904994343) (lf 783720900679024684) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396576851988690042896) (lf 1135019264605585484) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980549861) (lf 140748226936846) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220755) (lf 1144027563506122757) (lf 104466221875262) (lf 1220755)) (node (lf 9002857885867424759956) (lf 125356003328046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728715) (lf 1135032458745348196) (lf 1728715) (lf 1728715)) (node (lf 3178761) (lf 846773496901402644) (lf 3178761) (lf 3178761))) (node (node (lf 52231030431767) (lf 14362001436) (lf 140751447769168) (lf 52231030431767)) (node (lf 13624729795) (lf 8412553066105004310580) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 1022435875957178438) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473729) (lf 8560117995003019984918) (lf 3473729) (lf 3473729))) (node (node (lf 3288670245) (lf 7600842271570151194654) (lf 3288670245) (lf 3288670245)) (node (lf 1679563) (lf 983124) (lf 1679563) (lf 1679563)) (node (lf 8389500973) (lf 1153018271025725452) (lf 8389500973) (lf 8389500973)) (node (lf 3391859) (lf 972881983854805054) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 891820489096872004) (lf 155653)) (node (lf 7046897705) (lf 783713204097630238) (lf 7046897705) (lf 7046897705)) (node (lf 1663171) (lf 14362214486) (lf 1663171) (lf 1663171)) (node (lf 16980484301) (lf 7969822179145682452492) (lf 16980484301) (lf 16980484301))) (node (node (lf 2885787659) (lf 95666572230702) (lf 855787295105073200) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 7527082324569524437036) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448465) (lf 9371909871923351961676) (lf 14027448465) (lf 14027448465)) (node (lf 8523817079) (lf 8117315068041846112270) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 117656804573268) (lf 972886383780364358) (lf 14161207443)) (node (lf 8120639541) (lf 139649654702126) (lf 8120639541) (lf 8120639541)) (node (lf 68725718556701) (lf 1135033558257041510) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326217) (lf 846777894947979284) (lf 3326217) (lf 3326217))) (node (node (lf 10805829783) (lf 16912449564) (lf 140751984640088) (lf 10805829783)) (node (lf 55530505150531) (lf 7896125296833490157620) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608413863) (lf 124808529166416) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260741) (lf 990895282181603350) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335431) (lf 3408255) (lf 140751448309840) (lf 1335431)) (node (lf 3959775267) (lf 10604183582) (lf 3959775267) (lf 3959775267)) (node (lf 112713566560397) (lf 16912449656) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 1153025967607234572) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552835723) (lf 13825531982) (lf 1153030368069730352) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 837764094328520748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 8412679181188222074958) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872496542763149099064) (lf 990895281644732430) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10256524826167014998022) (lf 1144031961552699397) (lf 1153029269497610302) (lf 10256524826167014998022)) (node (lf 11585104751532957909034) (lf 927837186387722286) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17248788689) (lf 124803965763596) (lf 17248788689) (lf 17248788689)) (node (lf 3227927) (lf 140750106034196) (lf 3227927) (lf 3227927))) (node (node (lf 2886000675) (lf 1026933971449659420) (lf 2886000675) (lf 2886000675)) (node (lf 47834058006599) (lf 8412679166894570913844) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642341) (lf 6789041407241773760524) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260753) (lf 1044917583902130198) (lf 3260753) (lf 3260753)))) (node (node (node (lf 122887) (lf 10604306462) (lf 8560118002699601379364) (lf 122887)) (node (lf 11068532859376786292748) (lf 927828392173748254) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695823) (lf 963872580610719802) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1153049057351761932) (lf 974931) (lf 974931))) (node (node (lf 113811198828687) (lf 16912523388) (lf 140750106329144) (lf 113811198828687)) (node (lf 3959857203) (lf 963864885774172204) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 1035945568885194836) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153060609204256956) (lf 990869989656068110) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 5972893717) (lf 1035914782559158300) (lf 1153035866970128452) (lf 5972893717)) (node (lf 1564735) (lf 9298122879135705120814) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 124804636852246) (lf 1892579) (lf 1892579)) (node (lf 3260711) (lf 990873288190951444) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565667) (lf 1144031961552699420) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489772093574) (lf 125356808634426) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893003) (lf 846759202713157644) (lf 893003) (lf 893003)) (node (lf 3277151) (lf 828759099197292592) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1187975) (lf 11543085063) (lf 1153022670817132582) (lf 1187975)) (node (lf 130304812884133) (lf 86869472575518) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071971074416656582) (lf 1135009369001230394) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007157) (lf 792721504877281294) (lf 2007157) (lf 2007157))) (node (node (lf 14026940559) (lf 963882479503720524) (lf 8117540271112959230008) (lf 14026940559)) (node (lf 103915996995749) (lf 7896017207143898185774) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426882073) (lf 1035945570093285462) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754603065534) (lf 1044923084413141012) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 1532063) (lf 95665565057052) (lf 990900775981645894) (lf 1532063)) (node (lf 139650796044446) (lf 117659824472116) (lf 139650796044446) (lf 139650796044446)) (node (lf 130307497435301) (lf 1022435873809694758) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277113) (lf 1044923084547358742) (lf 3277113) (lf 3277113))) (node (node (lf 127005338427555) (lf 6420241643651337650206) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 117661569302606) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 140748226920460) (lf 1859755) (lf 1859755)) (node (lf 3342697) (lf 1044936279357980728) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 286727) (lf 3506553) (lf 107762877710404) (lf 286727)) (node (lf 15637749927) (lf 6862999530218191224862) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140421) (lf 126459138850916) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 1153022669072302092) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 12080685108) (lf 972880885416919088) (lf 13624254603)) (node (lf 105015240155303) (lf 102266124582956) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 9371972922318135263308) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 8117360104038119899150) (lf 8523800663) (lf 8523800663))) (node (node (lf 46731190542357) (lf 7516880903) (lf 990906279848018000) (lf 46731190542357)) (node (lf 101716906541208) (lf 8412553062806469427246) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980353229) (lf 139646433427568) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 7969822183543728963604) (lf 3293453) (lf 3293453))) (node (node (lf 105014166282383) (lf 1026922976333217820) (lf 140753058463838) (lf 105014166282383)) (node (lf 97926090784102505085681668) (lf 918833288083767348) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394278) (lf 124809066037336) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342663) (lf 8117423158830949711894) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 3539327) (lf 1044956070567280732) (lf 1335443)) (node (lf 11611234467) (lf 837756397747126302) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 918836584202731578) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040714415) (lf 1153029266142167052) (lf 16040714415) (lf 16040714415))) (node (node (lf 918828891447050372) (lf 15301910628) (lf 990888681353740336) (lf 918828891447050372)) (node (lf 7583703087) (lf 918828889500385324) (lf 7583703087) (lf 7583703087)) (node (lf 102762974708232082422267924) (lf 9371909873022863589454) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2072701) (lf 1153025967741452302) (lf 2072701) (lf 2072701))) (node (node (lf 118208171548823) (lf 125352379449351) (lf 8117540274411494113342) (lf 118208171548823)) (node (lf 12819325107) (lf 927837188803641390) (lf 12819325107) (lf 12819325107)) (node (lf 14564335777) (lf 1022431474152505358) (lf 14564335777) (lf 14564335777)) (node (lf 3391773) (lf 855765299369590804) (lf 3391773) (lf 3391773))) (node (node (lf 12013838499) (lf 1135020364117164060) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 8486529193584326639668) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 5534689831825006821388) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473749) (lf 828752502127525924) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1171591) (lf 963857187447488517) (lf 1153029267752779812) (lf 1171591)) (node (lf 103915728511147) (lf 86869472346142) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535523106831) (lf 1144016568389894202) (lf 44535523106831) (lf 44535523106831)) (node (lf 111830139851395718072385586) (lf 6789068429939049660430) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7600842271574581174406) (lf 17046683655) (lf 7674728341350577111096) (lf 7600842271574581174406)) (node (lf 12148170915) (lf 9371972904725949218860) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 1144031961552699476) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089087) (lf 1153049057485979662) (lf 2089087) (lf 2089087))) (node (node (lf 12416393367) (lf 837764092583575580) (lf 990899676470018116) (lf 12416393367)) (node (lf 4228243487) (lf 9371972905825460846638) (lf 4228243487) (lf 4228243487)) (node (lf 57731139018789) (lf 124806919094328) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440941) (lf 1153049057888632852) (lf 3440941) (lf 3440941))) (node (node (lf 125906229469349) (lf 1135032458745249820) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416071) (lf 138550948364346) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 8117243009348296425484) (lf 909355) (lf 909355)) (node (lf 3375461) (lf 936845490254381104) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1187973) (lf 94567060602924) (lf 1153025969352065062) (lf 1187973)) (node (lf 8707709976289488486564) (lf 1144001175227400222) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074416623758) (lf 927853681478058060) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121131061) (lf 882793497424855054) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879587985) (lf 963883575726948357) (lf 8560280143281303289912) (lf 11879587985)) (node (lf 134702591025317) (lf 810743598491795502) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691900403601495359512) (lf 1135024762164019286) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162371) (lf 7010501419716539875348) (lf 3162371) (lf 3162371))) (node (node (lf 51129237020685) (lf 98961684070428) (lf 8117540284307098763344) (lf 51129237020685)) (node (lf 21475344440) (lf 12080578612) (lf 21475344440) (lf 21475344440)) (node (lf 8707908163813707907236) (lf 140752723509296) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3440955) (lf 8117360108436166410262) (lf 3440955) (lf 3440955))) (node (node (lf 1035923583082487942) (lf 7895981169550786134046) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564335817) (lf 13825409102) (lf 14564335817) (lf 14564335817)) (node (lf 7584194661) (lf 846773496364531724) (lf 7584194661) (lf 7584194661)) (node (lf 3285391) (lf 114361827065936) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3391869) (lf 990900780410830918) (lf 548875)) (node (lf 12416589993) (lf 102265185058846) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947140) (lf 139653278580836) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210991) (lf 990895281510514700) (lf 7584210991) (lf 7584210991))) (node (node (lf 1400971) (lf 98961684070407) (lf 8117423173124600873008) (lf 1400971)) (node (lf 131403519221903) (lf 117659287601196) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 112158240014412) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 846777894545326094) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840614172431630340) (lf 9060679764) (lf 118759873036376) (lf 83418980840614172431630340)) (node (lf 12416516248) (lf 9371783754641110941742) (lf 12416516248) (lf 12416516248)) (node (lf 69825364418591) (lf 1022398488668962828) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260687) (lf 1153022669609173012) (lf 3260687) (lf 3260687))) (node (node (lf 855771900802154638) (lf 112155823800348) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 125907840311491) (lf 927840487338524724) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 140752723869788) (lf 1908841) (lf 1908841)) (node (lf 3457357) (lf 891795195900248086) (lf 3457357) (lf 3457357)))) (node (node (node (lf 106501) (lf 102263507337244) (lf 140753058922600) (lf 106501)) (node (lf 12550791339) (lf 7896125284738862252062) (lf 12550791339) (lf 12550791339)) (node (lf 130305886822541) (lf 9298077849736501100602) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992432) (lf 1153035863212032012) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 43432789794827) (lf 917509) (lf 1153049059767681072) (lf 43432789794827)) (node (lf 91882494582086001678942224) (lf 927836086876094508) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106587207) (lf 9298194954321929224270) (lf 48934106587207) (lf 48934106587207)) (node (lf 1711436586065690716) (lf 8117459183229922230286) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 963853893275631750) (lf 139646433427461) (lf 8560280146579838173246) (lf 963853893275631750)) (node (lf 139100906021045) (lf 1026916379263664174) (lf 139100906021045) (lf 139100906021045)) (node (lf 120960776274080) (lf 124805308383252) (lf 120960776274080) (lf 120960776274080)) (node (lf 3490079) (lf 8560172037099036901396) (lf 3490079) (lf 3490079))) (node (node (lf 55528894341157) (lf 8053751836) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 9371981916323250487348) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487591464) (lf 6789068428839538032652) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424599) (lf 1044925284241702948) (lf 3424599) (lf 3424599)))) (node (node (node (lf 204807) (lf 86870479274014) (lf 140748494979108) (lf 204807)) (node (lf 103915460059277) (lf 963857189192777758) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364581849158054887438) (lf 9298122885732774887482) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007219) (lf 8117234003248553295886) (lf 2007219) (lf 2007219))) (node (node (lf 3288473615) (lf 102263507550266) (lf 7674737348549831868472) (lf 3288473615)) (node (lf 1482805) (lf 1135001672419770412) (lf 1482805) (lf 1482805)) (node (lf 972895731106496662) (lf 126451354222676) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14093884496544365527102) (lf 792721505279934484) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563877013) (lf 94565516541980) (lf 1153049061109858372) (lf 14563877013)) (node (lf 69823216705567) (lf 1135002771931398190) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076771388835266596) (lf 124808529707088) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457327) (lf 103364831658006) (lf 3457327) (lf 3457327))) (node (node (lf 8412526037914533249156) (lf 1135033558256893980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 117661435084876) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 103364831576076) (lf 1958125) (lf 1958125)) (node (lf 3506533) (lf 1044931881311469616) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1253521) (lf 11678031918) (lf 140748629196838) (lf 1253521)) (node (lf 8707709976289488437388) (lf 7600842279266732589100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523155985) (lf 1026932871938080844) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852564565) (lf 990879888481943566) (lf 7852564565) (lf 7852564565))) (node (node (lf 1204243) (lf 113258758275150) (lf 882809993186279486) (lf 1204243)) (node (lf 134702322458773) (lf 113261375242286) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311374549144) (lf 1035953266674679908) (lf 119311374549144) (lf 119311374549144)) (node (lf 3514795) (lf 7010510426915794632724) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 13690830876) (lf 990906273539784784) (lf 1302559)) (node (lf 13356277955) (lf 7600896326860307644468) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 17181728956) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 7969822184643240591382) (lf 3350935) (lf 3350935))) (node (node (lf 3288670247) (lf 774706005379743774) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 15301640276) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 7969786150348663422988) (lf 8389501029) (lf 8389501029)) (node (lf 3457393) (lf 127555966599272) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 972891879459455056) (lf 1138821)) (node (lf 1400875) (lf 117658348077086) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 139653412798566) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735119) (lf 7674701295563557027852) (lf 8523735119) (lf 8523735119))) (node (node (lf 42334217805837) (lf 98964099989511) (lf 8117450194722365145136) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 11543707692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369429) (lf 1144026463994839116) (lf 48933972369429) (lf 48933972369429)) (node (lf 66527500640313) (lf 828740403070435342) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 98966046916740) (lf 117656804786262) (lf 140752253845596) (lf 98966046916740)) (node (lf 11585104751532957909034) (lf 918829989012013102) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913288357382309134366) (lf 1022425976460066828) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3293461) (lf 972880883537870868) (lf 3293461) (lf 3293461))) (node (node (lf 1335331) (lf 1135019264605519900) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 1026919677798547508) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642343) (lf 140753058619496) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490127) (lf 8560262110191096102934) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1155205) (lf 126450682527751) (lf 1153018272636338212) (lf 1155205)) (node (lf 24741897609229) (lf 918821193455861790) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 8412643141396086767674) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 990868890144440332) (lf 958563) (lf 958563))) (node (node (lf 81605370723237347941498886) (lf 983045) (lf 972880885953790008) (lf 81605370723237347941498886)) (node (lf 97318457409680) (lf 94565516869676) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106488855) (lf 1135020364117508174) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224653501) (lf 1153035863346249742) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1677910037) (lf 927828389891653660) (lf 8560181070686570725444) (lf 1677910037)) (node (lf 138551150198964) (lf 1144009971320127534) (lf 138551150198964) (lf 138551150198964)) (node (lf 1153042465383121056) (lf 1022425977131155478) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3309861) (lf 1153035863748902932) (lf 3309861) (lf 3309861))) (node (node (lf 95119098552483) (lf 1035945568885194780) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023109831) (lf 112162668904506) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108541313192) (lf 7969660049559096819724) (lf 128108541313192) (lf 128108541313192)) (node (lf 3277145) (lf 855775199403425830) (lf 3277145) (lf 3277145)))) (node (node (node (lf 598033) (lf 783720902222528556) (lf 8117360117232259432486) (lf 598033)) (node (lf 103915728511117) (lf 1026907583976079390) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967751) (lf 1026922977675739194) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859795) (lf 7305586271203111387150) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 102262634921989) (lf 8117504242315940200504) (lf 5436219409)) (node (lf 11363716797751741530148) (lf 6862999539014284247086) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108003719927611542) (lf 138546787582036) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358887615) (lf 891800697082265620) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7969822190145161576596) (lf 918829986595848220) (lf 8560226107782356140102) (lf 7969822190145161576596)) (node (lf 140200551866527) (lf 102266661453876) (lf 140200551866527) (lf 140200551866527)) (node (lf 134705812644037) (lf 15235022942) (lf 134705812644037) (lf 134705812644037)) (node (lf 3424565) (lf 936836693490270230) (lf 3424565) (lf 3424565))) (node (node (lf 10846892702916925472774) (lf 139646433361948) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047159881) (lf 13691191372) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 936836692819181580) (lf 1958115) (lf 1958115)) (node (lf 3424615) (lf 936849888300892216) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646745) (lf 927837189810274350) (lf 7969822198936891752496) (lf 1646745)) (node (lf 26941189316623) (lf 783720901215895596) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716465226540187664) (lf 1144026463994544204) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980549813) (lf 8117306060842591354894) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013707411) (lf 1144027563506122759) (lf 140750240579646) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 126455514972206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14765670602) (lf 1144039658134306916) (lf 14765670602) (lf 14765670602)) (node (lf 3211529) (lf 7010555462912068419604) (lf 3211529) (lf 3211529))) (node (node (lf 52231030431759) (lf 15301640220) (lf 1153049061915164752) (lf 52231030431759)) (node (lf 14161600707) (lf 8486340042399976734772) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 124807858077766) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522881) (lf 1153022669743390742) (lf 3522881) (lf 3522881))) (node (node (lf 3825541157) (lf 783713202218582046) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 16912449620) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 846777894411108364) (lf 7315497005) (lf 7315497005)) (node (lf 3424627) (lf 990896382364319806) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 936856485370658884) (lf 548869)) (node (lf 11342766245) (lf 783713204634501150) (lf 11342766245) (lf 11342766245)) (node (lf 1663115) (lf 14362280022) (lf 1663115) (lf 1663115)) (node (lf 16980484269) (lf 8117396131735627300876) (lf 16980484269) (lf 16980484269))) (node (node (lf 9597722763) (lf 1135002771930857477) (lf 882808892869345328) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 810742496564248620) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432137) (lf 8486529206778466173004) (lf 14027432137) (lf 14027432137)) (node (lf 8121147495) (lf 1153012773601722382) (lf 8121147495) (lf 8121147495))) (node (node (lf 1466515) (lf 125351037140999) (lf 990900782289879110) (lf 1466515)) (node (lf 8120639529) (lf 7527109347266800336942) (lf 8120639529) (lf 8120639529)) (node (lf 68725718491165) (lf 1144040757646000230) (lf 68725718491165) (lf 68725718491165)) (node (lf 3195149) (lf 7010591491709087449108) (lf 3195149) (lf 3195149))) (node (node (lf 10805829775) (lf 17046683676) (lf 1153049062452035672) (lf 10805829775)) (node (lf 55531042021443) (lf 8412634130898297126964) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 1044959922079203408) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 103364160110614) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 3441023) (lf 118757993988184) (lf 1597575)) (node (lf 3959775243) (lf 138549069316126) (lf 3959775243) (lf 3959775243)) (node (lf 121509793849485) (lf 17046683768) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 7969876222341210996748) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552868493) (lf 1089620) (lf 8117504237917893689392) (lf 112711552868493)) (node (lf 1450033) (lf 837764096207568940) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 8486466157483194499150) (lf 51132995510293) (lf 51132995510293)) (node (lf 1024123) (lf 1044938477173276686) (lf 1024123) (lf 1024123))) (node (node (lf 84023517438318590189256710) (lf 1144031961552699399) (lf 1153030369009254462) (lf 84023517438318590189256710)) (node (lf 12819341499) (lf 7896134300734210031662) (lf 12819341499) (lf 12819341499)) (node (lf 14832771233) (lf 1044959917515800588) (lf 14832771233) (lf 14832771233)) (node (lf 3277079) (lf 7674701299961603538964) (lf 3277079) (lf 3277079))) (node (node (lf 3422871587) (lf 1035941170838618140) (lf 3422871587) (lf 3422871587)) (node (lf 56630151028807) (lf 963869283820683316) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227529) (lf 846754804666581004) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342673) (lf 140747555454998) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 918821194462494750) (lf 1153022670682914852) (lf 188423)) (node (lf 11068532857727317475340) (lf 1026907583170641950) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523139655) (lf 1026922976333430842) (lf 44535523139655) (lf 44535523139655)) (node (lf 974899) (lf 720657313769357326) (lf 974899) (lf 974899))) (node (node (lf 6420178585566483398790) (lf 16912449543) (lf 7969849224932702535736) (lf 6420178585566483398790)) (node (lf 3959840803) (lf 9298122878036193493036) (lf 3959840803) (lf 3959840803)) (node (lf 119311441748167) (lf 117655261069396) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609204125884) (lf 8560280120191559106574) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 5973155865) (lf 86868935032860) (lf 8117540277710028996676) (lf 5973155865)) (node (lf 4228341807) (lf 9371909855430677545006) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 124805576917028) (lf 1859779) (lf 1859779)) (node (lf 3309863) (lf 8560280123490093989908) (lf 3309863) (lf 3309863))) (node (node (lf 125906229436579) (lf 1035953265466703900) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 126456320278586) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 7010438364923710062604) (lf 892971) (lf 892971)) (node (lf 3318163) (lf 103365905481776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1253511) (lf 918828890909671468) (lf 855787294433984550) (lf 1253511)) (node (lf 130303739076749) (lf 1134993975838375966) (lf 130303739076749) (lf 130303739076749)) (node (lf 936862535504150670) (lf 1144016568390189114) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389599349) (lf 828750301896310798) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715085) (lf 112158239719429) (lf 972878680890736696) (lf 10805715085)) (node (lf 103916265447589) (lf 8412526041208705155118) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426865737) (lf 9371981935014948159574) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204243271870) (lf 140748226986004) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1532051) (lf 1135002771930857500) (lf 1153042464174211142) (lf 1532051)) (node (lf 139650795946142) (lf 125356405981236) (lf 139650795946142) (lf 139650795946142)) (node (lf 134705543946405) (lf 1044959919260631078) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309881) (lf 140748227002390) (lf 3309881) (lf 3309881))) (node (node (lf 783718705347707014) (lf 6641602572536254922782) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399365) (lf 125358150811726) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 6789140486433576091660) (lf 1663147) (lf 1663147)) (node (lf 3359083) (lf 140749837697080) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548871) (lf 3187075) (lf 1044942876427747396) (lf 548871)) (node (lf 11879653541) (lf 7527082316872943042590) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 15301738596) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 855787292689154060) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171595) (lf 12080021511) (lf 990895283926433840) (lf 1171595)) (node (lf 97318524477583) (lf 112161729380396) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 1035940072535146572) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 792711606051405838) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801187861) (lf 9060614228) (lf 1044949475376562256) (lf 46732801187861)) (node (lf 12416614568) (lf 837765195719196718) (lf 12416614568) (lf 12416614568)) (node (lf 16980353229) (lf 1144052852273938544) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 8117396136133673811988) (lf 3162383) (lf 3162383))) (node (node (lf 10671546511) (lf 102262634922012) (lf 10671546511) (lf 10671546511)) (node (lf 97926681079912863791333380) (lf 9371864822732938641460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8781695141208057757862) (lf 1044959922616074328) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375437) (lf 1153025968278323222) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597587) (lf 8926461959) (lf 140752253616220) (lf 1597587)) (node (lf 12550774955) (lf 8412553054010376405022) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301325) (lf 8412634134196832010298) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856716849) (lf 1153030365653811212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 918828891648401540) (lf 15301640199) (lf 1153042462697816112) (lf 918828891648401540)) (node (lf 7583703085) (lf 918828890037256236) (lf 7583703085) (lf 7583703085)) (node (lf 102762974726246480931749908) (lf 9371972923417646891086) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14020088513050675347548) (lf 8117450176030667472910) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118208171532435) (lf 8053981189) (lf 8560262132181328658494) (lf 118208171532435)) (node (lf 12819325099) (lf 9298086850338686091310) (lf 12819325099) (lf 12819325099)) (node (lf 17248755873) (lf 1022435872199081998) (lf 17248755873) (lf 17248755873)) (node (lf 3490077) (lf 8560145015501272629268) (lf 3490077) (lf 3490077))) (node (node (lf 12013854883) (lf 117653516222492) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 1026919678603984948) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 720657313635139596) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490133) (lf 855774099891798052) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 963857190736281630) (lf 1153035864822644772) (lf 1237127)) (node (lf 97318390292621) (lf 1134993975838146590) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784527) (lf 8412679170193105797178) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023669) (lf 846758103335731214) (lf 2023669) (lf 2023669))) (node (node (lf 7600842271574514024582) (lf 17046757502) (lf 7969876246530466807864) (lf 7600842271574514024582)) (node (lf 12148170899) (lf 1035922479812231212) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 1035953265466703956) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544902529118) (lf 720658413683654676) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14563877015) (lf 918828887084204060) (lf 8560280149878373056580) (lf 14563877015)) (node (lf 8523341871) (lf 1035923579323858990) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280644) (lf 15235252384) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457325) (lf 738678309885607958) (lf 3457325) (lf 3457325))) (node (node (lf 125906229502117) (lf 1144039658134208540) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286983) (lf 139650460008506) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 1153003977374351372) (lf 811051) (lf 811051)) (node (lf 3391845) (lf 972874287273410608) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1253509) (lf 94566053412869) (lf 1153030367398641702) (lf 1253509)) (node (lf 8707655931444491223180) (lf 95669054717996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071970524325265550) (lf 9298086866831360507980) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566565) (lf 891800696679612430) (lf 8389566565) (lf 8389566565))) (node (node (lf 14027071633) (lf 963883575726948359) (lf 1153042463234687032) (lf 14027071633)) (node (lf 134702591025301) (lf 9297969756748374245422) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691900403601361141784) (lf 1144031961552978006) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3195139) (lf 7231862348601457147924) (lf 3195139) (lf 3195139))) (node (node (lf 156136825397268) (lf 1026919677798285340) (lf 972891875030270032) (lf 156136825397268)) (node (lf 21475344432) (lf 138550545711156) (lf 21475344432) (lf 21475344432)) (node (lf 9003056068993060733092) (lf 1044959920468590648) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473723) (lf 1153018271696814102) (lf 3473723) (lf 3473723))) (node (node (lf 1035923583015338118) (lf 8412490003615593103390) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077641) (lf 138552290541646) (lf 15638077641) (lf 15638077641)) (node (lf 8389533805) (lf 7010555458514021908492) (lf 8389533805) (lf 8389533805)) (node (lf 3375473) (lf 118759873577048) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 108862389338182) (lf 286739)) (node (lf 15637815465) (lf 112160789856286) (lf 15637815465) (lf 15637815465)) (node (lf 100344237589254090412032012) (lf 15435956326) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735143) (lf 103363489021964) (lf 8523735143) (lf 8523735143))) (node (node (lf 1663115) (lf 1026919680013271092) (lf 8560145030894435418160) (lf 1663115)) (node (lf 105015105904783) (lf 125355869110316) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728707) (lf 1135019264605814860) (lf 1728707) (lf 1728707)) (node (lf 139654554501334) (lf 7305739393590442262542) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 810731505810817156) (lf 139647037456468) (lf 140751985410136) (lf 810731505810817156)) (node (lf 101716906541208) (lf 7600977388355065577518) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364353055) (lf 1022399588180606988) (lf 69825364353055) (lf 69825364353055)) (node (lf 3178773) (lf 855787293226024980) (lf 3178773) (lf 3178773))) (node (node (lf 10805829785) (lf 1026932871938015260) (lf 10805829785) (lf 10805829785)) (node (lf 125907840344261) (lf 9298086853637220974644) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243941) (lf 17181728862) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490125) (lf 8117504223624242528278) (lf 3490125) (lf 3490125)))) (node (node (node (lf 172037) (lf 113254932381703) (lf 8560036937906308562980) (lf 172037)) (node (lf 12550758563) (lf 8412634118803669221406) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629901) (lf 9371864826031473524794) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510795824) (lf 8117540246923703418892) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 43433863667727) (lf 1089648) (lf 855787295641944120) (lf 43433863667727)) (node (lf 97318524526761) (lf 7896134299634698403884) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775721031) (lf 9371981930616901648462) (lf 52232775721031) (lf 52232775721031)) (node (lf 14020088513050675347548) (lf 891790797853736974) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 963857191877664902) (lf 139647037456504) (lf 1153042463637340222) (lf 963857191877664902)) (node (lf 139100906021037) (lf 1035923578652622894) (lf 139100906021037) (lf 139100906021037)) (node (lf 140752254075040) (lf 828743701940862996) (lf 140752254075040) (lf 140752254075040)) (node (lf 3178789) (lf 1153029266679037972) (lf 3178789) (lf 3178789))) (node (node (lf 88253503491431971867082756) (lf 138546787287068) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 1144013269855240244) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108541542600) (lf 846758103201513484) (lf 128108541542600) (lf 128108541542600)) (node (lf 3178841) (lf 140748495519780) (lf 3178841) (lf 3178841)))) (node (node (node (lf 598023) (lf 1134993976576671774) (lf 1153049058962374692) (lf 598023)) (node (lf 103915728511141) (lf 963857189729648670) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465358) (lf 9371909862027747311674) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023651) (lf 1153002877996924942) (lf 2023651) (lf 2023651))) (node (node (lf 5435957263) (lf 102263641767994) (lf 7969885253729721565240) (lf 5435957263)) (node (lf 31339638579237) (lf 1144008871808729132) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108004270019068054) (lf 126451891093588) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 115457101795695841518534718) (lf 828750302298963988) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12416458905) (lf 94566053412892) (lf 7969930297422576746566) (lf 12416458905)) (node (lf 69823216607263) (lf 1144009971320356910) (lf 69823216607263) (lf 69823216607263)) (node (lf 134706081112293) (lf 124809066578008) (lf 134706081112293) (lf 134706081112293)) (node (lf 3309873) (lf 855771900197453846) (lf 3309873) (lf 3309873))) (node (node (lf 8412526040113757855876) (lf 1144040757645852700) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047028805) (lf 125358016593996) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 855771899526365196) (lf 1941731) (lf 1941731)) (node (lf 3539301) (lf 140749300826160) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1384593) (lf 11677319175) (lf 1153049059096592422) (lf 1384593)) (node (lf 1433647) (lf 783720898799976492) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 112157702914124) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852564533) (lf 87970460450830) (lf 7852564533) (lf 7852564533))) (node (node (lf 1543675923) (lf 113257751363589) (lf 936853188714823742) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 11677630510) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 9298194966416557129828) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 1153012774004375572) (lf 3547567) (lf 3547567))) (node (node (lf 34636696838159) (lf 13825064988) (lf 8560280156475442823248) (lf 34636696838159)) (node (lf 13624713411) (lf 837768492375031860) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 140752723673156) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375425) (lf 8117396137233185439766) (lf 3375425) (lf 3375425))) (node (node (lf 3825541159) (lf 95668115193886) (lf 3825541159) (lf 3825541159)) (node (lf 13893214411) (lf 15435874388) (lf 13893214411) (lf 13893214411)) (node (lf 7315693645) (lf 8117360102938608271372) (lf 7315693645) (lf 7315693645)) (node (lf 3482023) (lf 17181409440) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 990906277968969808) (lf 1204357)) (node (lf 3154485291) (lf 125354929586206) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114897932) (lf 983152) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735087) (lf 7969849200743446724620) (lf 8523735087) (lf 8523735087))) (node (node (lf 80999653353768227677749252) (lf 12483338298) (lf 1153029268558086192) (lf 80999653353768227677749252)) (node (lf 8781442908838841073806) (lf 138550008840236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51133264076869) (lf 963883575726997582) (lf 51133264076869) (lf 51133264076869)) (node (lf 13872496543863466164312) (lf 8560117990604973473806) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 98966248267908) (lf 117655797940229) (lf 127555966140510) (lf 98966248267908)) (node (lf 1414197357364863026) (lf 918829989548884014) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 14832836817) (lf 1022431474018287628) (lf 14832836817) (lf 14832836817)) (node (lf 3326229) (lf 990895282047385620) (lf 3326229) (lf 3326229))) (node (node (lf 2617548835) (lf 1144026463994478620) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 1035926877187506228) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243913) (lf 720654015100207116) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178833) (lf 1153040261929697302) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1220741) (lf 8053293061) (lf 846777896021721124) (lf 1220741)) (node (lf 26941055082509) (lf 9298077834343338311710) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 927843785336537146) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958547) (lf 8560280119092047478796) (lf 958547) (lf 958547))) (node (node (lf 81605370723245044590043142) (lf 1089656) (lf 990895284463304760) (lf 81605370723245044590043142)) (node (lf 97318457376912) (lf 94566053740588) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232641372183) (lf 1144027563506466894) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304224522429) (lf 8117540248023215046670) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3825410071) (lf 86867055984668) (lf 7969930296323065118788) (lf 3825410071)) (node (lf 138551150198956) (lf 8486466139891008454702) (lf 138551150198956) (lf 138551150198956)) (node (lf 827491) (lf 1022431474689376278) (lf 827491) (lf 827491)) (node (lf 3326245) (lf 8117540251321749930004) (lf 3326245) (lf 3326245))) (node (node (lf 99517145063587) (lf 117655261069340) (lf 99517145063587) (lf 99517145063587)) (node (lf 7896134315035445444742) (lf 113262180548666) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108407095464) (lf 1153002877862707212) (lf 128108407095464) (lf 128108407095464)) (node (lf 3342681) (lf 936839992696242214) (lf 3342681) (lf 3342681)))) (node (node (node (lf 598041) (lf 810742499852582956) (lf 8560081975002093977638) (lf 598041)) (node (lf 130304812916909) (lf 1026907584512950302) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858267791) (lf 9371972912422530613306) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859763) (lf 8117243010447808053262) (lf 1859763) (lf 1859763))) (node (node (lf 9731956877) (lf 102263642062906) (lf 936849883871707192) (lf 9731956877)) (node (lf 11363716797751741530132) (lf 7527082325669036064814) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1777753) (lf 139646433427540) (lf 1777753) (lf 1777753)) (node (lf 140754603131118) (lf 936836693356052500) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 1302675) (lf 95663149137948) (lf 1153035867104346182) (lf 1302675)) (node (lf 140200551768223) (lf 112162266251316) (lf 140200551768223) (lf 140200551768223)) (node (lf 134705812644005) (lf 127558583844968) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473717) (lf 972865490509299734) (lf 3473717) (lf 3473717))) (node (node (lf 96218610196643) (lf 138546787581980) (lf 96218610196643) (lf 96218610196643)) (node (lf 13490512069) (lf 138552156323916) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 990879888347725836) (lf 1958091) (lf 1958091)) (node (lf 3457383) (lf 972878685319921720) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1646761) (lf 95666437783598) (lf 8117396151526836600880) (lf 1646761)) (node (lf 34637904994319) (lf 9297942734051098345516) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396716465226405969936) (lf 8486466156383682871372) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16443547829) (lf 1153011674090078222) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161191059) (lf 1144027564110495822) (lf 972885284268736580) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 11677859886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810525) (lf 1135032458745413732) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 7969786154746709934100) (lf 3227913) (lf 3227913))) (node (node (lf 1288063580368977934) (lf 15435874332) (lf 990910671586295896) (lf 1288063580368977934)) (node (lf 8338874188302428700867) (lf 837768494790950964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 1044959921408114758) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 855787293360242710) (lf 3547567) (lf 3547567))) (node (node (lf 7046766629) (lf 7895990176750040891422) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 17046683732) (lf 13893198019) (lf 13893198019)) (node (lf 16980484325) (lf 7010591487311040937996) (lf 16980484325) (lf 16980484325)) (node (lf 3539315) (lf 104464342827070) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 972885282389688388) (lf 90119)) (node (lf 11879653543) (lf 9297942726354516951070) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 138552827412566) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 828739303558807564) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155211) (lf 1135002771930857479) (lf 891816092124102704) (lf 1155211)) (node (lf 105015240155307) (lf 8412526040109193527340) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432081) (lf 1026932873280389196) (lf 14027432081) (lf 14027432081)) (node (lf 8121147479) (lf 846773496498749454) (lf 8121147479) (lf 8121147479))) (node (node (lf 1728659) (lf 7516880901) (lf 108864268386374) (lf 1728659)) (node (lf 8120639513) (lf 837765193840148526) (lf 8120639513) (lf 8120639513)) (node (lf 1810637) (lf 9372081023002843512934) (lf 1810637) (lf 1810637)) (node (lf 3244301) (lf 7231952420594004721684) (lf 3244301) (lf 3244301))) (node (node (lf 12819112095) (lf 918836583665713180) (lf 140752253075548) (lf 12819112095)) (node (lf 55531042054213) (lf 8486421107193269551156) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805189808295) (lf 140752723771472) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227975) (lf 1044938477710147606) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 3473791) (lf 140751985180760) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 139648580960286) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510062301381) (lf 139654889193596) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718415) (lf 8117450174931155845132) (lf 17114718415) (lf 17114718415))) (node (node (lf 774698310208405636) (lf 688135) (lf 1153035865627951152) (lf 774698310208405636)) (node (lf 3288719405) (lf 837764096744439852) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632900) (lf 963883578008715342) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1040507) (lf 140750105985038) (lf 1040507) (lf 1040507))) (node (node (lf 10256777027746147745798) (lf 1144031962157006934) (lf 8117504245614475083838) (lf 10256777027746147745798)) (node (lf 12685107379) (lf 8486430111093989425198) (lf 12685107379) (lf 12685107379)) (node (lf 17248788641) (lf 140752723214348) (lf 17248788641) (lf 17248788641)) (node (lf 3293463) (lf 7969849205141493235732) (lf 3293463) (lf 3293463))) (node (node (lf 11208532131) (lf 113257214492700) (lf 11208532131) (lf 11208532131)) (node (lf 47834057990211) (lf 963869284357554228) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129454227497) (lf 7010402336126691033100) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375445) (lf 1153049058022850582) (lf 3375445) (lf 3375445)))) (node (node (node (lf 319495) (lf 927828393717252126) (lf 140750106165284) (lf 319495)) (node (lf 11068532859376786243596) (lf 1035914782559600670) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535523139599) (lf 102262098264122) (lf 44535523139599) (lf 44535523139599)) (node (lf 811059) (lf 6124985643284297842702) (lf 811059) (lf 811059))) (node (node (lf 7600770206283894702214) (lf 16912539772) (lf 8117423177522647384120) (lf 7600770206283894702214)) (node (lf 3959840787) (lf 9371909854331165917228) (lf 3959840787) (lf 3959840787)) (node (lf 135804250415303) (lf 117655797940308) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060608667254972) (lf 1153042460416114702) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 10268893333) (lf 86869471903772) (lf 8560262135479863541828) (lf 10268893333)) (node (lf 4228341791) (lf 1026916380069101614) (lf 4228341791) (lf 4228341791)) (node (lf 1859747) (lf 124805711134758) (lf 1859747) (lf 1859747)) (node (lf 3244331) (lf 1153042460818767892) (lf 3244331) (lf 3244331))) (node (node (lf 99517413531813) (lf 125351842578460) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 12483166266) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 7305586270103599759372) (lf 909411) (lf 909411)) (node (lf 3342687) (lf 855780696961564720) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1384583) (lf 1026915281966759980) (lf 140750106181670) (lf 1384583)) (node (lf 130304812884109) (lf 1144001175227334686) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781587041621250719886) (lf 7896134317226884448332) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121131109) (lf 103364831592462) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456909) (lf 112159112495180) (lf 1153040264211398712) (lf 11879456909)) (node (lf 103916265447573) (lf 8486313017503677579310) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426865689) (lf 1135024762163953750) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249067261) (lf 6493992585651732906004) (lf 17249067261) (lf 17249067261))) (node (node (lf 1532043) (lf 12080021532) (lf 140750776680518) (lf 1532043)) (node (lf 4228325425) (lf 126455917625396) (lf 4228325425) (lf 4228325425)) (node (lf 9003074085041039229124) (lf 140752723427366) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359035) (lf 7305658333195195957270) (lf 3359035) (lf 3359035))) (node (node (lf 8486285992611741450374) (lf 94568603549726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 126457662455886) (lf 14564270277) (lf 14564270277)) (node (lf 1071986468854513834) (lf 7010510422517748121612) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3391851) (lf 104466222415934) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 140750643003460) (lf 155659)) (node (lf 12416524453) (lf 810734799982854174) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140365) (lf 15301804132) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523751535) (lf 936852085981970444) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476787339) (lf 837768495663366196) (lf 140750106263600) (lf 11476787339)) (node (lf 131403519221927) (lf 113261241024556) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761491) (lf 9298194953222417596492) (lf 1761491) (lf 1761491)) (node (lf 17114783975) (lf 8560081961807954444302) (lf 17114783975) (lf 17114783975))) (node (node (lf 83417800140907063963435012) (lf 8053751813) (lf 140751448539216) (lf 83417800140907063963435012)) (node (lf 12416614552) (lf 837765196256067630) (lf 12416614552) (lf 12416614552)) (node (lf 69825364418639) (lf 1144052852273938552) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211535) (lf 828743701605318676) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 1144016568389681180) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115941660810297348) (lf 927840484922605620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076843046387410583718) (lf 140752723837016) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391821) (lf 7674737329858134196246) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597603) (lf 1089564) (lf 127554087092318) (lf 1597603)) (node (lf 11611234443) (lf 837756400163045406) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 918836586081779770) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454063665) (lf 8117504218126684389388) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 15435874309) (lf 1044931877553291312) (lf 1171471)) (node (lf 7583703081) (lf 9298077842039919706156) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400518164) (lf 1035941171509903438) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1711436586065756268) (lf 1153029266276384782) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 711652314142883974) (lf 8053981191) (lf 1153040264614051902) (lf 711652314142883974)) (node (lf 855787295844221098) (lf 9371873826633658515502) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 17248690337) (lf 1044959917650018318) (lf 17248690337) (lf 17248690337)) (node (lf 3522845) (lf 1153025968144105492) (lf 3522845) (lf 3522845))) (node (node (lf 8338730055520019054755) (lf 125351037141020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 9371972909123995729972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 6051198665889813790732) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539285) (lf 936838893184614436) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1368199) (lf 1035914784774340638) (lf 1153040262869221412) (lf 1368199)) (node (lf 103915460059301) (lf 1144001175227105310) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232104501263) (lf 963872582355566650) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007267) (lf 7010429358823966933006) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 918836587625283642) (lf 8117450199120411656248) (lf 1187857)) (node (lf 12550824099) (lf 9371981911925203976236) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 125352379449428) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902529086) (lf 846759203250028564) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805780629) (lf 94563637493788) (lf 1153042464039993412) (lf 10805780629)) (node (lf 8523341855) (lf 9298194936729743179822) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076773038304280612) (lf 124807724400708) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506477) (lf 792721505414152214) (lf 3506477) (lf 3506477))) (node (node (lf 6641602578041397330052) (lf 126451354222620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028807) (lf 113263388508236) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 792721504743063564) (lf 614443) (lf 614443)) (node (lf 3424613) (lf 990888685782925360) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384581) (lf 810743599498428462) (lf 1153035864956862502) (lf 1384581)) (node (lf 8707709976289488486540) (lf 6862972516317008347180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 9371873843126332932172) (lf 1712209) (lf 1712209)) (node (lf 8389566549) (lf 936836692953399310) (lf 8389566549) (lf 8389566549))) (node (node (lf 14027202705) (lf 963883579015348302) (lf 140749837156408) (lf 14027202705)) (node (lf 103915996881045) (lf 102266258800686) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384969) (lf 9372081014206750490710) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 1153011674492731412) (lf 3416479) (lf 3416479))) (node (node (lf 156136825397260) (lf 1144013269854748700) (lf 8560262142076933308496) (lf 156136825397260)) (node (lf 21475295280) (lf 139650057355316) (lf 21475295280) (lf 21475295280)) (node (lf 9003074083391570215076) (lf 140752723574840) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506491) (lf 846777895082197014) (lf 3506491) (lf 3506491))) (node (node (lf 1384489) (lf 8486276979910565527582) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 139651802185806) (lf 15638143177) (lf 15638143177)) (node (lf 7584194637) (lf 7231916387398939181068) (lf 7584194637) (lf 7584194637)) (node (lf 3408241) (lf 120958896832604) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548883) (lf 3441021) (lf 1044943975939375174) (lf 548883)) (node (lf 15637881001) (lf 113260301500446) (lf 15637881001) (lf 15637881001)) (node (lf 100344827885064449117683724) (lf 15436021862) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927759) (lf 1044938477039058956) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 98964972896308) (lf 1153025970023153712) (lf 1155085)) (node (lf 105015105872015) (lf 126455380754476) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 1144026463994773580) (lf 1728659) (lf 1728659)) (node (lf 66528440295513) (lf 7674674275065304383502) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 83572884127876) (lf 1026938371845161046) (lf 120958896291932) (lf 83572884127876)) (node (lf 1531963) (lf 918829987132964910) (lf 1531963) (lf 1531963)) (node (lf 1576329145188270158) (lf 124805308317708) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3195157) (lf 882808890990297108) (lf 3195157) (lf 3195157))) (node (node (lf 10805829777) (lf 112157702848540) (lf 10805829777) (lf 10805829777)) (node (lf 918844288368394372) (lf 9371873829932193398836) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500755045) (lf 140753058463843) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408207) (lf 1153035863883120662) (lf 3408207) (lf 3408207)))) (node (node (node (lf 303109) (lf 8926167068) (lf 6789194542823244169252) (lf 303109)) (node (lf 12550758539) (lf 8486421095098641645598) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 927843783457488954) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312604388730732592) (lf 8560262104693537964044) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 81604190059559036492267526) (lf 917511) (lf 882808893406216248) (lf 81604190059559036492267526)) (node (lf 97318524526737) (lf 927836089292013612) (lf 97318524526737) (lf 97318524526737)) (node (lf 65427317923927) (lf 113257751642190) (lf 65427317923927) (lf 65427317923927)) (node (lf 1711436585663037532) (lf 1153030365788028942) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 963857191810515078) (lf 10603446300) (lf 140750239809598) (lf 963857191810515078)) (node (lf 139100905971885) (lf 95665028497454) (lf 139100905971885) (lf 139100905971885)) (node (lf 140752254009504) (lf 1022431474555158548) (lf 140752254009504) (lf 140752254009504)) (node (lf 3195173) (lf 8117504222524730900500) (lf 3195173) (lf 3195173))) (node (node (lf 88255274378863047984037892) (lf 139646433132572) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 1144013269855305780) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108541542568) (lf 7010429357724455305228) (lf 128108541542568) (lf 128108541542568)) (node (lf 3211609) (lf 792724804620124198) (lf 3211609) (lf 3211609)))) (node (node (node (lf 204805) (lf 1144001175697211422) (lf 6789194543922755797030) (lf 204805)) (node (lf 97318390243469) (lf 9298122870339612098590) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300615) (lf 8486529196882861523002) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023635) (lf 720658413281001486) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 1026922978548154426) (lf 891813887597920312) (lf 3288473613)) (node (lf 31339638579221) (lf 1144008871808794668) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076770979996205891734) (lf 1144040757645852756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304358953199) (lf 103364831641620) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14563942553) (lf 1144008871808172060) (lf 8117504250012521594950) (lf 14563942553)) (node (lf 105015911243935) (lf 1135002771931463726) (lf 105015911243935) (lf 105015911243935)) (node (lf 130307766132933) (lf 124809335013468) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375413) (lf 882793497961725974) (lf 3375413) (lf 3375413))) (node (node (lf 1368103) (lf 8053981212) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 126457528238156) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 882793497290637324) (lf 1941707) (lf 1941707)) (node (lf 3359079) (lf 103366442352696) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1646737) (lf 918829990555516974) (lf 846777896827027504) (lf 1646737)) (node (lf 26941189349415) (lf 7895990184446622285868) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418129) (lf 112158239785036) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852433461) (lf 1044923084010487822) (lf 7852433461) (lf 7852433461))) (node (node (lf 10134659219) (lf 1135020364855738446) (lf 972881985733853246) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 117659421818926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810635) (lf 9371981942711529554020) (lf 1810635) (lf 1810635)) (node (lf 3383707) (lf 6789194534027151147028) (lf 3383707) (lf 3383707))) (node (node (lf 52228882882575) (lf 688156) (lf 1153042464845299792) (lf 52228882882575)) (node (lf 14161584323) (lf 7896044232040197341236) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 1022431477910601798) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408193) (lf 828744801116946454) (lf 3408193) (lf 3408193))) (node (node (lf 7046766631) (lf 7527055295275178770462) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 917588) (lf 13758980291) (lf 13758980291)) (node (lf 8389501005) (lf 792710506539778060) (lf 8389501005) (lf 8389501005)) (node (lf 3359091) (lf 936853186835775550) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 114359947477072) (lf 1138823)) (node (lf 3959791659) (lf 126454441230366) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082885) (lf 16912449648) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449731119) (lf 855760901323079692) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000833945388945089052676) (lf 12483354682) (lf 891809489551409200) (lf 81000833945388945089052676)) (node (lf 8781505959783715651726) (lf 139649520484396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51133264076821) (lf 113257751412814) (lf 51133264076821) (lf 51133264076821)) (node (lf 13872496543863466164280) (lf 1153022669206519822) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237015) (lf 117656804851798) (lf 17181409374) (lf 1237015)) (node (lf 1414197357364863018) (lf 9298077843139431333934) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 17248788697) (lf 1022435872064864268) (lf 17248788697) (lf 17248788697)) (node (lf 3162391) (lf 103364025892884) (lf 3162391) (lf 3162391))) (node (node (lf 2885984291) (lf 113255335444508) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878649892996) (lf 98964100251700) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243881) (lf 6124958620587021942796) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211601) (lf 990874387702579222) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1351813) (lf 810734797835190277) (lf 7231952429390097743908) (lf 1351813)) (node (lf 11068262641749675245580) (lf 9371864810638310735902) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854107422429315212) (lf 927843785873408058) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958515) (lf 1153042460281896972) (lf 958515) (lf 958515))) (node (node (lf 96217938927759) (lf 983047) (lf 103366441812024) (lf 96217938927759)) (node (lf 97318323159184) (lf 1144008871808499756) (lf 97318323159184) (lf 97318323159184)) (node (lf 103367511432038939215151174) (lf 9372081009808703979598) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664527037) (lf 972855591146553358) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5972893719) (lf 963857187447488540) (lf 8117504248913009967172) (lf 5972893719)) (node (lf 1135011022429913260) (lf 963865985285799982) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 843875) (lf 1022435872735952918) (lf 843875) (lf 843875)) (node (lf 3162407) (lf 8560262109091584475156) (lf 3162407) (lf 3162407))) (node (node (lf 125905424130211) (lf 117655797940252) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486430125394151096454) (lf 12482936890) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 720658413146783756) (lf 909421) (lf 909421)) (node (lf 3162463) (lf 1044926383753330726) (lf 3162463) (lf 3162463)))) (node (node (node (lf 598057) (lf 11543085061) (lf 1153018272770555942) (lf 598057)) (node (lf 130304007577741) (lf 9298185920734395400222) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 102262635364410) (lf 113813078204559) (lf 113813078204559)) (node (lf 1728691) (lf 1153003977508569102) (lf 1728691) (lf 1728691))) (node (node (lf 10805715087) (lf 1135009369605242938) (lf 8560226100085774745656) (lf 10805715087)) (node (lf 11363716796102272647188) (lf 7600869301964008489006) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426882133) (lf 1144052852273938516) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153061708850118846) (lf 972865490375082004) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12550660235) (lf 1035923578652311580) (lf 8117540278809540624454) (lf 12550660235)) (node (lf 105015844126878) (lf 113261777895476) (lf 105015844126878) (lf 105015844126878)) (node (lf 128108474179749) (lf 17181728928) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522869) (lf 990879889018814486) (lf 3522869) (lf 3522869))) (node (node (lf 127004935774371) (lf 139646433427484) (lf 127004935774371) (lf 127004935774371)) (node (lf 14027399367) (lf 139651667968076) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 87970326233100) (lf 1958059) (lf 1958059)) (node (lf 3211625) (lf 990893083829436472) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7379454317793767374980) (lf 95666572001326) (lf 8560118009296671146032) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 9371729710346070769708) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448525) (lf 963882478497087564) (lf 14027448525) (lf 14027448525)) (node (lf 138554908639412) (lf 846767998940528654) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1237139) (lf 117653516222469) (lf 990899682778251332) (lf 1237139)) (node (lf 9002857885867424645268) (lf 11677925422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 68725718556749) (lf 1144039658134372452) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260681) (lf 792714904586289172) (lf 3260681) (lf 3260681))) (node (node (lf 1288081174635470862) (lf 917532) (lf 8560280160873489334360) (lf 1288081174635470862)) (node (lf 1613893) (lf 7600977391653600460852) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 140752723689542) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195205) (lf 891816090379272214) (lf 3195205) (lf 3195205))) (node (node (lf 3825606697) (lf 8412499010814847860766) (lf 3825606697) (lf 3825606697)) (node (lf 1695947) (lf 125358687682646) (lf 1695947) (lf 1695947)) (node (lf 15906676941) (lf 7231952416195958210572) (lf 15906676941) (lf 15906676941)) (node (lf 3252619) (lf 1044939577892864062) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p31643 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b8e9708c23183e42cc2cd8c18a5c3307c1558b0095a742cc854869b210129f656982ab055a29f2569cb53054e2b4a96fcb570556342296ec46b08d20de41e0479b8c2a15da379c6a70c36115436a86f30f351166071845925b5115e22b91bca5b7024406352bb8a2632a2835c05109a53fee755827b20d51006014840125753b666ea8ed902d63fea907c6a5241d48068c987ca8ecf1a9490046f78dee1d9a96cc66d0be648123a6c7f50e994b5e8238f2305b2430a96ad19506d51ac635286b0a33f08848cf52d38496179a900c6af0d9f480436747998fea1e62907d20f0ecd493e40e86f506d11f46352924f0d5d1316262866085b70b0c16d475d85b61f443fa875ca5a31d4c3b6474b8e96192a967d1bb0ee94b363fa87d0a59718542ba46fd8ffe1bf403052a988f64aa403052ad80c24ab40da52c98cda17cc29e82fb0362153c35792c78f9e201c40b52c58992064a961c7b50e3f203438f52c182aa4aca3fcc8150ff2192a38bc80f0e2d4afe07a8124a57b053409752bb878211b2958d2b1184d4ae61618b6c8ceb19d43fdc8070ff6192a3acc8150eb11ee63ff87b88e1b203438652b786922f2a382c80f0e094ad60ab92b381d601fa958c35116014abe076807ea55b473437d46ff80c21bfc3dd52a9a5521bf2955c7b925531ffc3d047398ffe1ce2953d19506d14a960ac807e898304f40a284c086f7123c1bd83bca547189c1ff92a18dca4a7e32b84fa8d6717e4359524b8c52492a911c68f0c421b7a3f2c21f044606d23d9c8070f6517462e8863124461f923b8c77d0ee1207e3fa87dc8d9f207c3b3831b8d4e1b3c322831aa53b175c27d529ba376204294cc1d7252f18cc152829aa52b01f415f52938d86194c1975291a466179a947c6890c2a1b32946c0e1018d4a2e1d48574a5131654319528784260c52942c09b0712106a941c2a706d94a061fa8436a4ff0fa403f527d8dfe01823b2c7c50ec949ee1ac86e2a4f3160c2dc46f78dee1d2293bc60f0d991fa63f485d0a4eb142436292738ca213ea938c6910db949be1d49166a4db1a9434586d0a4d7125401846ef8dde204a934c4710c69499e11985e6a4cb030c234526384660d64314832f24c3196437246d38d4e1b4a92fc61b0da549761b6925b902620543bb42bb81fe04da15cc2bb00ea0ae292cc6a50d65495e33792558bee1ab2929c7ed0c6913660ee82a289a7136432b84d2a4a310041fe80308d5b1a9c356924fa422493635386890c2a1b3a2bcc53f0af12e7e3378b9e8d6f19bc35b524b86b21b7a924c20b040a15a20f3c5430a8e079a923c6f70fca1742922c6b50ba2204441087e4a4871e543e4874ea48302540b28403006148fe1fd83f7006148f619a860504d548ee14582bca4730ab431952378b2a15da91ac7db104948ce2a28547006148c6345850f0d9948be40c87938fea1e4a916c50d0c061b1a915c5f108e20fcc04d8418a45318cc913c813102a1fba912d1930fd9488e41087eca443181c8f6521f88de11a290ec60f24371a9c36752198a8219e42fe8568a42f06b40f6521584660a7a909c5410c0247b2908d201103d483e37b88110d5d1f6e40387daa41b08741548280a417039c15e52098fae1bdc40892078bda481635286aea407176c2e992028d9b1a9c36652038cf215a2900c82110211d4e3fa8752a3ff079431281e8a3fb013c0f2862523951bfe3f586fe85ff0dcc1df428f809e15f414781e685eb00fc10281a703a503f617a865305fd03ee07e80fb0cc147ee164832ea3f347e47e182031fa547e60ff82011fc547762c183e323b916162a185850bcd47de0d381d0a3eb01441bc83f5077947c68f8900d07a24082801d00307960f248025003a0220f4480151f39aa20f2c6a951f187b20f5480251ef87ba0f7c21b51ed845a179a8f5c3f50bcd0006009800109460e2a8f4c013000212941c551e783e608047df51dd809e47728f2c04f041201fa8f1c35f0c520d8a08ac0f902a204528f0c2290c0e477e1fc85e6a3bb07a401783c0a3b705540cc51d980a20f8c03f51d7a06618bc81151d58a861a3c33051d384c2029a8e8c0a70152181c13551cf81ca0662053c03b014d47364078736a397081402781a703d14726027820703d5001e0098007000201841d586f90f0b20343c251c7836609128e2c5fd0cf21b0a8e1c3ed00fd1e463c886b510221bdc3b387f70636173432547918b821714325831b0e971fec403876a8de303dc08d42458a020e24339809b0a7a154c3e786f10e961e4412285cf08354706315846ca37f05740b08030a37b100c1df51bb90421d9a122c5fb048946e635383510c3a088436991a5063d46de16482fca36b15042b351b38bb21b228d8c7230ffe1c428d7c6a706a646b610f831e8ef720ac1b686f58dea1dea8d5c6b30b8a0c6a8d4c3930061469e24791a187fe13ea3b4c6a723421bdc408919d0ed21bbc41186d10da618e42df86aea33b0c7431f919ca34b208c8d1c8150ed146863538767103e0c7432286d0848b026c122519f85860c6a8cec31f0b8a1aba8cdc3e90b751f9e386880d0f390c3e2e88823102a1f9a186c30f00f20c328ccc66b06061a828cbc2a70c3a0d341b486cf232b1dd48c9c821103d1bce3798828a323026c0b7518f891e13ea8c6c379078916de0398079057d16d62da807d0b6d) (ReplayFast.packedGroup 6 0x307460a91ab2316165c60691ff182a30742cb8c0d241a472460a8eb520e619342b991b5232e459a90bc2210645483610a85baa3ff180415c51d18f6612fa75acc0315fa305451086dd0c4e0f0c5f483a9016a3ad48d6c0e1019546ae57e8a210fbb1f7461044658bba119208cc8b9023214242798530a33f16d4606859723154676877869b2305465e1b983c09043189c36e481584321bb2407c4df0d39203628486c0900f1a9496447918d4a1e42402c6a52355023e025808e8803007c20047ff807647423fec6a523391fde35391968feb1a3494542458bf609123cdc53f0f351fce354919e8fd7011495f47e98a7e4b2a3f2c21325811f8e01b87e48faf1aa48d646b38d4a1aca3e6c6132419136611884d880030f4c000431f8d520c7a2a6c53d0a99043e01a810e8aeb14fc2ba41b7806e06da0dcc037037106d601b81b4871b00e41c6438b80720e2a1c7c039071d028601980a0813b00cc04e409f8066027a093c045024d04960228124825301140944123808a048a089c035022502de02180b68177010c05d40b9808602e205ec0430179076e02381da872300e41c84111806a04421d6c04907590ebe02483ae875701241d546d18d4e1b422bbc53f0aed1cae40a872a8f1f20543c747c9902a1f32380c8210e011ec641087d68f4720843d8473190421cc23c1c7eb0f051d0e3f587428e131fac38447138fd61c4a3c4c7eb0f451e1e3f587888f031ffc3c047418ffe1d02391c7ff0e451df63ff87868ebf1df43af47518efa1d42397c77d0e5d1eb63e487ac8f2b1f243ca47338f921cca396c7c90e591f863fa87e88f9f1fd43f947c7900e20123adc8070eb51ea640387a88f8b201c3e747738ee61f1a3dfc7730fc51ef63b987bc8f4b1dcc3d2478b8ee61e2a3bfc7c50fc11d563e287548e8b1f143a2473b8f8a1cea00cc80f00311d1e407877e8433203410c473f901a1efa381c80d0e7d192e3fe864a8e031fdc32542278e8e089a030c70300c11bee38080608df31bec03046ed8df2018200cc6ed003147f61c485f50ce6106c04b82710362154a8fbc60d0a7e48da8eec6a724bd0c8e3548322863b1aa418e43218d520c8235ac6a50d691b5635386d48a9f14f42a745518a7a15422a9c53d0aa5471e2fd91c6a37b01448de445780a2115a8c6c04b25b541c602692bca0df012c946437b80a20dea836c62924f5413e0279216851f081c1474fb5840a47f26cbc04f23fd2b4e2a0924885ff014417f4813845a48f215dc04d05751bc630d92308dd708148fb4115807a0452357c20b23b9079602781e483d3013c0f441ed809e07b21e0c05107810f1602883c4877f01441df43bd80a20ef21e1c051078518b6028918c83d7013c0f541d1807e0742055c03b015502a601d80a8835f151c0d7437d8a8a0df208dc03d0235045e01e81168193012c06440cd809603322c8c5430b21163e01e86f0826301340984133809a04ca09bc04d026d04d602681348197012c06540c580960312063c04b018d02b601d80ac825f0134097411d807a04722b4c5410ad115b62a0856c8b1b150c2c7458b8a8616322c4c5430b1515be2a18588839f00fc0e741d5807e07520e9c03f03a50e660208398872f01041cb439d80820e721cdc04107350e7e020839e8ad715042b544598a8215ba0f3c04b08b1048602781e6823304d45108c1518062bf408c85d30bae18b460e86eb07862fa435783a900ea428c0f5812120d91bae60e8afd144204d496e8463078200a401780c503da037c7e081211fa918b631686af0bae174c2b3462d80ea18b42dd90b28acf4b742b384628c5b01d431641198232300c3758a211842144c57e87dd86aa0d9489b47378a0e13ea375cc03182a288431383c317d2144493741d98bee2f6208cc119182a300c57e8c1f116a04d460e81d90cca01d437585b50a821abc04792dc8dd71a3430c853f1b3242cc7d3808f1d9609ec83a857703da1f5c0178821078220048b484bb0d391abe57e8c03182a28841e18be9019602d41d48eb684331bac00c41198432300c45a8c1d03b213cc60a8597181a150445a86af0d3641c48e581ed2492413c015867d02322da416c8f408d5f439c26f8bf68433305457e81d70b2622d460e81d90fba165c10c8c0d03920a9c54c4567818a00a41e041d98b764b8c2b3807f03b230742dd87dc83b33074316813503d6288457e812120c61a6c2799070824330542cb8c0d0b42300c10080cf0ae609ec0ec86af15a61cdc0908f648e6f22dc45980610df6203c39b881295a7037c75b92dd0785204e45982a7060606d454c8b69039a3ed2357ce9f01be3f92316c1eb0b762bf483a827b1d96037c81945678c5a2bfc5118c17055642cc2ca8c0f0a8207ac82f857321460f0c1e0834b005e0ff41b990970bce159c2b5835f0cfa08b40e7462d83d618b43578ad302ae3f52357c07320de204c15d86ae9027166c3178afb1b0e09ec75d808f818a023c04885e68d5f01cc2f68d9709ba1abc57d827b25ce3b2a357c6650d4a1a1434e8803102a204c3574d9785564ba2316c62d0fbb13cc569462d8c5a166c3ee462d8c5a1f761558afa8c5b0aac342917b0c5a04d47d38d970cca2bdc97484dd0d3a20243fa87dd0aea12f48c552e9a5ca2bda837d0750c5e41ba973c08d01894b8e2dd92e2a5cb3e9c8c284b92315)) (q (ReplayFast.packedGroup 6 0x118a2d8c4c10ca2033499a8c2114421cdc5ec9231183e19e42848bf7181a13ec1c484030b6148c65fb86510e6e2f642fb866309fe1ad44089193183a4746341932c8983033499a8c2114424d0c2608c1f23fe14245ec86c10bae17f427d8c0d17ee12541c485b1873a4542260cbf7183a1994066933518421a0c51084c117d2188c9188c0309be12348c1931507fe076428e881723a2118a260c665266a3084341861b0d9a209c41288230f321ea43d987c70dde07648c384ff17b21cdc2478c03098216c239bc3f90e6d4d0e28a851317d248c46015341881a4cfe40d933d8e5a05ba99dc3bb08c548c63499230a6730d3c8ee52318a86123c1dd923109a14cde1bb8396a66b1a3c31086dca66717e49025331a4221b32997d1a50da14cb61a786d0a3a30e848e848b78efa1e82459c31d178d1f7e2c983a10add1dfe086816c8e8f02d475545b18dde199460685f326261ad2260c5490cca15c445988b709be123434e86a1097e0f3c2608203074e16c43ef877f0e8e1bec058932d17b20fcc2398454a65b1524203838d2626129a991c56f0b1a174c3128ad326460792995c5932653137434e5327a4224812992c7ad10354c8e0d38568a6430dcc1de523da40a4a6c18e51ff8a1a4baa249c6210d1e0f841f7856e8763082c2de430b82a20c2a066ca21019a01dc03d91ff09020ffc24983b11806144c610862708c60f8499043b180f60ec42778eb509a5124e8ff8bf707fe0334240807d182a124c6018c1d09be460c1f083ef22ce118c8c5862b0ae607ac83951ff819a01ec5108be9247a144428a8c031842123c277869123fd48f65f480cd00f630542498c030752459c1f083c507ba460c0169151022e2fdc8cfc4a31e91124e066807b182a48f424784ef184230748cf928f10461bbc9768c1f0cca076427d85310bae0f941ef83ed236a19342495321833214e298fc4df097d4c762fe86790d814c6e333854ca6331fd434e93178f622002988d027203212ec7b252fd8bfe0e548da52bd86020bda7cec5fd1f39492604680c4819b305451080cd0602307434292bd2492308428a851317d2300c24783ff234e4a3427e850717ee307c5ec897f0cd217dc0ec86ad102e206c1a983550f8e1cb45e38afd260e18ac606921323222a62924d2bd182a307434280cd060228849248c030a222fa441083ff0cae2fdc94684fb09be19a460f86a103b24b763778802a4934af406692f5183a3054510927123564b242e98be925fa2bf492480b5246e3aec76584490b2e3adc60682ff0ad6083c18952bd982a307434280cd0602467c95e923d18424a3c41288230f8e1bbc9768c1f0cca1a8426e9311091e076427d85350a620fe496e52bda57a0554818524587e6491298ad1872627140c4bf531190461bbc8d381d9261f19bc5fb530d81fe4c2e0a5812ea613120c29c523d8d224b2491e53078cce165c34f52f5842e16ea978c29f054208c40f442d784660cba066cc150a7e288406692f525e2300c346851318420ffc410862717ee307432686590cae1b8c26f848d0cd24a3427d8343183e13f428386a503b22f6440b88110f521f1c3fd91bb0952129c35082d702120e245b48c0d05f20bec19281cd178e4c163eb8a98a5e330548d58c1d25e23082981c509234d4c062cb92ff8bea159a960c1cd05ed0336066807914424bf496084f1183a16ec8ced19d23154bf65f480730a2214546018c21091e13c4348927109aa17740a484fb0a72141c24452fb9f1a12ec89752f9840607d43cd52f78712453a00cc0190e1d4bd60668079183a16ec8c5919d02ae40c2979c12725df1c7c3764f9d8cf246d2066ca21019a3e7461092ef1806144c95e52ef819a3e746108c1514423074977851517d24bc68d384fd0a12141c5fb8c1f17b219a42fb834f0d594bbe60e8f9d1842305494788230dde467c9768c1f0cca123c0ec918709f60fe45ec850512fd076627e850703b21ad27ceca21259204d46018c1d257a14445f48bf709e6137c7ce8177204e3b040608198a5db19e42fe880ca5d7180c36052e9811a41ba973c08d018d4b8e07f8168a5bb03b424452db88fe0fd423152cb84160a6a964c62924e14b065f48c1518060f0c93752bf8c521b8a945c54d24ab129c3d687d28fbb17dc35a40cd982a288457e80cd0fba49245f4847f17b24a2c610851306aa300c8d384fd0a12307c60e866524a94a2e41091ab183a195c60183ff09f62fdc279852509be409a92fc2212515492651085110a2a300c61092710d22177492447dd95fa288492f87dd2579467e60e919f18294af66018c1d17ee13cc26f9182a51b0ffc28484faa5171ad493dd29b063d497e0668afd14422fa405a8ec924af038c0655249891e13ec28e91fe8fbb1f748d5c62724e104662ee86dc819b305457e86190a7e288408c91ab0d221b7437085dd0c4e2fa405a848f09f6141c27e850917ee2f6460e8c1f0cd217dc1f99245178e0c940b380cd1d4d49163528221248948f657e8a210dba189c5f480b51d9248de04680cca463123c33084db020a41c28d5c11915fa30545108c2106aa46ac28a8be907fe123c27d84fd0a12141c5fb8c1f24ae2f628ffc4d51d6b03fc097449389a61344249812e8acf0e242a6411982323ad460188b91442144c2888c2117d2189c96e83ff01c2159a75ac119241a) (ReplayFast.packedGroup 6 0x10a62ab8429073150662ec85e50879505e0aa80df24fd11ae33e845888cb119423547558c421b92159c6fb0eaa0acaa0ac34d068a2f32a09ca1507ea285a9c1c07927055046091801503b5503e15d8f64a81b0f8c1e1540b8c520d7437154098ba6177421e54078c0e4d9aa02d1bb28071dd41b554018c5e462a9ffc70303b54ff61f785baa7f7056418953f9891e1342838c0ff20e14fde07b8116a45317b491453f580fa0af29f9c5ed27e319c490253ef8bae179413553ed8c0a19ec364442f884210bc2f353eb83f600dc022813d24f94fa60a180f50976049a9f3c3f908794f967fe81771ea91cee0d581d283cb08140f2471b8abe16f2385c45d0785017602e805b00be06d439d871b0e164f8e087800f01394f8607c8116a7bf160c2dd5387a70e04429eec55f07354f6e04380a8a7b30ef49ebc3bf27ab1a4c26a53d3810202e404f870f8e0a1c3a9e8c6010bce09442b453cf86e60e5a9e6c08101754f2e04280dd018d0c6e8c991bb06354f263bb87752346464c18d53c78d5219043f0876d104e0c6a320c6410c8e4f1690d93c3a34a0c8a914d2290d694f0610781d0a4ff010493f53bfa4fa0184392878b024e005c1d553bd8f8e1a7a9ddc687180d20063808800a773034c7e54eed81aa398a6c6c035007200dc7764d639af2358c2b98d8ca76f01ec03e8312a74f01d49d353b5891e13529d9c14b062517e62fc93b18cde48129d7d3af176e19dc66e53af8cd219ac5d053ad8ee61ca29d5c689249a48d43f453a98cb2197c26a53a780e60c4a9d2c2210505465e1ee9196a74708ac2f353a18f8e20929cfc72f0f5d4e760a9811ca38f336464b8bb519f6471c56a539ba42249629ccd2110d614e5e07280aca72b052409a539381be032a9c8c7170e414e3e31185e6a71b043416e538b83fa49f29c4c6650d61154e2fa8552a70f1c2438c538585860c729c1c07305794e0608684aca6ff1a0c368428583ae0a129bec5f724b14dee04d841aa6f306c42a753778c461a4c1dd856ea6eb0fbc2de53738c8a1b529b8c66f0d614dbe33d86c2a6db1a143fd536b845209ba9b4c229053d4d9e11485e6a6cb17cc2fc8ac8a6c718a41ac86e48aa70e242a95361864e1982960c67d25814d7e35a92110da14d763498660a6b711fc1fa933b8c464cea9acc5ff26af19f48da4b4d8c3a2d329aac4df094d4d4e0a3812ea69307342b453398b26162298fc0b50c3e0a0a981c70110214a4637e8710a3bb17941374d59829a04d23afc75f0c95288610481ea82fb164c2b440cd944203340be8d590dce308428a851317d24c0c601514582ce059419692909ab325fc51080cd02fa2fdc60e86e718420d3c34186d1104a1f1c41191a3228a2f6428485011ab244c41b18333222d451628486690d06180c39b8651091e1b2460184df0d420c0c5b4833706664d22803c1550625356660e8b69061a0c0c874456785920be20ecc6910dc905f660f80cd14422fdc337817d0ca21cdc5ec85f709fe1ad4408919303b213ec1ff8be90ace3084459c5152671159e32881d909f6100c2ee8bf70e6e2f6427f866f0bee1ad440e86f510324b3432686e5183a0d0c5ec8bf706d60c0c5b4867d181a0e741c490090a9a14b434d914483b32fdc328873717b213fc33785f70d6a20448c9864d0a3e07642b38c210a2a144c5f48c0309a20eec60a834f2499159e28f852717ee194439b8bd909fe19bc2fb86b5103a1bd440c92cd0c9a30746ac836b06062da433e8c0d071215342c985970d3630548038621073a0dcc2b741d98a46194439b8bd909fe19bc2fb86b51022464c40b87b303b2308460e928f182a1a0c366860b0c362fa41ff846307420eec98f8c0283b3147c29386510e6e2f6427f866f0bee1ad440e86f510324b343268c1d1ab20dac81283030d362da433e8567181905f65fb8c1f144205f44598c2123ba145428981d8a3bb4c4c51088b318424774601866f069e1ac4908926ca3bb19bc45c88b5091e469c39b84fb17d22f642f0861b0bee13fc35a88112326477436683530d022f1c33082cf248122ce98988b29b2314bc2949024916730743378a210d62205c40887a90f8e46ec6c888b318061444246868709be2fa425486a107fe189c951810906020c0c27d834316d2197c32d82f905f60c945e387d7063e2a6410d935184c6179a459c48f0d2213ec6ac85dd0bc21b9433082c1065622ca6c8d0291b22033460e852d22fa137c601848f0d22198426a81050d33052409741d99806469c5f4417d983e2fdc33786a5019a13f429385230a0e076428f8bd912fe206440b8811103620742fb87930e621cb437a86e914421ea460e869926a22fa41ff862708d202bc0be8c03091a137c80d84a7081a05ba0bec48f0d2213546ac811f02f94d462888c03091e1a4426a811f1ab20dac1818b6907e605bc0be809b089a2a649a884129ab30d0c1a586e50c522bf234cd0251ab6356426f8c03091e1a4426a866105820404097814b028e3f84770869909361fea98fc48d263d4d461bf8389181a4d3e0e6934d8c0211629a5c5ff07354d265e391af15314d1e19986c8a68b18ac2f35343891a129a996c32506c54c56116832ea4630b2433045b18be619b435a44c1845a47ea066ca21019a4cd461084c10c9a19442d885150a262fa4601862307fe469c1dd84d10a3a))) (q (q (ReplayFast.packedGroup 6 0x534633d867903a5533e135827101ce02a2919c08d246553363178d52a99734cc0a18d54999b166c66654c9827603d409154c78b2a3232a62d27d0e320442a61c0dd010a0312a60c03f007609c2a5cc5e30cba15042a3864f04de09ac45b94b8a97f045c17c54bd87ce0e6aa5cc2f903a54fde2a085452971051e0a393f6a9770d7437242f386e20bca956c19d255910b621694b181d24f6a406c15127c11b0e302864f101a1b0c364852729614f8e37e86f90e0e1c5c9f154b988620e72660c4a31982331aa5bc01f00c602a293cc6550cb613442ed85e108c634cc6a98d511aaa524493c8d5aa96b084c18954b3810a0322a58c80d1a9952be3928124a95b01d40398314a95701ec03e8314a85f17aca175279889212d464e480d8c9e181493c880ca953053c08e54a7863a05b4396876e999f333c2ca8cd4a587049496184e885e712d417954a581f2046aa51c59b0b462712a50c3e5291d350e2a085471a85527e8dd8756998315042a18cc30b2e3302a4ec6550cb613526b7cd991b1e1a6c6b7549b939e165c4e354998a86151c0f454978a82150c2da549586062e12a49c21104d94a2e2fa8389251552466a784a31aa9523e2a085450735523613d82b2a693109c1f28398916f00f445b49d19392275c2ca89d0a59f208c959d1a3063949e635e889a9d83224c9264e7d82b201fc109820f04d9362e38186ec9a6305846984d43841e074a698c15d246524ae6bd8d8b0976350a482c19108d922de07c80872465226e2f0865b09f5224e41191a3270920b633c86c88dff4b3c1b644c98c1e1a0c90d43b38cfa4d221c7c3e31209014e02280531cbd0c4637f84e885e70f5c22483ab116e11e2175c5d30bb20a7a104c1ad05a1040630091b480ab0534264820880a704040248eb705d6132476083b305e639540298eaf06e61abc33e855b105a3b2a029c2f31caa012475b82eb09923b0425880471d0a128c0298893071e152417a8e7d05b20c4474f4053894612c4004805300aa0b4c089871d8e3a1ef427442f38766012475b82eb09923b0408080471d0a163c17982ed0cfa39f474f86af1d5e226c7658905841649e244dc69b0a9624aa357c37307350ece0248eb705d6132476084b1008e3a1403e83b307c60f7c1ee91cb03d23b2c7578e7d0056152c1c784a31caa507c29c438f801a014c02a84e9071e13363c187ba85d7011c74280491d6e1abc76584cd1d820bac03d807d07ba04cc75780f71caa128c488869b06263a7a175c4cd1d82012475b80471d0a1abc76582eb026605240a3814b1caa3a7c34d89110946127c7578ec706e60e5c213853885d7040401680f71caa20b433e839b1d5e128c48889050d36152c74f82eb1cf920b608080471d0a0c4474f869b1222226c25182d91d5e39f42b2839a899b012475b814d04130f842794101808e3a140248eb71a6204040a684c907c204cc01681030b0e0f020c4c3bd025f0ffc23441019cf2052476080471d0a012475b804d1a6204042c185871d96040c099812f076606247558209200e3a7c1b3869b1d2220b49594101808e3a140248eb71a625234016802b020207a4266807d078152360a480471d0a012475b8d31026604bc2668189035a3aac0f48209840e082474883671d3d133626684cf0cc1522e0d381cea0b309fc82c4235859e08d4197548988b208448da54398cce50e2a43ce751ec205d47fe548581be4922a41c5e5046a49ac27d545187125142a40c155062951fe10781d48feb14fc3fa547da666489c91c547b8d6a51e696e869ca8ef15d434e83a109ba1342a3acfcb1fee0d9c7ed5473874211bc23153198c2214fc2cd9318a8e3052c09a47b18f622042a37c8190f9e18c2993d32724350eee1dd869309a151b6300826ea8d74c9c36654698b461a728cfd151233e460aa33c8250f8e1a72a32c3ff08c5518e2ca860d247150dea1b869ca8c31a7498b8574a8bf486c2e5832289371d6c3e387fb05ba126c350545d8d3e516e3e387f0a8b30ab412042db86060b6aa2bc6930add48e62f89238a8ab06542788538a8a71a6c2535309832e4c22a28c54d08261e543e9544f84220752a26c3e9073d512e3078349278d51261d486f10a1e209c3cc8450a88f4b3c1b45445855a0da2a21c21f064550ce2c982a50c6550be30786830b4650bc90d528188fe4a0295ec40307311ff696c87fc90fb209c41292cd0f8e153c34f81b125791ff62f6860f10fa49642818b07240a18e41a4921b1046468c3fe4b33a866209a43ec5ed10fa496490285030c7219c457083310c1e29d4156887f02c627ea43fc34f0ef6486a43ec5ed287e13f42818505240a198c3388ae1166621fc43e8b1702ca059c2ff9441039a07148d49442a8830b24a20544387f2059c21f843701d2029aa20d1b705ee054408b543f8bda49623e4c7c90fdd4ef69de8824a87b168c2a7943ba86e1a7aa1cc5a30a9950de3e48802a6f34b349bc5435a326486aa19c7cf0c6550c62478660a69318049a4542fa44a18c2a16c0fb283d50ae1e083bd23ea4e3a081c10302021982a14c08501ba029c05493cb018a509e1fa862b280d5096312829aa847037c0c28198a837506c376542181ea044a220c4410bae10e2a0fc14f022d507630085688623052c1048310a3d70e6c1cb85ff23d5506e38f87030246076c0b982750189) (ReplayFast.packedGroup 6 0x1a0434895b8ab8b1a7cae1c30316d9570611686010eaa18a49b1864d2b7a0a6c8e595bf95a615a48cdd19b08b156f630082550ad21164addc3e9241956e63068c23153a301c334859b0be2137c319945ba8b61a72adbc31305f556d60e591cb053656ce15195b181c20afaad7cc1f18463064603916d8cd245b2ad6d45b247146a60e291a8ab571164a4481ceab531a0c3458cc6a4db0d3c289926ca4cb18ac9325571810e02aaa5fc50d2ae14f062d185eb259a1d343e794390486103431b53798b46199c2f58b3309920a94413937904d546de16494bf01f246dc9e082f8a97f0b24a2081d100f2083ca5f55a7977e0d245fe54338c4a0a6ca198588ab4b08cc8fd55a385562ccaad0c5a326a548f696c88112376464c33685f3247a0c7c32285cb2435567e2f9866d0a9d4d4e3099352ab3b1014018559b892a100c27d522187f24882accc03f00de00f4036831301f9565e0e081aeab2b196c2f355938bd6168c96687cf2872102c3185591845a09aaac7c5a32b1b4ef4264558b8cce19b466d5443a956085c2de4b338c1e17ac26485a316651bde2f5958b0dee510aac5c1b3043e5162abfc8110b9655faac4c3e307794a261559288aa63187428a80b52a621b52ac3c48f0e6d49d628486c70bae49d2a2ed45d0c655586013822b299d4a4e302822d2525520e9d084c8a8870b0ca214ccd8b463332187c6a7061d4efe1e693be899b0f4c266477d81b21df28f5c3dd23d508de11b9482a9731754a5c4005809200129e8c54127a1552603993e0aa8b0f5cab053438cde4d0aa24c5ed2a914d4e2f69544a2c31a0c8b040f781ee4d4a320c61b2891171e2e38640a55f0134957553b8a1654eaa87c20b2a1d53ae1ee94eaa9cb0354a7253d381a24f4aa0bc217282d4c1e342930684af039c12b4133829a04caab1c2112ac510a61f684288af70f8c2bd51b3866646ca38dc2110e35522e1f4948aab0b1a449b154398bd650e23fac6170fe94f3606893cca77303549dc4eed81b63bb297cc68925f14d962f693648f371a243cd47eb82761faa3f4c6890fd155be06e956ea9c70214a7140538086014a357c3dd0d5d52ce06e94b2ab070f9ca4747558d1e1d529a7c67d269d4c861ee932088af0f7c22b4fb5834e3ed217fc3dd05fd1bae01f86eaab0318ac06182a2861f14fc187924c8fe70aac3f9524f8556493c9f9554f859a553a16dc66b05b5501ea03842304d91c760a1871c8fe70d14a2387f2aaff46ec191536f866e4dba2dfc5bf0b8a4f12abec3f9231d4a9610992a4aaf718942c54257841a095c15f5579841a073a176c2150b7904ce265813282a305441765521872e54841cd557787ae036c376557581d202b2ab9c3eb09e555c630186c885db0bb407d556f810a4f2cab6c62b018955ae3159248a77f012425d93bf000a000c3928126a6af073c9ab81d0aad3004c05d55678bae11a2ab2c21327060c4aab1c55f03a555862268478aabf039c053555d81c24922aadc5df0bca11b2aacc2950bcd555e2e985df04d5555607180c8a38708548e15553812a024c2f3555182e605a22bdc57b08b60efaaa7c2cb006107960d381e4aa9b059401852af82924aba266c4cd07151b7e314835d0dbd023e14480e1011d4d0e27f9342aa970fcc2095549855a4cccaa3d2270c6955161558632aa870f7c1df55418c521b7432a85e68543053c0cc42998542177c14c553f8c260a0aa9ec53f0c1a491aa9dc3f90c0613eca9cc6510d9120b62fe882ca36747ec33d91b2a9df53bc21b5537892e13eaa9ac1c3035d10e621c843d0bfe1abaa98d53102fd54ce06f92e6aa631ccc414552f829e4f82a96c029005a05a2a95c0e5014f021c05353199c3e05ac795516d8d1a137c98c51618cca51aa75fcebf22da112c8b054ef8c0e029c220477da9de11243be5529a4fa1eec27551f588ca465ca7f91f50c4611a2a93c39729fe0dd423151eba6420dcc8f554e9877a53a41e05525881e05ac04fc081013d548e0688dea813f034404f55218bfe15a2a8fc2510bcd547603c80750331546e0ce81daaa3310bc054551787c201faa8ac3df08ba0ef2a89c17303315446203839684e70fb430085bc84d309a42ec8272aa170414a85550f8afa16eaa86c1852851133626684e8aa17041c330550987d20e6aa83c3e3078154160e7810103a5540e07280a8aa03039405354ff86e60f741cb54d78d22537a3bec7a10f3e1df438294d707960eaaa7ec21700fd53ee0c18134a9f3020406880b88263040c09854f787c20ef2a7ac0ff026553ce04280dd0151216610891d890af216442b807ea9e3189c37154d78026027a3ffc0870ffd0b4607c94d6835706ac16840fb81f6045aa77c3cb089211e2a76c411013d53ae1b99197077a53a631185888113022404585e6a917157c1cc53dd87d24f72102c2052915531601a94c4a9cf064492454e58102103405054e381ba029aa70c03b01ca01faa6fc6270dc91fce1a287f2a9bb199490254db8692087c18d53ed866e4fb29efc3770739241631389050dc50a4e22f84610bcd0a2614482930bcd091e03c807b27bd08fe11f85c5048d1c6e1f4871aa71700dc09f804507b64e2aa6cc143093e1c7638e8110a9af054c08b41b983e206740dc54d5a7220442002c78724fa00141d551c381de470aa69c03907a649f2176c2ed0229)) (q (ReplayFast.packedGroup 6 0x3c82a20d4ad23b53d5e396817085af0d2c1b64243813617ec12141bf86963bea055c2d7037e1b9c055944106b24b82735ce6b02ee3d5aa5ecf5d02ee39c2866ce671ea605dc7f84fef82d63fba77bd0cf093e129486647598cee1d62775ca650556281a4e9d16d13a502ae37380ab1dee0d642608dd5061a52947754f5f9ce63d7c0bb90289e0f3c1c24e8f0aa8873f847a881771cc947b67eb852d0a4e42ec24f90bc9def510436d80ab064a0cac77b9599288655949c193e101fa0be40e381c104b2193c15e91ed00c64902a3fcecd1dc205dc7224dbf9bbe36740bb8dbea8870c947aa4ef7a8820c941ad86e7061a375477b93832b923f5a77bd4a50dce37541868fc30a5a149c77b54418156130437394a5061a37547828983021a2db2775ceeb0a4e3f62260c331098149a63089268a1173f447a781771cc53eb62cd86329bab570c61140ab8dce02ac6ea926314f937560558dd506b23eb2837c47f08d13eb615c8f559f8a149c8468fc50a5a54bcae7908a9bab02ac93180ab0572420a562c67d235102ae3738341064a0ca4837851f0a4e1d54a20816302ce059428380ab288629f4314936305361a4409b91cb1ffa3fe47d68dd51eaa08f425c8ac4a8871b9c1a0832506523beca20c75505920ae42db862926c64f84326944099f3342467c85971a014a562d18d02a0df0ca419286e702c6059c951906f288629f43149363053e1a44973807700e6037c07184f30a6541be15c862926c641bc3488207252a574aa21c3251df55106a5a82fb2b6a577a5dac4230866179a0dfc1bf176a1ba2a1ed3832b912ed65da91b78a124fb2862c5eb287941ee38793cc9def41f483d849f1ded2ed628494a5066a1604186882d2b362ed2138d4cf010e09c2842c21505793c862f585a31e4250e25dacbb521793c863e48632837f06fc3744d0b87ea49921bac3750bcd33ee07380ac9597174c2ee8436848b0dd41ce41bf85ae06fc1228d0b0b6e2b2c164867b02ca510408b820d06260be25dacf03094a127c85b94bd21752b2e2c085b7250e058cae88fd692af180c94042458a12342c4ab867b236e52fc017802b073a51040d88a9f1596276c67d8245192d2b2e1568acb210a423408b849d02a6422a4abd4a512ae2b2c1568bb513b60c342c0810d1e052b2e8468ef9094a127c842908b15130f9cacd839a92af2b2c56a8a8915ae255c2d1810d06063c84a218f029a171af41998d0b064a16dc08e92870b023bae8638f05093e3f6429690c49a170c94a5295d92bc22ed44ed8cfb1a1604340d983031dd651fc78255e1855a3beaaeccacb15aa2a2456b89570b4604341818f2d28863c12569c6130c6506fe0df8ad30dd146a62ff91b5235215a2aeac1c50061573e24f8ef8ab9b0dd41cb435786ae569277dcfc70a4e54bc77d41bf837e0ccc37447a580c21e9423c529d8a02026c6fa41bf85ae058c0df8340a1ab15a42b683dd06e617fc1cb509180ee41e603d81989df7424c77d8fc7093e14b48484b558d0e137c35041bf864a06fa3acc10d05ba0dac3ac8776837f0c342c08b5504661af42fe8679037d2d561b282b920f229fe5aa8a7f15a91606ad68c2485af160416b86e72b9d0b5e2c08c270686435416b86530cbe142494e86c8ab8f01441dc8030a3ef01f427950d582c657522c0c58121aa5764ae38331045a058cae686290686308c60f8c110cd217ac2d187550dca3064340860d2b8a202440f87cf23ed4a668b68b2ca3ef4a648fb55dd81d2029aae3d5c72bb9577e375829b05460834ad855dd82c65732aecd0d5184d575e14d82990c564b9a850ce8f089e4282ae9d5d1057e03bc29955d18b6e57260758198a52b16dc94a84f2a75f085415f4b55855a0a9c5aa519b9fba0d9c7e650d58dce0ccc9d783350d7a1aec35c834302c657546108c25046656b4193816702ca232486a959b184a57541a1919b2b2a17841ff84f90cc241bc34a804f03c600c2acad59509f5466e60486872baa439631586252336306a86ac48f234e13ec2ee85e120de19840eb8693262e306a7b9d0e51ee612f486a529580ee4a52867d0e31e1a128c86745818b025722ad6c30316dd55e6026804b0325543ea7f91b507c652222c0c1630b01480e07782be94ff0aac53f519b8c1a166c26f916d0d3a56b455c45818b022b4e284882c8b031b9c2fe867906861af419983352baa08cc0dfc1bf0cae4a340b382572bb241bc03b807d0b020afc06392f084af195c2ee84fa837f08cc19a83330bfa19e42a081bf00ee01f4ae882bf004e0b3c33084f90bce18ac31280c705323ed48cd9202837f08cc19a83330bfa19e42a095d90c5618941938661092a574ca878ad3035e06fcabc829904ae0afc0779408aaf3538c97380e328112b4e2fe86791f6a2b4caeb550f8c4a17f433c85412b56543cabc80410532012caedc6612a16059c93555d98a82179c1ff83f9080a100c8378397040a1162837c29b20de0a8a2c0c2050b0215a2abcc6790bfa574490695792405575e2dd9202abab289c1a58b02aba70e5ca44d4890b7646d2a87c2052a1e480aae8d5ab00fa0fa40e78568ab935724ae7c1630dd2498cae655c986861ba40b195c92b82573298bc6850c1a166c2bb93170d3d57260b195c92b9b28941a58b00ab9717c412155c98dd2571e1a18a9d183e0ab43aa93631832) (ReplayFast.packedGroup 6 0x4d8caf086970d4613fc11685ed0cde2bec57c8621242608bc1ff8ad915e60b7423894068d2f1a049b186430cde164c34b84a706fe5704310858903ca57e2afdd5d90d3e164caf095c10c421a3c2c4856f26c60794a7f95f995f257de300856aab832bec60595c124c557d631481d8abe719bc35a933309fe2a82af8c4ff0a06261aaf7c5ed10061bbca6e55ed8eaa058c51b55c186b25702af5d5eb0a4e148c80f55eba2e614bc81455e994da2a5cacfc68f26c51c062ff91b483431a9429e959f0e0206840da4b7b98ae0ecc5bd55e7806a00e425642858c421a3c3aa858906860a12af0c2ab06d157662cd86850d3d5716a7f867d0ad90dd698b8bc315de1504af1934f0c0218a41148374ab872f141a18754918f070c1cd40ab8a7e231a04cc09901563092addc361212556e6238954aab5f542c0b455ad87fe4992ad5c34504420c7aacbc6850ae94ce618193388a371cfc28d545b838615aa055c0990156308222bc69308ad513e10b83b2a89b00bc1c995aa901f19a44075355a8b648e25aac66916a90e1e2469354870b17ac29e86a9259a1f84a1c8223044a0e1c1c28814a88f18443ab54078946552a9c6c62b07fe179a99cc2c327194c5e1c494388f5f0e6c22047518a02322a397c5a30ea111ae17d846b02121ebc397816ca60f061c0cc446b88d60bec1bf810909594ae63158462901f1a1c40750e59c02102c6ff47d580f601e42de47518be2153c3ea87c50ea21fc412090c18b9618ca69ad59b237d1d762f881b30b4643142a786450eb91d5e23886308e9f18442d185eb071211c4a1c86378f9218c2055c09901561d5c5e686e90c6e1af435d8985153e1d3c5ef88cd119219a41fc958718121a1c3fc8347068a289c581959b1a6205740b08031046243942f347f98fae0ab437f474f855a087c04d850104864cf43a74637953e0ab431b850d297e20b433d8c132b5a0c345b781b30b464304a27903c8c6f087c2848bdf0be220b460985a3071250e43ea87c50ea21fc4ae58637081e4464a2690fe8eef16dca5a475781321ba433487f90d524ae4ad6830d16de0b0c3bb86bd130a043416e8757260e561c39b8c09294a122c3438d350e014c1e5b78985021a2f7c28094a51e191dde5b7830d130a04343bb52b981324a5e8db86e89eab0734af18029299d1fe604c80ab1799026605586e701321fe46118c1f17963d54314835d0eaa1b94340869118322a7415695b89eab29f4a038b011eaa3064310868f153a44b43bc836ca25b184c3a987cf0f9a44b491c4f558b36183454e92391463573c3f747f98dce1fe461148c78d1a1fea3fcc6e7183e02ac3738099118e2f2c3548dd5257228c4314822906ba1d5437286570d021a4460c86690a7e18342cd93172b8a075c404880305361f3c3fc82a50c66123439b85ef190128c637380ab0132231c6ea8bcb280e2c0495c8f54918f1b9c51888c718450a063a987cf050218cc896c1d72671231e37388c70c5208a41ae87550dca1a449708c1f0cd244b460c95af1822183494b8bed06ce030c77d95b517b94b869a783b32b76318a896c5b51822168c60395af09be2fb489680c30a5214b40c9805508c94a5e30685a30bd64c1c98b880903ae1f3c94b4f5584420aaca238322918f1b9c60f940725c22c0446388c30442184c18f876d0ea61f3c14081d71eaa49ac5ee85ef2b6a18cc6088593076549ae39b816102ba49aa7aac2cb1ea9501e1a28b00a5bf18843478588a533137c25451ed84361f824b2c6271df50266055809912c9433e237812e92cb1b9c19d86e7061a37548f68777a94a3c0a24dc669093506fe1f38396813302ac0df8099054a1b9c5128bcb068e0db454e95cf0eed02663738a2501561b9c0df809912c93c1e1fc95949def3bdc78390ce92cb1b9c51286e71462570c1528965160141be8178e7702ee3d8a7aac22b2b2d3bee1fa906e98c708a41178607045215049a781cd280d08be2a08601269e0dd4af141bf8dce28940df86e70156026419e80cd0dce08ba52fc2ad06d908be54e82ad1ea90266a96862904ea08bcaf18bcb184603341a3898317ba23044628c110a020e24a1c87d30faa1cb437a816f06d60db404c830514bd2d3e1188b4983c606ba588c03f007609a2518c6e71795281e23483f10fc110262048634910b11acaf08568837f02ac37395c3110a06fc6318b5714d24b7c4b2c2d704421ddc443d1a3063d22163738a7d067a3d520dfc0ab0dce570c0df8c6114ca2d4c110831f23761dd497082d6837f02aca9686e72b8606fc5188a0712ca221c58f85ef110a0db43bc87770f9e468c18f85cb0c66164c2d183b31691221615882af1109221eac3822f168618843139299169d22164428887163e297caf18b4894bf17bc28086690b460e242a687cb0fa61f148dd87310e5a1eb43f8831f063a05b42e582250c92042c31884a72aee11c426f870d0e7e02ec28b817e946306fca9686e72b860aac52f95e31461297e11786db1df528c611086130556322418f876d23761f3c3ba863305ae168c52f41bf8dce28c458895d906be06faaf2c3772bc108be303850707f21cdcaca8107045e05a2242c4850735578e9a783b32bc30fa41cb4c898bde17ac64455d998c20aac58855d388fe0fd421e55cfa3461f5aae1d5c314620d1450355c3868e0d2c58855b58712)))) (q (q (q (ReplayFast.packedGroup 6 0x140c33785ed24bd05be3a18958800b026433781b90bda481440891bb000a1f5c18b86ab067a19bc2f69205103a1bd440d872d102246ec40c894910c6217c281938506d60c7c18e8a8106da05b41808305060e172c2e782c1058e0ac4084838505f219f454a4005813206e433785ed240a204440c91bb103a1bd4ad5881b0e5a1f3c40f881707021d54002862905b6140c9c2836b063e0c741b6816f060a0c1c2e585cf0c920b1c15880330efe22c2002c66f0bda481440891bb2b56256457d850300090e0633785ed240a204440c91bb103a1bd4ad5817310361cb440b87c70f521f3c40f87990f264b3418b86d90db60d7c16d8503270a0dac18f831d06da05bc18283070b96173c11182250c920b1c15282b100661dfc458854323c20e044508b5d070a318c5ea43818a8608a42f6931716f627c49c68ae70c022ffc45684df101e4d0c2d6838110292dee23886312a96164c2d683810ade0e84229804310292b9e24791a70a3e0eea4f8cb5f18c62f92458c8b116ce0e149708c0a85b708a433785ed240a205c3e3875b1032207c96683170d5627c44be854323c225cc98b897b0c0208bc2f3833b12ce101416d81b1299d27c6306859b0d0a15d4407869d074225e444fc4dd14a121e62cd95d906ce18ca3bfc577008e1dfa3a1c66f0e6317b49028517902246ecad54181809e01442c840bb8bca09b2002c66f0bda481440c8811237656ac39888170f8e1f3c40f860d0b361a14aec85770aea48a4318880f0d3a0c141838047056211bc0028449089605fa003c1db0e861c92002c3cd07424efc00280070f86145c0c080af0176119438888790df91dfe3e385ed0d4a14fc306859b0d0a57642bb87fb0d3a48a43188305060e06949ff95768d4718347d642dd96c60b745b3437595f62bdc16ec59b101d06e60dc82dd178d0cbe4f882a714050b760dc828382c603320dcc09903722f242f68283065e4ec440d881d0e5a1bd40b182dd06ea260454d816f01362bfc9b186570d2f1cdc5ed42dd85560b721bac4ff0a0626644b187370cae4d8a197c5ed0cde13044c085030d6a206c396877f16d50a0e2f683430db60d641ad832f276220643a987cf15362bfc51182ad043a184c98f82830c6a2fac05790ce865f0d6c1ac85ed0cde2bfc51182ab06ea13f427f8503064a0cbc4cc43758d6a0b5e40e86f505ad0b7616b8a22850b165497f41b981320b7418181b9050a561c39b86510cae196c24b83750cde227c44e8b5b15162f0499988170f8e203c2c985a30b362f0c5e285ff235246d43109323012647aa1bac7370916561c2f6866f16b62f0426f89710a061ad440b87a90f8e129c407837f0b464d3c5e142858bda0dd418181b9050a17b4a6e8817103a1f1c37a87370cae4d8c0b187cf103e19bc34b87550d461f3457d46a385564d4c2cd82d7143d1a5e39b865707f2141c3e783430db61a5c19695952b424d4c2ff859b152a44b460545778c1a166c3428576850b17b41ba822d0c0e17b4337881f0f9e141c1fc832f2b2a058c19886210c52481440b881d0f8e1bd43518a11167a2b9a0dcc3030bda19bc0dc82852be6206440b881d103e1f3c3e386f515161f341568bc50eaa0d0c1b64ac1838a2d3a142c5ed050a0dd640c94dc850b4b341428bbb06ea2d6a142c7cf0ea617b415586132b424d4c31a85930b3611bc5bd8621050a02bc0978bbb08e22ef252fd2cd262d06e62f6866f1582537440c88171036207440f87cf0f8e1cb437a81b90d2e1f34a0384ff0eaa2a5c8c8897c8f9b18342cd86850aea48e434e880f074213745288a928d2f0d0c1ac8a5f14d906e63e787530e9a0c1c18283030bda0aac30995a126a618d42d6859b0f9a1d5434b81b88f9b1f3c9a985930bda184c155863504ea1d4c3a683430db21b6c0dc912d0b1215bc54a8a8103ca57120dcc2ab0bda22bc4588bd7152e11dc10e87cd0df209048e681b895830c0c18085ed29ba206440b92cd0ea6207c3e787c70d462b04260875516cd2cf615582d6958317b436c86db06b24b0415586132b424d4c31a8ac10b2611bc2c4856f050a0794a7f80af025e57dc59e52c186b2501c56c931705920cc49608af8967b2f542388be495832d9c60582c906624b02351c66f0c1a166c342857526a61a7440783a109ba1a8c2608b6314a31a449fc46a38db20d649fc8af685bb026416e8a512b0e1a8c40b87c716aa2f02528c5ed0cde294459e83430eaa537440b881d0f8e1bd45aa95d92b0e2b04156836e967b17b43379205102e20743e386f52bb25112528c5ed0cde181c116959f06861d5428383f92b0e058caca8629240a205c3e38b552bb22cf41a58a50ab3f08b430385ed0cde141c1fc95872b2a18843149205102e20743e386f516aa5764af08b3c8d4717b4a6e432f845a181c1fc87372b2a197c36d832e85bb026416e866f2bde5764ae18bbb0cde17b427f86b5103a1bd41b542dd8bda19bc16e94dd102e20743e386f516aa5764a2283430eaa1a8c57d958518015116a228369055657a216ec5ed0cde537440b881d0f8e1bd4aec82dd280e57841a1834b2bd9501e5eb959f15e10b7633785ed29ba205c3e395d910324b3498b82dd06861d54ae086a386861d5434bc34b02c6287a16ec5ed29ba2064966931709fe19bc40b87c72bb2207437a875b0f521e4cafd86450d02) (ReplayFast.packedGroup 6 0xedc8df536f842e4ff240ac60526dd0e8e1d188149967486c926861b196558862cd87f4a6f71e4c9bd561f862e0ce2b0ec61b0a1e1b5299ec22905391dbe99e876eac371a4c3128588aae754b41df42598a6a55cc29b4249849209642f356198c6618c4abb869ca657515c99584d089331a7431884dd09310e4e2ff923f072600c2a36c22d28d9581e247869326ba581c26856178b361fa21c9c393086d06e633481b8843b08741548242a4f749ec9aa525f8a06497a442c67d110958562df932695cf18ac573535d8a864d72a2bc62528ad584e32684d4ac23142c939d2730d814ec633493b0ac1f19a41c49436ac1b144c9af48418cd22102b05c5ed0d6958261da837cac0f0b2c1dc91bea6bb123c9ae560582de1322b01c02b02d158060818136871b08c41c6461f8442187aaffd1cb053550de2d19437287157f61fc850b231d4c063349300abf7166c2ba52778d0649daa81d1a5099106e624681b8a78b021ca81532f86a2187411093c4a35f0d4c8d78513265d57e6aa981688ff70d4c967921a85ab153c16a869e82df168c29e86830d4e19a44138825259a1f1c0b787faa48f07642ee918e8c3f187c1f99246abe7177c13744a9902e1ea425455ef89be44baaced59b2b3a13eaa2fd1932376517a3efc61b0a2a1b323cdc5970f351ece30a8578897f1a1c26f848d0f661f1c25f87df101d4fc6161930327e14d969b286b4abdb13fc3ee55c38d221b7cae1476986921da2af4d18f0bba49c2af3d11522421a6c86155e1813637e29d6d3ad0a3157563488660ab8b55c46f155c3a532478c93855af8d22463c2f084052b5d5706a6d8748ab3f0c0c34187f6910b228444242e385c61982acac3e508c555d6aba812eaa7b123c0c784d4a99f186c1f993c6a977175c8c7549f869a4ffa8f6c793259a14f42fa91ed23f9514e2649201262d5116061829884330b1c16282190e6a06d2a19c4df2301501e7a391810946453a325c6a70c954ffe30e921aa7eb464c26453bf8c1e17b499353b18b4650e424e869ca6db0c0c1b55367a86a20429aac5030d61126e1a486830d4e0c0c16185c709361dae3b593548c97171c32587fb0ee24d56412945e8b8f17342e35339821a3d1a991c193011a032298fc61d069a4e6490d5313a22a44042518f22a5df020406880a0a5c313542698491077d4b0630d9326a4cf18a493352998d221b8292ac07727e9493e31491e0822b43b408a8f46a48b0c0c92751eba672527c9c251a9a23e3a9c0bb8f88a25b0ca42f350cf868e0c7a7d6d2ef0249342e19a93148ebb0c0c3ae4b7b8c4215ba573c6050d864d9a4f8c3e7073d22fe3488874917718342cd868526a922c615588b08fe70c0c3f948b18c2618d2450c041007e1162442d5d51109227e34884d090f319a41c49255262d21d631494ba90e31504a844841891a4a623e6cdd31fd610347f44791a5fe0e24a29477f8a7e4db20dcc4df101e06e42534763854a09ba3b0c21d054e090a242c43d090a10fa3a1c3db2a5119163228a9e8c8f553c3304645a69e304a2b8c5cd0c8e0c8a24cc46f0a6511ae7f88527222d0e360f19432870b152c1c6438187b21bf21bac3892a950c6631584688373164c1bf91b483430f4ca94409988fe342a002c099000a1aac3744005813206e400281a118390b761f987e083430c5c33786ab03424c4c35888170f521d6c3e38afd0c5203341ae87550dca30544bf864d0cb21a4499c8c0316d2123426f8b55101e12a418085930b2e042460682f907660cf20d0c66f2626145c35840ab8bee187c9224005813206e400281a1068e0d1433785ed240a204440b83430eaa17b433786a514462bfc60b86290dca195c3488c05091a02ac18c953d07e21cdc27d8bdb0a460fccad68bea850b11242ba41a18cde17b49028819102246ec40e86f505b64b344c085030fae06843aa8aff1536305c31486e50cae1a043488737180a2f6c246879105862dac9708285181d068633785ed240a204428188192376207437a87d705b6206c39692cd0db622fc45d8aff15364e141b5831d16d60db40b681ff0282192432282a505620c2463187610ec6303c8e6927d0b4a068216dc2ab06d9001604c81b9000a19bc2f6920510321f3c40b87c705b60d141a1866f0bda481440b87c70eb61ea418b86ab0eaa2bec4be86290a064ce43728b670c9a19643488c01091a137c5aa880f09520c042d1810905f20bec60581cd06790b6e306887882df1a7424c9438800b026433781b90bda481440891bb102e1f1c40c87cf103e00140b782db07021f5c53689e706ba1f343aa8a9685b719bc2f69205102246ec3eb894882df19bc2f69205102e1f1c40c881f070a1d540b7850307020b6c31482290dca195c34887370cde17b490288112376205c3e387a910321f3c40f92cd270a0c7416e8649045e579c3bf8c0b262e2f5a16dc37515f505be0b7862905b50e1636d838506ba24dc2818841045209d433785ed240a20448dd88190f9e207c9668817270a0c7450486490efe287c2a191e1142a08bc98b8a1c870b19bc2f69205102246ec40e86f5103205bc28183810f9e0c7c9c2831d0b96173c56c864905820b1c1c286330b26168c1d98af8870b0ac4157887510e20dac1808307070a2be430081cd0cfa11aa1bac5710c1a166c342857506ea1a741d0889e8703)) (q (ReplayFast.packedGroup 6 0x19ec61146df8c1e1b4a22ac5950fe9114e30c8c250cf619345a88cdb08a628d45ab44538cf62d4466d85f90dbe29a4612867d0ca219342298cbb000a2082229cd090c26336c64c83890bd611c41f980b50f1e1154229851107420014675889f266a57a4277851d0b6a340c1cf859522811e3e3cb878f2b7214044ee4b5196a22fe265bd66d0fb902ae28280aa81df03bc2444c8da45e56e25a8c00516a2315e27f850313312d46612864d10422d442fc86df0cfa198c36e93350c5216d491b8cb723fa28ec6468b1d0b2a315a8fec5f3071256e43c988190d6932de32693350bf249ec6588b2b0f8a16543f8935296a317e42f98c250cc6193464984ff07124a6c40c92cd0f2600144108cb707e6106c36e89d70dc2174c2ef862901360d0c5a88ad124be47f41988c5ea53713fc2d885f8a4f7208499a927b1962165497f527b904231aa936c51725b11b7e61286df168f00145fc46df8bf219ec32686df266a1b743058c1d18462d1c57f4285850a18c25a3cc170bd64a243f789ff8dde4b622fcc67d0bf2303a4f6d5ab253653722fcc67d17e64ff4408919324f61a0ca4f85f924f619f44f6834f069227fc0b18b0a93db19f42fc93fd1022464c93d84c9168d186632887368bf359fc30c867d0c4a49b44f695ed0cc6193c2fc9355244226524f6c67d0c3249ec936881713da1894326963726ca2ffc28984bea6cb058c50e49ed8cfa59fc93d926d1022464c341968f0c36486c1a1936513d949b693d86830cfa49b45f2861b27fa20448c9968b24354ff6b3f867d0ca257b439b8bd4a4db59fc93d86190cfa51e45ff93fd102e2094af6926d17aa026450e53fd89be193431281810d06198c3e384bf0d3a144c4558593143a16242b781e327f951e693d86832cfe186433e86630ca24d6c1dd937717aa13742c994792bd95866ad68523234149ee30c927b2763001499a539987c608442de46cf8c3a08841a886cf2c8949ee33e8c1299e34b74af64c57816a3b2a4a8d2371d9518664a8867d2cfe302c30c8663181a0aac2f6859b245213fc9d849518cfa254457c45a18d0a586415985a109ca1a724a8c67d12a219346098a358c5226e600286dc92a325441a1967f0cfa25ec331850318164e649264951ad1259fc33e8663146a26e462b84c10bf220448c984c9249a33c22fcc6b10bf2140c4a84c578cc6315c4c585030d5a17b462c49b9acfe19f493d88230dde17e4b2295ed0c9e5a344ca89512b0e509c4dc89c722da268ab46c67d138949ee3418663249a486c2e5927b138928d633e8c0b146a4d96b3f85030cfa4d941a4898aa6cb0d3c0b18940946b59fc33e93652d1a27b626081630d06198c358881123261f7c40d872d0ca225044f68737232228d29b2d3652d1f19f45f25365869e194439b867d2d120ffcb478229143a59fc33e86632c6a0e849b28819103e1fa42cd8c0cad1f198c33e967f2d1e0d24516958103ae5a1462c568f846613041ff862b0cfa19ec32786090bcd5a3633e968b86922f0ab44c67d15f15a1e34285ed0b3651eab42c5ed0aee1ec435a5683a93e4694ad556198aee166c0ed87032c315a061ad86e0acff19ec33e8c10acef209c41292cd0f8e59da790c5eb0b463c829dec683277a49dab3ec6110c262cbab3dd22524353c863198f210fe212743e39468999f333466756798ca2193427d85dd0dc955f63658004a76313f42cd86850c1a18cc3f887c50f8e4ec44078bd52afa2ffa67ec59b0b2a33f211dc23b083559de34193b0aceb189c23152e3811a4b8ab39c60f0a261a2c366567185562a1a9bfc0f9011a05a296ac303069e4b549bf566f81d60afab36d227116159ae30782ad10fd59a61818368a9fb0fb4a7e5667860619ac34f566587fe58d297bc50125ed598e1568a86acc3195c39b565f818649948e0848107815976118938cacb70e248a9565981860ffc8df83b523814ab65de9377178107c60f892aca8231c8c3a09410acaf020405b555f84b6557ab2ac4f50cc1594e20394feaca30f9c020804b01c24a92b27d0a91e02128c84e564da01e409c2518ee4ac971c640895649898e11926e8cdd102d63b52b23c00523fd4d161199344aaf74c84abd54c581ea5312b22c66f26a951362ff944cab470d34ad1554581aa5512b0ec68b2c39154e33985528f671a243d955ed8cde57b297fc67325fd32262f68c88ab1719ccac55293866a4a4aa0bc04b282d04663738118a837011ca0d487d8cce21f2814c0750b793b8699180e10325377e8148ee102d6377a08cc50907461b04939864d02310e8e2e985d701674a7c36e40b187e611c4308845508a202c405983a296f71a3c5bd561187f2180cb08564387ce13cab20c46f087925be4b7850117194bae33d92eaac7f1b748f186e0ac6701ecb19563d8cf647fa5d6c59b0b2e2eb2261c049008a130a450c5fd114158ee04d8e18ac73127479a5637891e0ffc8d383bb0a3a4ceab1ac0c323812b3e67b8acf07662ecab19c073091149a61bf85931f39200629e880128d12a1e2f7926895072a0c3a78a86ac27142424796130d9158c61ff8ae6ac5f0dcc1cc562d8c1e18c2557c5ef155d58ae2a1862523c14b0e09f92c2aac7069cab142dd8bee0b72b14c53d0bea589e354861d04421f82362c67b0d895896354821f0be21f82a34c66728d1588e3e3876aa7fb) (ReplayFast.packedGroup 6 0x57408586830cf6230c4608b00834b19ec0d282dd0476058c30c8c8118da30ccb1b83490f36323a11dc1630cc617e408587d1034a08ec53142dd834a042c25f86830bf2198c26182dd2bda206440892cd232646ec98092ff0b261e8c90d85cb02c60c7c2bc47a3897e17e4085866309860b74af68819259a4bfc2c99301034a0d240b18579a55a2f12261c3890d06183c2d194392b6a1f2c96691931012486c1b3869e85bb069433d82dd02c64ada16ec5f9097e042c33d819f044f339c65c96371a01069608584bf0bf2137c1138349094e0b7449781a485bb17e408584bf09be089c1a484a70ca21cdc33d82dd1929129e341892c85bb089c11dc349247a17e2113c651021612fc39b86830bf219ec331822702c630cc3e88c2e844f137c497960f02c631820d2c651021612fc24684df0d0617e433d86630bea0e240d2928b094e16a42d587ab0f4e1eb4966879323261e8c40585532436130c5aa80370b920c1c20d85790825069627e8501234226aa0cfc1a52499020e3c992cd0be614f41c483f305ba4bfc2a9841b033e08ec2d58083036a1ce41134a61abda16c42818737130d1e6e08585f90b2e1a0c33186510c9a1e6a520c4df125d28d61a49326925f0e24af69325268524b6a419468918b165ca3048c18cc6194c328864d1692571c99547d18be6168c96c87918c1e1a0c40c881710221f3c3e391930c661a7c1b384c88eaf4c5c2d9d2c72bd916862d18756897f12fc2d085f90fc617cc085816f0d06198c32891a109fa16c44089193293e16cc4fd816305e22c1a2d9c513069e2cc43e89637166912fe2d085f90fc617cc08586830cc612fc2d085f90fc617cc08586830cc6186c993834d15e916863c887e30b6616842fc85f302161a0c33188c125822902460c79102de14545f0479ba75649341d0882509a21f1c99447918fc616cc2d085f90be6198c32891a109fa1ab43c88bf507fe4cec0b78a190a262fc23c8c10b0fc616cc2d085f90ca2468427e85b11022464c26485f30cc61ab40b7851d1492334c1dd8513180516ce36585b302c6569a2d9c5f90fc648f42d9810b0bf2058cad6846f285e311a2d9c7e30d96058cad385f90be6042c3418663264e186c5f045a1869e286225fcb230c3a0d34993416f8c3205ba0d2d201260105be0b78163097e0d240d2867b17ba168408585f90d061b4441392cd262e069433d8c1e8b4306943f144bf8cf62f2c0d2c5f925b212fc2fc810b034a20448c99277178d12fe0b1816e834b1a0c530416f96ae16cc51a810b125a17e433d86630c9a05bc0d28c57104a24bc31284bf019a209c9669317180e561c5ee416f98c249dc2d1889f02de4ef4413882509be192496687a918a61e44ac38c32834b19f42da85b3146a042c36585f90cf61ba40d28c610b46462a0d2cc57125e09d462b88250f8e209c3e7881f0b6624b408585f90cf6198c06688c5118230642f5860f0b46227c0b793bd24721e6c97c863309ce069415885a098af16cc08586830da219ec1a78a2496a719ec6034b438cf62f72497c5b3021624b436585f90cf62d0c49783310dd20d9453e82b9212e0d54512492f904e16cc08585f90cf6198c30e87cf259a03342f585a3277a18cc154854f06020a9454e81b101fa09a4116892e968720943e38827259a2d4c2d19317101e2c7cac38b4296af17e4085892d019a2b46b3b92768b67042c49686830bf22b4428185b30da22d461a7893695a317e408585b11022464c93b80cc9273561c49c4a69876a118a531cc2f2b0e313a530d2d91022464c1a486d0946b0c5c365867b06920d8c37491368433433c3eb831d0b8a089410c854e93ff194432684d093af1374237853a925f55243ff492d8cf62fec497892d143124be27e810b0bf217cc34186630ca224bca3591a10c362902497c5f90b664744085492d82161a0c2fc86630be60d3c9af489f8d0649dc9d094688fc719ec5fd47bf8cf628923c7d2110da508ee2e7823a8e7b039c9ed473586a60c7a366cc571366141463b46978136389a2d9c9ff104515e606c92a88adf128c78a44738ca2193426d43238d4e186c1f987e10eda209c9b9832282172fe432887370215114e2ca8a608217042c5f585f90f1e19448d084fd0b62206496684532c6e307460b859525fe2f6a229cc1d17b630142b784530a26288c229860f0f1e57b4229868b1022464c366921a8217114c2b785150c3617e43c785f30d4e14f41698651021613ec27e85b110324b343c9881f08e6298c39b81631926317c1c483f305ba4bfc2a9954b2c52088c0fe83d90fc6112439a873d0e061efc2d9868903b615e2239c6510bf21e5c34b42f1869248f2085c3f917b60fe433e824507e2175c229861b0bf21e3c2f986cb0d4e14f433d82d309fe0e24af68797103224b449792cd0f260b7497f85532a96106c4eb81fd07b2067c239809b15a206d48f691cd05e21be4374810b1e691b360b18349179115be2298c1d0bf215bc3c786cd0f2e2f6cac38c048f2f17ac27f8389191a57b2366c6510ade1bc441186ef2bda17e42d885030e6e26622b7c60f0bf219f433d86510c9a1b344138823259a1bbc3cb91a10e6e13f42d88c9907124bfc2c985951a06188c2b786af22a2149c80547978bf219ec65d85b10a0626a2366c6cd0d162fac3cb963718091e5e9478c168f1f))) (q (q (ReplayFast.packedGroup 6 0x16ca5a4cd171a9208f46a24b4384da0cf259ac42b07312c7e30686111969298e306947c94c318bc6b541d18a82151c12a820d03a128f66ae94cd1a9128ce2f085410baa15141f2843d073927fe07f923293c7277c5db810d19b926e65dc89e1021a337a49cc9391dc926ae94792350f652546332931e927305ac6f1492d8e5605b2479d0a7209a08f471948f18ba6559a45dc669117523161f49526918317dc332859b28de1f72453c64d0ca21e8a42cd587107120ee8b98ec30896458a41cc06500d213ca41ac47f08c9202e75d844f22b9200e33296868fc745e48b3844b1d911f2e348848f0f45185e1ff86168f7f189c1fa846c8f5b188434781808f2317b4332879129b91eae01f8858844f0d3411347a78c02070cab047a3809a014426d479b91e623c4018476f841a59ba3b5c60725011a5e28083890d2d1d9e1ce86af08fe574ca7184648eb714041c48f308eaf00145244739819a058c5e346d586aa54c233ec4b509763e9233dc40f0c9311349e9464780a2545a321c6050d9117ee04d876f0fad0eb687f8f1d09464442030c0610dfa1e2c3889569075905be0e0816e8b4318742d0430f8c2a087c2fd830e8c7b0f7c2444639861a432230fc3332b49185e313846c8c170b7c3ad876a8bf30f7c1e045c38d16144c36a44058016178420286468b7f1234345864a883b483c1904415883a170c20a45b38a8615042dc45ababda4b1c2a945a18ece168431f93c28b43486c31c87668af30d1c9c242fd8b2216241bc9588844f187494182270eea18e4a1a420f80160bf417c820f200d05f635d817d0c650b5e15582d68837189c19286e28707464c90e430586a6145436a42198c92190c31e83490b7e5854abf9204834b002c037803f007a01b4adb416f838a042e37585912732162205ac2ad13c5020e78d84a521f9002e0d286510106177427d84fd0c42189c085800b0d0e086426f85f90cf6198c3288737016a583c5208c1e816b137c05a88030dde16c463685a9191d02d634384df101e51a42cb8c148107069404182188017069420d82190016042c2fc86630c9a02d40b783050af226e430583830b4648a4790926d0d0a2f122bcc3050836086408585f90cf6194460f86132b6a1cdc5ee4305883619ec18282ab183d0c160b780b50836086408585f905560e0a0b7c1a502de086205ac5ab016a17e42d888190f9e069420d82190016042c32680052b425a0406640b5834a19342bc9681019a19ec08581a50b424cd433e85b52356106c13a82190bf219442d183050e9e1cdc05a45ab8432002c00284fd034a57a42d0cb530836042c2fc92d910321f3cad08c02883715e420d8c0315fa0694326924b2b8515e610c800b0009106e33d800b0432001420d81a50c9a2c0431486dc883708640d2800b021617e4328864d0eae001439b86dd0c522bc21c1c5f313da298c5e28597047507c602381f0816b28f458f80b512a10c160d2864d104208642fc867d0cf619446548737083616d4b2d8c6c8433042c3f185f90be653745fb88190f9e042c3f182190bf217cc32884bf0e6e2f4210ccbf717c2042c2fc87e30be653742bc81a50c9a537c1a1810b0bf21f8c2f985a129ba206496694390072198c2d1881d0dea20448dd82d30ca221d450c88a70e6e2f441c1836b060a08622d0c5a1177d16a634383a90c2e23122d0cbf70cf62fec085864d034a4d8c2fc92d90af3168c40c87cf26a62bd2113d33324b64a0a0d2c1a5044d08661a38218897f18442d044af8d52187a21bc50707f20b7421f8487014d106e33e86af13e227fa178c68528ed0b761fc8507086d08ee2d992fe834b002c61085f9021606943ab800b0ca21cdc5ef422780162ff20d2c00b0cf6309a0cfc1852a6505be3108083801619344dc400b81060d3c005819f0bf217cc32887370cc606940b791a109fa1ab45eb416f834a002c0b7865101061cdc28a851318ce1e6c63441a5834a002c0b7865101061cdc28a8bce834b002c0b7865101061cdc289963717a5002e085819f0bf217cc25f816f01061454289868305a6198c1c484ff2bda1d5c40c881710224b343c987a90f8e464c97f8553260216a42d58037044e069411d921b0b92106c20980d908f64aa43d0800b0e7206d4942883b2c6e20e211dc34f01050696331810b0d0612fc0cf85f9071213fcaf688170f521f1c1138819259a154c97f85ab0b5220448c987930eae17cc0b780830a2a0b4c0d280370836104c06c847b0f421ce4954800b036a026c41a422789ce1a840a084ae834b17241a7921a833f19ec0b780830a2a17e408584bf034a0d3c0cf85130cc6130c11341a58ca21cdc5a14083810606943df40838bf20bc43288737021617e432884bf034a020c11d85b110324b3416e93011482287c0d28a1b2c6e285a16ec1a5142908ee27e84ff282613ea041c1a5097e05bc328850f0e6e020c28184ff127228ca041c651021612fc39b861b034a1a0c35385f905a616c440c88112326527c0418a14834b042c25f86830d4e17e416986630ca2069430d8737047617cc51a82dd103220448c9949f0af2020c0b18bba8af3058caf842dd82c6298211dc67b02c62f2c0b7850f0cf6301c08586830c360d2490d88250f8e209c9668651097e1cdc35385f90a7a19ec3cd8b430bea0fcc2a996270fc206c410d8c1902c2) (ReplayFast.packedGroup 6 0x2272285c2392c3e229400d81a505820d24b0288b4887f0fe4285843e8987230c2a688ab117a229400d8673098622d2519c4a32295269614f8d97053124ae02292f291bf390c8a9840d22f5228616481a48ceb14f433a489b867a5662438c8bd0f770c0c445470f9f5e40842a5900480372324452870f000a006a00ec6912769006e00e801b281605a23c5c8d70a9a237a3c2c8ab0a9a230a387c8a511920d6400292be89db0cd427640818102034438796568d5b0efc26d464f99e2203a2fcc5ed0d59153633c88a089db08a430294c089a3013c02585e50bba0a8a23ec47d109a143c423447d8a261454477443b87ba58ba16ec34f068e2c4a091d39d001603ea090c5f528a101662f0865b0242016429284fa80b3016406793db01e60dfc2ea82dc82430164090854d1aa5048627680598246035c06880d901e60dfc2f085d50a860164268843b0a5617e428e8d391a5235246a88d571ab611f409084bd08222ee421f8c7c8877036421d44d18876195432d852b1a52134426d443b9aa614b46c340598caa196c26a812301ae0344079843b0c9e1e143dd80591a7214942f9878b1a811eee07985431aaa34b46b4852508fa04842f98d891ac6104463e478581e60dfc2f085d5087e0ebe29285231abd016606b80d100b2016c07985410a861eec6948d491aa211f4090837109762ee41d78c7d19c21e141c487b509d11eee079852f0a4a17cc3c58d928c9f10ec09180d101b2176c2f08d531a560614231864e8f17104424e8c708c9f033c973443b8246034406c80f30a8615142fc95071a7a34ac6c08d851b0612e462b8cc11a6d048e079837f0caa178432d85d51a2e34540918d1b1a46193c21d8d1d1a4e14b42938d1f09aa348425c840b17a5193e295949d0bf1048e68a80f306e2193c68980f51a4612f43dd878b1a2205dc22781228f1712f4079837100b2016c06792e708860eac3c58729024d1eee25e80f306e20e8468b8173024621c40c28d108c9f34543dd864f1a3a035462b8d108c9f315c68880d31a32348c23e8d251a220e8432a85db0bc2196c2a08543089e136c2368ca30c9e32923ddc4bd1a45048e02c805b0245134622e84d08a9b10b444d44d18a861514aa1447d87da2d4a091c47d0249001e003812288fb1c943c383aa88cf085c93f428d87ae11e495584e8833b12ec18840f389a203cc2f0865b0a4e13ea079c467051a15042a28d292a12528462b8d5d1aa60f64699847d1a2e03643dd80f30282050c6a596511aa903ce2a68d450242351c0ce8d5d03fa00dc02081211a8e038402585470a8a02344ff80311a7203cca0d47bb88fa35742a685e30a8217542a18a3d169209b45648c8d159911f6699847d0286269223ecd5308fa13b606d8d492abe353223ed4f31aba15346a281fd006e354c1ec892b24fa1eec37e87a1080e10c4ac18d571a660f642a085431aaa127c23e8ccd09d924ae2a0804912552696ac18d548a9b35742a68d4b2942560c6aa869b134a07446a649a5947a30722a6cd4305ca3532268cd5f051a269451995830caa176c2f0865b0a821abc26884631afe361c6c78d9508921532519d5830a612696a50828c88cf0a342a1846708860bfca4783e51951268e6c2844b1af921c668d844f1a4516665db891888cf166443884669343176c2f0846892571abc6a84467851a15042ea85430a8a119c1f28bd712560e644d095d3292e26944d18c8d1af926862a0854507ca0e642a1847f05fd119e2a08545051a542405785db0bc228cc2338d7d0a82150c59a409d8e120272438c599015e0a342ed85e10a82150c1d089a110e252842338d85166b269459a89a29a1304eca6248718a8a21c24d0c3a10b3202bc2ed85e108de119c4d0828d0a821514a848543134a15044d18d5d166b16544d349a1851a16642f083a10bb602bc23784672b06195432d84d10b622682256c48d095926862f989a094c336645308d869467176c2f0854308d20bfa2a6c4b50a9924ae2a0854507ca2cd22ccc5991256196c14685e127ee13ea495c28d125628cca47492b815e0a342ed85e10a862f5c23482ff125632a66848d83089635ea495c28d2b06150c17f865b0caa13442d885f30a99193e2cb8ca68a9b0a3427e85270c9e15322f9c92b0be612d425c8d3a8be735e425e8d3e8b630524a7d454d8a82150c6518ca5195217cc33686b510324b34646854c8b33353c02180af051a19542ed85e10cb615042a18d5b1a6600d46b384691aa60bfc06a844d1aa247cc44d84fd2b0635542688143096a328c65285391a9a1af465485f30cda16c440c92cd0a9a16542cc92a89acf15042a283e517ae0e646ab842b02d6345a6a7c28d01f2523c03d81169a1311342278d76851b178432d828d09f51c3e387809c89af195432d804d00a2135a673c07927c1315e0258c568bf3150c2a285f8851b339c6a74121840e0a340904d038c5e3072675c6bd0679339e2938d74997705549834c9581ea04ec0934c9381c20a44a734c8f8ef64932646c5970b2a3072640c04b009e0a8a634c633244e481a633c325067931860028bfc98bf150c2a3820703d1315e01e85470a8a023407c803098a70c9419d4c33841607a2327c5410a8a193c8ff839c97732ee46a84bd78a8215149a44bb99a8e15cc6ae4bb79b32359c2b98d7e96af52446994b53842a)) (q (ReplayFast.packedGroup 6 0x485c31f92068f9346c4a7c45178bda145c92c479585522b4a3afc033007238a46ff869b1c491b266e68e39097638b2305c08702d1154eb198532895b0d2490d882323461bbc358863f10090b7e16f8033007200d441e855311ca561c48e890f0cde140c0b8939f0959154e48785050bee00cc01a866f0d6a3d5c40d42df85be243a2a8c1c324310b7e457893105be18142fe855110d90b7e16f855310d9154649485511839154e08c89330c2a1a242a988db02c62144b358c1c8aa700dc10f8c1d29b61d2446942df823224cc34486a70a1214fc01b803527da226433b855311ca561c48e848d2a760cd446d82c30ebe0b7a2a9c1191266142401b860b105a1b2449486510aa630748d087d311ea1e54695460ba7da226433b8037006a0cd446d83490586182a2a8c5510f92518a2a8c5eb0aa134ae019803907e617bc23884169a5306540cb807e8feb1fd491a86f083a701cc0e94551806e00e42ca85509a4f181c1fc850727463462439c037008e362c43949ff801e000c06a92910171006e00d89fe880b006c20246478036191a692c01b2cb1348e00d96068727006c1c94d21803646fa68fc01b2b39347600d95c6958b006c5624d1b803649aa68cc01b1a69345e00d95da9a2b006c9574d138036553a688c01b2a99342600d92a4846f006c11b4cfb8036470a678c01b1a61338600d8e7c999b006c8a24cc180364ad23f2c01b0fc932de00d92509953006c9204ca3803648fa63ec01b23c931c600d91d88063006c018407f803601fa0cec13f033920ce6388833214a103484d4833882220ca638cdf51be2102c6f74bd7a112421c2258e86847b386411e9046976f2bfc1a88bc8973f196c32b86512c01125624a848f07892d4e3c79206969339e40ba8f648fcf11340bb84790fce53e22fac5f7196d07c601b81f086eb17d41ba44bf8bd612fa2d4c6670b511146238845085fb177417e43058c360c121c3c669070d2cd636593b096271994b4248bd8cce22f2087c13b021d21a6071886889231244b0449578a1a255a588c60f2cf92b3606896568acf002c2b34ac9801648c217bc00b05ed0be600582f88cff002c33f4909830a5212058c511016121f6005887c91cf18047aa472f8cce1cba403c00b100d2366333943691af1a2c8d7475d8cd61d72469c5f128b1232633390c491871a0cac648bd8d06563a45ac5ef2b7122ae00d83ef042a4ad2087c0f5021d0eae0bb813b01ea12f41d594ae914b4004818817b1cf1228619a882c83031a4c0c0489da4ee4804a1c489b82ea3d6a44bcddd203a103480447dd8a0a1f7244ac3331059224634194670fbd223e39b83f92b0e4c841bd83df07c247bc22085330c0e54aa445c47f25b61194ab79408910f0cf41a0832705f7002c17d4787803653f21d5c7130f0e02e400983aa8a97152c2518b9a90e707e413c951a90e300cc06886ec90d311740634867827e0c42432c07700ea16ea42ec6650ce22e7a41bc3d107b244ea0a9c035006636b2091c153024511461f9861108a11e2e04684008ee309f413d90688e833a2c74182791d511af680083671fc913b61e9838a83a7561c9ed41a5827e0492037d0ad19f638fa020c60504d209bc0d481d2807f07e4226827b279a1c443a0951a8037006c439803f00de227201fc6bd007e01041a284ed269e069416092170ee2207496c88aa89db01bc01f84ed113501be450803e80db0aac035ce8f212a09fc82e403f916a00fc00d82ab10e500fe27688c31116006c035806f057a00fc03683150f1630741819081000a24223c5c88b27e6207437a887106dd1af627688c28b431b0430283388a9b0c0c87844ed807e0464464403f906e168445e8683110e208c8d1834d09da00fc42e88d90d7a1f5c434403f89da22f400d806b00de0af441b85a1007e204c434959f10ca225a276c8bd003601ac03782bd106e15342d084ed007e568c447878b1026219cacf88651129223e2d088bd2b460d3434188871046468c41b854d0fe6225435e87d710cd221ea4f85a090cb0cccacc48618bd60d3430e9289244a493242ec6830b4223643e88896906f13b44614833881e4262417c6cb0dd11f46161932e8f770c0c953478584424ffc44388228d7b006c035806f066e0af458846ab8b2648a22d0c01b10e5142e1a882210b4113b6452866f003621cc1a688bd0d064ffc41186ef26aa20ba261c10d1e2510fe3078632807b183c91c403b808a342200dc8b500de01b4189801b007a22f401d86652666204411c86ab0d9601ac30782ad0dd20afca6d9081113a22843dd403b90c222d4114801b007a22f4332803b007e010430785ed087e09b4152920710321f3c31985930b4615ac455443f803600f445e86650c021f4445540718c1e17b4a35403d8986230c47384c30a16230c01e84ed10ca10fc461403d91861534261850b0f0a1af441b830300de01b418a803d00e2235c46988d90b7a20cc2d1810d1e2120de00d849b11491af62a6801b007600fc44a885d112208a4303826d09da225c15286bd111d1e16461850b2b320cdc43046bd86922cca285c8c309861e14473806f00da142c1698315036600fc35e830320791af601e803b007e01041819045207e3ba46f286bd208212940b588368a17142c473c8e7087f180c01d8041087d142e28595991115142e285888b0666) (q (ReplayFast.packedGroup 6 0x16b617185ac934740fc80e41b5934634ba00ac717239a044c00a80f5036a3d32824c5d30bbe176c171826ca02318bc8244ddb9bb605ac80e47718ee21d027e7d0111db1373e7e78dcf1da5250605180a529dd16a64a18941127e24ec2d48946a02f3f143178fea9fdf175c8ee473ba05e3784810902b0e76405a76bc5d32be5374e6e98fef1dad41861ad8192990b168c2cd8c84a0bb0fe40544fbf89261612439cd951b2e3ffc7d98fd310e63efa4e8d4a313a1415e1f083c2849f093c9a8504d8b36287a7e5c7550c5257fa2c2d2df16f63f2c2c250418c0e10f281ec5d304d940466f79475200a40fc1b38dce8c9340348158de1205e39dc7719021081605ac3244ffda9ea064a6e7c16b1b9d3ef60b58de09ea3032c6f794750226410478acf150e293ade7e883671ff939be5098349144d2e461568eb6970f2e1c2388b90963f183c58f4db98c520a7a69ec62905392eb61568a8084cb0994a8f40bb8bae02ea5d5cbad0b462eaa1e7c7550b7501866dc8def204234f47ed90111cde3a046cb8fbd006a05041e7857300c13c4685090ae9dab0534a7a4e81a03e39bc2279010955f17b42f88aae9bff17b4a3793f299fb33f494a8cf49b73012402380431d0120de10695b305711df6205840f1c511cee7b1840f0ef900e601a8039006636e22d6d5050e7640f201dcdaf00750f262d6883722b60f248a04d35809237fa065cf511d9a04f476a40c583de07ac6ca409181c234d415a80c5019600a404883c12ce91df625e877c947b150c2da8a3c9b5f3c4406d80d71bb500de01a8037006636ba824cfc71fa205e47a74ee98b2a168c60b4de586561982679c46507c23d9a52cce7719e63d8a229c45314ba166c52c4cf382ea3ffa41bc3cb106d16b62d285ad0b3a33ca229c5a308a503767748e6e810b03740428de5279541067a7862f1ec540fe7e7862f205539660228e58a01718bc7f940b5855602d27b3c62708d211941fe83c09eb701147b34e89889e434a73ec7550c524bc26f7d00b1db9365e73e8e88807700ec6cb90111eb63b746f790209f5707e40ff8faa9b2f18bc6cb4e7d81b639f26cbcd970796405a81ec5470cc140e60fd82032071402e769862f1dc540167e1862f1fc53f2e1bc83bc9f6f21c438693cc9ecf01240238f669cb3011c0218e589f5f11bc8f883d9079653ac80b4f5d808639725a4cb4920013d5e2ec823104524d5a7aac1410286439a01dced31f6e3f4c0fb803a9ea3050409d8f508b3f16bc2d3859f19e534d60258d349e6b478caac835e9e633cc48bd83cf22b93cc61ec83cb22d13c5638f94c881fb083410980fc9e23373c06c8fca81a3398c0688dce9ddb3c44776489b913639ba788c0d901aa3672776cddb01a239ba0dec1bd05f500ee7e58fd31e9e0f6401d4ee99eb605dc80f489b91363fda744d3b91dda3a22772c20d04260bea6a7c4b91a9d31a62f6866518d134de307962d1a6e59ea166c2cb059a344c68e837c9d6f0aac53d4e8f855a0aac5394e83801623d48ea85ba9cfb034c7374e478b761eb403f4e2d8856522a712c05107ba01fa6ffc0431cb537c606980d71b3937be1e7803a9bcb21d4064419d808a06726f1c14302763d726eec2ad0556216a6d6c27904fa391a6ccc18f0575365e771803b1ec536566ca8d97040207cc8304d979b2a415c0fb907e9b2b07d410181ff20b9364e83181f321010e0610183809b1f251c04d89f2800f09ec00343ab889e0eaa6c5c3cd1aa5062e0c593929b130f2c22483aa9b0f1294208816b1325361630282be9aa7113c6a94d839b06361471f840b1c553616206840f229d360e8a18e33082245da6bfce39081a45226bec7e3089a112475b423d847a423a6bdc21518e135e61a2895885ff16d41f182ff291135de34589789aeb4a34284953885e3166c1784d6b855a29d26b4c5ef0f9e1e4c20992690c61359e33b93808f0f055407687869ac708a46aa4d578b36193a6aac5410c02179a171c00b05c502ce2f285df0165354e06883aa9a9f0f6c101869b2a51352e20583d101b211e43d0879f0f021c148f494ec835306a40e7455f8286051476a428f806a4f8a124c1a7051e013c1f4855f0dd6092465192bc9a8f1a949f84d4580164d1a320c6410c5e1fd26a1ca8505522b826a0d049218e0b6479441ad835a07a2699cd33131134fe80284111bb534f67378fbd04f63f2a69dc2c316dd34de344868b180134d6070807e9a670d4457a46dfa34a1b7a105c04f041601fa21dc43b2b2a0e7a593c6130c2218345934d318906120403f4d2d8bae174c025805108d919ce3398677175d320606182ea969b17642e98c8095a747240d7493392d6026c542493190461bbcb2249299e8e4e748c047c584420d4418f4403880610123bfd3672c8912ce34387db0f8e1dfc2ba84b30d391a7e33387c50f8e153c34f81b106020bda204c60f043e0ab41a494db107a4f1c3f684088b7f19dc16185be923b3e5c2068dcc921f36f42068f3a91eb084410b82fa91cb185425648938692224c90d48db8c2a183c5a648c9845654d2128c0e904a20224a8c48afab26209a44cc21f2c4a1db418f400f855a0a9c58d400783e6504438880b7001e004400340bd889a02f2436c20d05ed20f610f860f055a5704ae548058d5e222a3e9c1b111910a061108613055617b4140876d1032) (ReplayFast.packedGroup 6 0xfac84484889be3189ca324defa1124b9a6c3c03b266a421c01d899104c5354e06b80d9214d2646290852b02ae02cc01d93350332572406f88650c9218642d6816b00764cd46799057016626446ac8d52932335f42078990816700ec84480b307d6147424481c19042195c8d040b380764cd4a0590871e9a098c01d940b1e9a4cd4843908920c620e40ab852b0a42401c03f86490c3216b41f3816b1b0e454c4e8931d03820e8c0598d83213a09bc007894c838307046ebc1630679095e37082570dc536fe0b1833a8b43168419d4d539e623e5c7198f3b22ba45e46a98eba9abb454c2068e42933717b42f7899a9a73400c69c4d5b8bda551c90340d19be203426a8cf5f1b7e05aca3f4d399fa23f247318ed307563d3a69ac44f1d71338696893a49947524c03f4bb9881e102c6eb4bb588e245d20d5c5df0ba609b482481aa800f3f5473c8f65000e3f02544c2cf0061268e317914292871104301931d087a0fdc1cd49418c1a184c500493b8c0e09ba439c33d067609549fd82fa8ee33e9c7b6862f1f2d1d0631791388ab7034c2ad473b852246b2324cdf91c8618bc71946199e023d2c3178f3a8b5b45dc856862f23111616252840b132515968568f01094a4272051c7710e82028c8494263a3ae3f5201dc2d10a52147c2b28263007616141e4c08d02d2041c8d0403b807642242b29063057e1b9c81f85ad24920d641e492628b5b161413145658a3e14a42b2826303221616313812e8acb4a8c1314377832204ba131c2d11daa00ec8449063057e1b9c296852906ee098c04692e70192064481f825307930cf444382331f950dde01d9089014e418c373852d0a52147c36583ef210e16f43aa8c671ba616142ff93e684c7147cacd94f716f60ddc01d9089014e418c15f852d0a52147c365905707921b5c36c903f25e207ac131856487930ddc01d9089014e418c15f86e70a5a14a428f85ad28121b946338dd3079215aa2d6d05706ee00ec84480a720c60afc29685290a3e40fc36585650dce16b46338dd30b0916b673e81eb04c515962b585651b9d0dde01d9089014e1b9c29685290a3e1b2c0c98c671ba60ddc2c2c0051fd6267c23889928ad7250c49f893d127645b44a34565800a0ab44f4455b827a001a1e4cfeb2016422a1bbc44107ce4f9cacd934a85fb082c14b80f0835b472c0d682fa84cb0d9c7e24253a02e3fca115c56d0c11028e13f905a807714a428f906310720bf412980a3007609941f7908726ea16cc347862106ee0f24a85839307f208ac6aa43c98ab615749f7894084cb40fc01d825305fa418c28f83c90db60ddc37385291072159433f826486ef181c1268f0684cb52e413293ef12820ddc39b456585fa094c1e486db0c3216121e4c2fd04a6418c41c803b207e1d5429686cb0792482c31486e50c9a161482e8ff287931d5429685290a3e1b2ca5c85650c9a1b5c2c2905d0791159605186e50bba555c4a0856b0aca070ca8583928b0b040421193d08ad72a244a0426587f209921e4d47520163f4a17ed08927b6094a133c4f91aa9096e9f7846884a70b4401d852d0a3e1b2c6e9814d800a25da01dc03b0a86421c0a64159a1124f6a0a6c03b0a861504365852d20ba3572030c5431ab6354469c8bb9097a300201dd08905a200ec129826727b605343aa8ed5210e01820a6c6db23bd018681f875521120b4401d93db080e094c130825b20c614b429486cb01960534a1489651cfa415c0f580610c9a1b5ca0e8bb520ba0f2443940619eb636540658def00c2365c01a8faf0dfa21cc3d0862f08f23f442248fc8829b14b41688755211200ec9ed825304c2096c294851f0d9605cc8528bb52bee41746f789a31fc640347b18fb3094a03d416c8f508077418c41c90890a5a14a428f81590c0e506482095d308820f9c2798ce1029a00ec7a6856b210e1a3c3aa828b05f915ae28f85290a5a422441c906302b211041f394190c0e3384279814d0076095482083f70736502437383b32136507201dc44120820fdc1cd86072ba64c84a0c826d0e3615940e185851946542c36c8fcb03d600ea131cd9504c64044030403b9b2a1b2c7e780050075056683186e70a3e05641f7908726ea1d5484a934f18a5124e0028a188497011469a41599072147c0ac825504ba092c7a686290bce3b5481f849309f215ac27c90890a5a14a428f86cb07fe3efc973905d20de192227cc3e72b99124e37381c082b31b9c28f84f902b213ec81f903c84c737bc4d18fbd0e75056684490af02b20f8429484f92cea4b9c2498d59213214b428f8263049e1b6c3659679236a417486241598dce147c279815909f216b427d903d8cbe195c17d8c5306761b94116903c8b5b056427c90af1ab2426429685290a3e1b2c131824f0db6188431390571f9e59e48da905d0e7513e685790990dce02ec85086e70cfe17942eb8d5920c6422429685290a3e1b2c1ff84f91f7e4b9c2d6905d0db2431652c8648a15f147c41c86e7207e0702831c07d20c5429631486db0c4e4c8a0e0c1631a32070419d82cb05f542862ee85d7076646d484dcc530c9a1b920e0c1631a32070419d50998a3e0f9c84ad3372b9a13ea844c07700e613ca843c3ef0b76418e03c84f2a0bb0014667503f82b247dc9fd4f4da4aa4e0c279437787ce0ddca90408981124172697c25d25a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ff661e8c4712621bc233ac3490cea2fa428787688ceb1a2c2f6860f243a4c9c411863f2565142e2f6921d0a16208c37787fc85ab1f1c33585eb0b460b5433a4ff9984a2dbc5fe8503091a043426f84a89fc319bc3368c449fb70ab471747b1ac421ec4a6e4281868a0a027c8c4b9096a3e427e8c5030a2d3f3e156806e840f081c9014641a22a3e2425c911e8647143c19145cf8b9e19027dec543190259747de96649f930aac7e0c59b18d11fa62f686650c1e481ca358819102e207c3e387e88f8b0d44a8187c48fd3166c3f484b50d39351e3388d469f7f1a94337848d260659127dec3b71a4107860f094248d6f17b435b4fb3866a190a369c349259e1b4a7d7c66f14693eae08686189bef010c7db4d359bee05ac85541fd9a6a07f482181f920fd1d063a090968113175c2ee80889eb312e425a8f589f53378c76f4fa383ea07fc82f4247a87e4dc4524420b87c6091c10541fd840207f2651cca313e93e5e1818a229b6b00d40198db498fb01f403c8c7c9f270f94ae64c7d98fa53a27b4c4632ad611927adc13f02863b427a8d19b1ff139b643480292a29012602480431cd909967f382651fad3c5e25c83ad81ea4b0a041c083075921f62d1887c84b3180412c40838106127424f8f169e9f12947a041a9840a06a4ac04f4d8c56358a7a3c07720513cc61f283df06f93c1e0f1829c9de7176414e4ee3812e20f276ed49f160d3b565158a2d071228a273ace7502ea3d82166c00b091e0b326d6d4e32ae906f616581bc9b3f08040fc81f320691efe3df827904fa367a3dfc7bf1b4d09ee6d68ef304f6393a44bd649112d3b4ea4a8c869d771a0c1a482c32c4646622b9d167231615cc8394eb786062d7a742c04b00a2119273cc35b2531397e1a29216961b0d241a68b0c9c8b009cb014e3fa72e38fa721c5eb28b91ebe8c6828887ef0fdc21e46ad876a00c22c4c5890d590fde1fb87ae9c8311342248e6c9c5f17b4aa3943e85230a448e04de79ff609e413e8e849bb705e40bd8e5e9b0f3e346c39136879f01e41e742cd859a4d720fec1fd0406365417a90369b3b4b142324d8782ee05e47554d858cca48a25a9c60f16a535f6103923a842b08546c24d3b9a762f3205ec0d501791e562f88794881317bc204488f8a0e223a438c04310e134fe09d94209a6b07fc81c44918cae048a00dc04b00350ff61fe849090cf0114433417d8cf205f2400c6671001230630688c09a47002c69146df86a61b7a3a0c741225133ce13081ae99470d145094c8580fe344c47a42dd86960b725dcc68911251b7e36f831c976f0cdca7144a9a4b219bc25449a3a66e53fc26d440580a2131c20247019e921c0487747c99c7e3d1c7638fa10f921faa4c8c6bd1fa9225e23289a10989132e265819290e736740b58e4490173e4c7d185731ed11f8e8a989a321391efe13d8de68ed7365410290388e030b648294637a2f2500485845ad8c6e16b2324d13721de0d9c85846378c3205ac32445a99e9205ac720454f8c6e153a2b5cfab1f5207ec7e14487976e309222cc34d15e110d675b8fe0812332140484425a43a489421f43eb87d6225a210d4f30ed6538a20fce2f0c5e38f2200d0e5081e104486543fba05e3f44317901e87d72ee469f42b7a00a3f6a15ac2ab055a29da078c0f119450a1e15b82b500fd097e6ed8edc849b17ac2f88a948203038c92440c9a7e64b748cc4091a98e321a003c2d1000d022e1f794890b6900ee69a9156800f3b54003803b019202440458435084a04047a6408b800e032401d80e7015a02a412f824d011655047a64101a57e0a1caa040c98202024428e803b266a421c13140918202001c01d93350192107c1f5809120ae116c22e840112ca02a2048c03b000e04040648091266a107c1f583fb1042189c32a94290f7e100405443fb883e0fac01d800702020324048848908420fec7fa8325253e1b8220fc101007614da1fdc0872a6e05a2080c00701ca055c048819881d335f440587e2812340fc01d81011fea001c0748267007604040489611052b0cf419d826105f5099e32f87368123502c1ad809120c109660e184588203148401d815701d214ac27983e7159604020f3c0d51b11056606a80db1d2103a60ac8006819303a429b4091a9e252ca003ced50122141c0f380c9000e00ec99a8091210e137483190891e9a14dc15f906d257e0a1c303963f05225504326841f0e0214dc23f93350dc6274483785a883cf0244283803b01224cd48438007019221cc29b848708fe4cd4133925703ce031c83692bf052a5504014860304b23fd2133c0b30ad5032604881570a561484b218440800f00eca058f4d000e099c01d93350122421c283940b0a6e11fc24380c9264600a41fd835b1fea0964301931d0909096619e833b0c0e0ecc242400784ce00ec99a9087000e1474131400784ce00ec99a80d1281605cc831825903d604e4003487384c61474371473ba0563ef477146e3927240b2133c52b0076024429094090203061c37140b39eca40c40bb8e78812302cc6ac803b266a02cc6c3810129e23aec6798291057249549c180908203046401d9335210e361c8319089057e3d3431492bf050e41b4059963f0c9a04044c886590e7621cc86684532241040613381008e771cec95f91ac9b0f361c721803b1d7714740e04e439b0e) (ReplayFast.packedGroup 6 0x87421d8ff4876f599402880c32b5a309c04c8bdd183e17bc307846f0c560edc25484b30fda18d41528d21096f08c478344b3a326132461141f187a607c2254d2b7184d11d6711913502d63cba21dc33d269e0cea20ac0ad2562309c580861d0442307c1558377a7920db2122d50708c9087667e8cf8815b00a40568413070e09141bb8bc7096e191440c88170e9a1ea43e38bc10d0e08721bbc4b70c4e1b2c60e8c4918622c3c36680050bea53c42378376848b0914209c9650a0e06449514245848a0e1e43a940b0cae5862122c24517a61414601851715ed091612283870bee141420989ed15f9104e23a851715ea355c57d438795e22f647e88bd0848b12cc60e423b848a10ea113c6650d3902b61138c21044e2f341138029181217b422188cb17fa140c35b80050a2e20645818793018602643158bdf2cca56b4a7f846f09060e1c0568229045e304c4978389047616942d384e1082a3edc75740ad867a02b4b1d8a9e870f12342818d3b06762dbc6b8911f021a12a47df42278052089c5e383ff070e026431595ad08de300c3458bf717b219bc28185f7095a1ac42e488190f261064209809b07122a646b18c0c870f2bf43678bf6844f00a41c38bc10d16089c04c95ad08de0ffc315860f0cda19bc7f08c2b1ac614147ed8aa28cdb56b4237966500a20e8430785ed240e4efc40c8343103e1f3c31a82a5288a075c3d98fbd1789089e316921d104e208c3e786ef240e19bc3388fe116ea2c1c9a982270b260ecc551462d869a2bba1c3c38717e219bc316850b8d0630121c3c60f0bda1a2c1c38099146a599402883ff0c7e19bc338866d0a16204492c84fd0a0a4684acd8d19170231cc32f8ac12cbd142e1a4945e870f0d24285421d95de2efc28184df10820e1c4079469021a0dfc2c98bc316b64d3c9ac8a8b043a2eea322d60b0fba140c615462d8c1e17b451a45758d061a2c62844b78cde199462444a9896e12a22b9c50317a1139e34196828157186c2564029805202ac6038c1f09ce4cd460c8c2317da45b45fd44e78d96111e0028bfa874b17bc25787ed150d02ae01480ab17820e94a059335180617b422394dd10321f3c600859b26a62bda223cb411fa2331a1d2c6cb074a001466243a58d96111c1ae8755000a331c5f186110749111e3658447164e00142738cc7074b23fc66189010749139e5938ca7164a3f2465244478d961884347800505022cc2055c0290156111c99a8bc5178e17b45de87b11791111e3658447000a311a223c6cb0bda111c1ae8755178a00145de87b11891111e2f686cb177a001462494dd1032207cb108bc5160e17b4a6e88190f9e0aac9a98a870b262dec4478bba815700a42238c1d09ce15cca05866517ee2bf460a8be90a0614fc46680ab17b115ce014844709c71b2c27144e78d964cd4271c00517ed111e23a86cb088e21d4a0586570e6e00145e88bf517c215cc5fc44478bda1a9459384e329ba2064408881f2376111c579962115f5111e3e7875304420d1415588b10ae21a8c9d287e1088e2f9a271caff1fa22fe2259caff17b6141428b4475a66a1a3c43a86210d960a04222c00515e900a63228029096633a46778c55124624946558ce5163e33b41d2c53f0d4a17b4332859b0d0a481c6348819102e207c3e787c70aee15d431895d90d3a07cc1d28475088a051437d87e10e8a088411181da896700a460380290c8a12cc6278c39178a314458f85ed0cca166c271960b0a06310a259cc0302e62c7c2f68c010d1212cc2738faf198d139e2f686650b36481c271c81123264a3c40c87cf103e1a242ba84492c5912ce2f68ca711da23ac64e859b22c2140c35b8c690a32200c58988190e7e139c0f987cf2aee58b2014c645005212cc6838cbf1a1a343c8b68cde896719140148c21096631045e28c6522da312a259c4e3096618b440c881f2c423092316d645240e199466e45738a0a11c446044e3896617b46828665240a206440b87930f521f1c66b86870a06137c4078387108251a42c9837f021a33dc5d98acf26b248ac64844b38bda2c7c3528cb511f623e465e868d0cca166c63492051032205c40f87cf0f8e12cc2bb86312bb21a7416281f509c655dc38182ab03b51256883910309723dfa014c573183e19142b98bed0a1e30641d486e922ce1fd482b83c50c5a465c1e18495111e24c42cd9183005200b48a880771e623264054941f19b6128c48745738c8a19d439c8bc50efe143c37883a90fea209c4d585930b361e640eb845118621ba444785728eff2f1434587e9187d19d633a8c1d17d2143c37888230dde4e24b2284fd2b360f143bf8cd28ceb1a2c58f85ed0cea143c378916128d6208c33786ef287e13f4acd83c519aa1dfe1d486e922cd19d62f6868b0cea1fa41a4877f193d19d633a8cb09263415c1e2862d0786125479885388c8b19146048c0718062f043078bf10a06301434184ac8ceb199451a46458cea191461344afa3760d142b884ae919b141c44789308c8b2f346108bef0bda2ff44668ff90c8a140c28b8bdf16061cdc4478d1b0cae1ff2322c6110a0a4df423888191c5e1e4c15688b506fe1e5c3224931a2ca461c25e844f1f42063476346758cea2f2c1a486e917da143c89b818720611ff631281e30b2119d634586750ffa17b43078bbd0a1e4584a35866f1891)) (q (ReplayFast.packedGroup 6 0x54ec416957127be374c29680828217183c28491a106361a2c1ff848d15ce042c26f81c308fe255c742837f00de23641a841c38c1e194416a850110f20d441bb8f3d021a21bc68c82590386579490c4377ab3620e40df82591a310d464498ae485ab224c56e4115a11214ca085c349082503468449308805700ac665860f022a2e64ad48892805700ac16a800b2c7a205428483ff2342566c98e86c10cbe195c24b81612ae2174c696803101a2597c0858b4e81a30ae40688a7f18f6578455f40d18d165a0c06842d58056089628491a124ea19442d0402b8056045628483ff2342566c9f6865f0cae045431596352cbe0144690816f82de2d3a08acbfd022a0c6c30195d31dc629d208ac31b01a32c5c2048a748057034404c802a81a314241ff94a5005618ac9328ae71b5a14bc19c8dd2805700ac056ccdd17421fcc59d402b8c1e1a2c18d889315c100660148119005600645e3402b803200a40158c651896310428480052c224c7461a874f18b900ae00c802900562f045de86f1104a1f1c41387cf103e4b34287850d0c0615d430786a72c2254ec39b888f0d72195c24b8161015a0454b108bc501a2137c40785930ad216346c8804f034e0e4a068d53b2c22235468d806f067203445514115aa76584446e8d1b00de0ce455380d1838a17c4156817c815b0fe4286959b0c0612145e1953b2abe058439b848b0f8e14342f58455178a02b433385a305aa203c24c8b75066e5402056c7370cae223c46e8d1b0ffa2c3ca5982ab11623a34225909e80df1cdc32f96112a761ae468d85470c06349c0e188c9243215f4adf402b805200640158bc10a1e1bc441387cf0a122eec2f784712c5a164c238806f0a0223546248d19097e598c6228551154501beaf59186805730dc61c88d1185230fc24684df0a021424acd88791a3230ec013802b0bfa19e4416888502360ce45b98259021a06fc79e40198052046401480d10032308428493ed0016566c5fe80052c8e4c74ab8839d022a01bc10f82ad015a2f7a037cac715ae2ac454a84df0d0e583a00cc0d10a124fb400c8c1d0d060d245f4861b2436208c8d1930480330344037860f044a0d2400c821f055a0dda00cc50927da2a4c1a4850927da0d4413a81730032587441191a3151a180c39b83f90cb60c7c10d85e70c4a0e948b68a96874b4fb454d435197c60d24345921d1046468c3eb8a8e844b14249f695a90692487441191a303e31f5c54840ad8a0202b4121411598de2ae434b8cac81a30344610811503e22e9424d8c1c83e32da40f8811597c22fc45b082c306924b3cb0e40d181a214241128ccb19da2ea4002810d0606584408a8501190508962848bfd091a089426f80052c224c741a8896f171a21e45d7435197fa1aa4161810d044a137c343848d0a1220040029611263a1d4449442258a12566c49a89e31a3200140159611263a046c64d8cff073a1d6a068c06f0c1e14241a880d1067254ec41682250692132441191a30fae093c5418a8481a3183c1d2868301a258ac1a488930992209c40f8b632c422d9a068c60f02e60d242648827049e10545cc8b830e9e14041f980d117451056307824f04ea00645ae43a58c1e0894b1583a5174e2ee467143a58d16224c5b5422584ea05cc1a48415180a00662f78349299e088c112847107e6183c345850f0de21bcc41380430f2634ac00c82c70da50d461a8860f049e2d7a1a8cc9f1726329c0f8c3490b7d02dea258635012e0fc4b2040198de2209c3e787990a1e1a2c2388451150e1bcc1d382b1003202da068c4711ad101be0378509183a30843418b0d0f0a2cdc5948b3f0de216fc4118ae923464fb43eb8a78815b490c915406f815a01bca9d96110d72591c5fe406f815a1424588806f165e2c845ac8b3b000a1d3c98e8b4a80df1424155835101a24fb403783a5068a31ec558800514621e5498e85a3191501be55c8c6f1942026c002850100dd034615580d103e217bc257847124a50d4666e8c9b197a001428085ef095e11c498e878d06ea33fa056c509162202b43018737092e058418d834906a21a0c2648893104e209441192cd0f8e468c3eb8ad927da10dc53a8a7710b60dfc40794390b262b1454a435196562d0420986f127da208cae78a7a86370d443e287850d163012056c50906360d24056843b27da12a426488271046468c3eb8a7514e2514c28083f308e235a454a44a9963a102453d443b8692104c2648827049e2b74570850107e611c43a78d6915c9104e5758b410b7e2ce2056cb2b164602b424d93ed15bd0c6e1a8822108264fb4155831b0e921fb43e291b90876143c5438c7e88772adc3b08c6a88270d4411082ab06361fb42098a870f8a105663b8b8b0b7e31fa209c3510f8a327c5c985bf194d0ede58c840914ed02b60568b14849f1a0c44941f18fe62e5a068c7f3171902b62048a72805302b45e58029076e0e1c1db8029015a189c36583ff0826105422394f11042063c32b8655120a06448d094ff025e147424094b1078200bc0f68c0717f6308c26f8187222a0cf419d843b049e08e469782d30b6a08740688fa720aa454c83a9185027e07c220acb3517f50ede0568029082a0264ad68bfb17ba14041db852f0a4a12a40c39134876f02646138bdd2b5a307c2f7846f07fe5994a7f83b72cbe566c29184a91a6e) (ReplayFast.packedGroup 6 0x1cc03a8315296e34640cd959b037e039c06780772ae208e4a7994a502ba17740b191a7096205cc13086b904b216f40fe80550412063c1b0827500910fee18185c88093092c0658d8d200634e402486ed05661c3c38683fa8413034422b91a72b36058c8c785dd0bc20574ac393c529e652c4299808900ee00ac37486b900ea52dc68c81bf2ae209642de805500e60c540739369015a10d42d38fd880ab123c2638055098a08242c444578056142437441b78a66135422b84d28093365c80180490ad649f437c87c3239a06dc7d8850b0a3119c65c88c1c8cdb3a1435684648843110456584211df5197e326865109a919167a18a3322f918b68b58f37094644fa2c6cf4522fe128c8a6441388262d820efc2290b1a09b20ddc1bb03be06ba2f3c6830d12305a2add0931d52431c7c5855b20d117265d58b688abf00ac6e986e9066a55e476c82870159131626384c48077157c01d45a78a16169675b8bea8b07104c5c0455f88921134759450b9c823a02270cde31f5204fc76643d58d361d0a16fc50b09c245bc1ea913c824b1d7c16f4003806a00cc00181251b55082e105858310c915467e18e631f9a157c021952887f70fec05e85508b1f1ee437e84e9008639c2285c3d70a1516369b48fb5053115f680d869b2041157e7e6869b1fa5146e2af851a84b7555c12d4575978a4eac6468bc28ad3020c6108471018502b62538c21000a02b4625451b8a363f722a8ce630c5e39da2a7cad304d9146e0a08ede8a170f441ec914689d7113475844e187a60f6c8a044b796d22b645b2886116cd011e02380431cfd12ce5b48bab16d512be7508f7d0ab64192255c27d1cfd12163618484894f0d24316402b81a200ac245c62729ae469c1ff81910a4611a2015c02b0d9600145b0402b8dce36fc015408587ae0c42015c02b031e034492380d1005606342c7830d094e1b2c25881730a3e148c7f580051fda122c2af83d709d242fc74987b5089a146a015c4a70d9600ac1ad833b000a0c342098fd680570c3425380d1117e1a443aa802b03264c8c770808500ee4b8428f8dcf1db20d9c14244a987ae13aa253c18701a21a4437285dd0a4e463a248cb17166e11c4591448b800a104a242c22d0c0a3b5c7f785e688b3444c25d8f8488ab0aac717443ba0b23a1a21bd0fb21860d9c84744159f8e39a47dd91e72919104e1818bf888130c0c60243f98d060c0c161834928be500a1dbc10d294d0e96485890705650dde25a84bd1f010d462f5854e866f4c6489842d5a1be43ac7048e9d05aa3de218dcf0f1c0e05ac87442db9a6a3bfa16ac40f0fcd0a166e88fde842b2e343ae8c8a801f003c55541c3854e2b0a0dec30d132106e61928ed882e31a2c285416f8c22166c142410b8d664e249be8aac81a3058c01440c3800a31ea041c005194101be312829e8057163c08e8073264500a60148119010600a400c802b00de030c28483ff2342566c1128161263a49cc32b81c327be55c42e98d2d021634640b780d11b061b8c2408195030a34a4642846d18fa06f20b7c2b918562a840078564821718ac28483ff2342566c1128d190cbe195c0b7965e810700ac5e0802b037200a400c802b0106042c28491a10cbe195c1d2410b80520064015808306a201bcab887390a1205848d084972b360ae41a8810b02e20854156809b1bea37ac28086bb11aa2c1c44295a31889085628482b9154629bc280834d055656ea0b8cc49154e2e4494e410b88b2233c6188aa1001e2ccc1bb8c2c813303643d2408380de0ce404180990c5636b428495ad294a14bc6e940838d16042c2848083234101be0378c5502e215d462882152c622c2210acc4f069a0aacad1949f189a20ac37a966916ee0d449f6833707664d3c29188e70bbe2312037c06f02e32054112406fac6206e42ba8bc70c5a48748db8605021601bc0b88214837300146254171904a1f1c3d485010a124684328817116fa2b6cad181b916f105c6411872b104a1ea441387cf0bde1404246810d1ace21040b88b0f081a22c2037c47f12ae3a141bf82d5069a2c3c03784df11b22c2a16ad21d104a20ac3d486f505aa2df456d95a300de2de216ac48d021a19dc25584df05b62c3a10acc3116e22c1426f845927fe4e848cc410b988e2c1c6248edd16ea0d3415587ba805700a408c8019005600a2061d63d067248b2015c0c30056308428491a107fe30743419683021608540418224842b14241ff91a1183a1a0cb41810b0cae197c1a883a516362c3453c85010bf5042e9f68ae709362ba2061c02b0a120ffc8d0959b0cae196c66c890d198a34643459683166e030c31596652b5a597cb2e83df090612dc0f1821529d100ae015810b0a1246849f6865f0cae0d4416a83a506362d1456383450ff10c6e18d83b685ab14241a881612342195c32f83a50a124fb415c84972b360b5453f8005263a070c1ce856485ab4fb4345968305a90e96acd83ff0c565994b2f805102de34621a8c50927da566c301847f12ae574ca9d8767072a2edc8fa42d585aa0d441bbc5fd11090d4642d840910ed0b561a484a90992137c41184a723461f5c54a41c38cb654bc2488534821700ac085850907fe4684112808315ce001418d8b4109362b8a085c02b0a124684328810b0b4249d2085c50923425294041810b0009020ea5285090672))) (q (q (ReplayFast.packedGroup 6 0x54a3f45418dd21b2c24944d78a720de4374833b09ee0c3415d8421219a02340b48ff11fd23fb47eb841309ae3f9c25181791d99135e00d86d91e6a542c236c5550cfd10861868473217e42dc85d8f0321723dbc1e884a31e2d0e9600287cd0b050de6374842105920de42b384f5276e3a0a1bcc01b0592002c37484f509ee0e9474191d50dae4edc2da83792259108637486cb08420c342028fd688431ba41a0822d09ee0c940b387550b6a21946aa860101521b5c31483a50aba42141364405800a104a1d7c9df13c2270c4ce864f136d091628b895e8343006ca85952d02d2024c04688f10489011e01c8fe91fda3ee402381f503410e9600d84f526c10de62ac82fa815b00144db408b811602b44fa424585da091202bc40916c5000e02b800285fb11fc210419d881e067214ac6e718410186247806080b307fc02c41d185160bf20dac4b910cd002600489fe833b03643f340f3879a0672030c37908090166180876a809f05ac6a5401b8bc2196c27d80590a42016400d852709ae15ac028804f009a150c0304059803615ac028804f009a195432d85430f46016428e852300c317cc2cc40598bb6006c02585e100a211b432d86550f4615ac02685410a86016428f85f3123e245c48c88ef0b2e06d202cc01b0cb619543d1806500d213cc29c401b875e006c28f85211abd006e284801b2a5e016400d852719e2151c6b9865d067a0cec03080eb03a2476c17d40618bc617542c4863c80b3006c28393c48037353400d81470cb6195426a801b052a15042a1854518ae26841e280590b6a317c03040598bc61754a52854705de2d0a00dc2950a7219542a1854519e2151c02c801b13420aec9fc83bf00f63ad202cc6550bb601640798c930dca1ba202cc65b0caa135402c85db0bc6175419e833b047209b40e382e501e652642dc862d0dd21b941af8275299617242a08a3d0b660e946a445b98bb617842a085430a8a541c2dc846300ee4b9a079c65b0caa1354079837f0a8615144d083c524f10a5645b86470cba151c14a46478a0e4e9c9ed463d8a82150c2da8a611ade3072316c62d040607dc6b0462d9ada07d46b245c981e60f441e98d808b6703cc1bf8b568a8f151c2a281671a21169e1a78e6e8b130b94136457f81fe182a2bac02100ca045a2b5c06900ce16ca2afc0f705f5152e2bf85b48a17196417d432f816a0cba262d3911a7d12de7d18d92896701e42dd44af8cfe345a1fdc3fb113512ae60e8a6514ce280c254c68312a111ce7cb8a0888af288c3418a268877403473b902129ca378221bcfc70c5e3ffa1fdc62f14b10d86899912b0d36431a19cc8731ce5073e316862f0b19009e01381ce862b0b642a5427b8f7e05ac13d42f5a0263b6c0b58dd885db150c1ff938e85d70bac3648a5485d7363c51d42d58d363072056c0ad087509fe48e87eb121d09e613e82791cc1077e0ef917080ab0c3402a422581c618f20ddc3d907a2454a02ac055005606ec0b181fd867249d20f1c325067106ee02a802b03fa4a4c11281e3032e065401580550c0a03440c185090d8249ccacd8653114e11cc32f85e51a420f8432381bb077d07f60c381e380aa00acb088509294a14dca5886e280ab058c02a818300560cec7fa40559b7e09fc0fe805503c50a6e885844d1d4501560ca80d1005612c40b990c31f123c8c02a87eb0e521ef414d82592b0e4f1214dc0eb0962148429284d3222a443c2548d7b2bcd09fea5481e39b7e078a132d0ed1e2605ac70541fd9b7e07f212cd11b1c3205ac79141fd84b200ac0fe425983c6314c01589908413314c4c841fd830e10da0f1c02b1fe9077e3179184827b04f449541b785d6077a0d3cde7212e417c13f8e9083370b6484041819e0a05ac6fe412b9e0637ec0b590bc81e333c4b2e8d2481cf103414640ad84f212aa045d0b5095e420a02ac14100a902269eb84d280ab04f476740499fda1a6c7eb402b81a2123c015958708ae469c8c781630bae5294024808906720cec35c80550a5e14b40c3818503061354269830d0d021a4c1d094ff237a0bfca8783c7015a0a9404580e71dee333c5fb40e7882616941fd8c1d01221404238862c81170c34045831b05aa382406c90de8117160420985a50b1a186c04585011da6039c1a48c3081cf3c845ec40ad8bba4da40568c6111b615d444984b681173cb40b58e2080ab034422b816300565294024808906761ae419c815d231e17842ee959b234e561c6ef80e709de13c429481bf0116157c943825503220a149a682ed00aa169a045c0d108ae058c01594a50092022419c918f0bba179405d808b0096064468c8ed9034e0a6c056408b8092034422b8163005652940448339231e02ec6e791a70676561c073852904be15a4acd81bf09e213bc35c85dd0bca175c045873b025618bc76c93691619022e045818101e104ae7ce82f5267a0d82073c0d108ae058c01594a50092022419d86b90672463c2ee85e52b0e123c29981b7061a3e4c026812b031a063c1428d191db2160412c80ad053e0a8c67d81e30e7612cc1a48303179102268c785d71ba614b40c196130dd101260688457231e17842ee85e50bae058cac3802b278a53cca5b95710112346403a807301ce0c5402482710f4e0bd499e836104c9012601580d108ae561c9e294b10a661ba48c785e10112) (ReplayFast.packedGroup 6 0x1b5c1cb80c70b76130401785b703d24854045912d0bd20b3c845906f079e510c34d8670859f0b3c023408ba19a022a2a8c01b0db237922a7cee52b61151e4328262895754b4af1839c84a754b41cb807700fa0fa415f8252882b02d425542b39fea0cc413cc30d08e63f920a9c3cf211641bc1ed820102a6105413c82b2809301247f344e380ee0e7a08dc11b023a00b4271438390220d3c1c1454187fe4ae228dd52d27c2138e03d8396895b260434189750c3612b426bc16312e110de221897111ca10da257d24d2436186c5f34493a6824df2223c4df16aa0c047a8443b930e145c4ad4245848a2f1221bc975077625f21d2c60f0f1e50fa145c6850841042e8d6801b01c21eba00ac015051500ae34584ac802b042c01581470a7200540b183a50051108630695fa874b007437440158a72135c22384d7002a00ac29c814701f252944068493168e0e940b4808d288641bc34d83cfa97a40921d2c4fd0cca582c40d872d0a9e13042d9800523222a42171c60f08da4cc4a1f42b7ac8a4df463a42478d96091a015c02b05170b8c29c422b800a26d20d5c005136500ae015810b8a72138c374406d80aa0332023c6e90d961d5a015c0150a72135c0238163005600a4691801b0052123c00584fd0dd200743488a51117e122caea812d031e063437283a1209e2c9c2e991b5191241740368ff319d606ac15286330fe21fbc3ed86ef287e1724acb8c1880db417401486e9117e13f404b873d00da4cfca1f406d80da2c02024c5891fe1011e00d84d7002a14e4374810b0962123c00e869114a2011c00584031592040c75a952d0afe05a4985807b027202341e786db06be11a41df92df0516012419e825280933bb401c82df0472012400291f9056e1544317857d203624443a140499fa63bb401c82df000a0abc2c787070875011e00a85390dd2042c00e84d7008e1d54afa8eb5270610dc25785e0808f0c3428d80150a721ba4085801d0962157419d857f1d6a3fcc0248fd700e6011a085c0150a721ba426b810b0456002c1d28755057615042ed854720ba4d3c8da856d0ba6176421045478a8e3ffa2edc6e90eaa002c21b854720ba46d42b684af0bb23f2a2a3cf6302f240ba210d1cb106d0e9600d80150a72135c085822b00161ba436c835f05763914a96950b006202342a0906f01ba18bc845828b25be41749a7825d867a4332115c33b061a0aec2108547074a3f5a085c01b002a14e437484d709fa097400582c90a9e1d5426084f509ee2b2436b810b04561ddc77282b905f63d5c0d688368457006c3748437095e499c1198fcb0455042e00d8aaf0dd21d542ea85db0b363fcc194912d021618242b691cb106e3f2a2a7c01b0592002c37486d92ca90b3e2ea85db0b36042a12ec0150a721ba426b82bb0aba1d5416785e104ba0d0493190cd2aba094a12ec6e90eaa178427b854f04ba498c2578fe68a9f0c340028413056d12be002834b15e9097600d822d064e095412e8d2f2bee499c2a786d7095d178618684730baa176c2cd8fe28bb7001452345d5800a292a167c75502ce13dc27a94f30e7a55c49ed822d00ee01d47b38e7d078607ac1be8d11046a0b3c679455d803613dc27a86e90db61b641958c5306b2198433f92130572094a1fdc3fb2115135e4178538871b1a4c1c68d1d28ad05be0b78a37245627ba18cc3ff063112ce1a48970808f3fac3178fc5192635f40234437886e3fda023ceed008d091e1238811232639bc07d4487816a3f120e8c1d110460ebe377824683a3285c3788a1a81f7183c236921a8127145495d4015802a14e407d809305c503ee0a3848f09aa134c34983e319ce16ea049c0150a721664a52800b01264d3c07d862707fe0344b3a846907c64dfca52800b059213d49f091d50965042e26b80b503a2042c1c7c0051499074640c88170f9e1f1c3198613140a27ec40789fc81f703ec098c163003103ee365814727c201ec03c80730b764b9c3aa8c670261024e00d85b50faa1a3c07d401589fa005429c816301260e3c37486cb117e07421c7c5390056002c69186e90d222944245953d05fe174c0ec429d8992493460b409382c600a414e85930aba13f41d78d770c1e260c04993670ad5024e1d7898312e617b42b58819102e1f3c3e3944712ea56b42438979101e34ca00ac01b002a14e4247859914a2007410583e3071e0f3c36d835f01fe3ad40b495f90faa024c04686010b6e34f21e7c75529ae55ca1c7c4f71d6a0e3c1e745c9800a336a2dcc00518f116ce0028bd08b331ba429c4597a44e511a2c4c17b1ccd160e50b8471142915aeb05866f0cca26ca2aecc1d132e27644d8864f1379151ea79857f2199151628a851317c5150e28a8ca689af30745298a651492193c51c446d8d061a2c52a438f80361b6c36c832b199a11b433042e38dd20a76365814c83a300144ae89891362145c4da41a1855626c200ac5390dd20de426b801509ea13dca968e45057606843aa85b510ca541c619934f1ed23f9c97390cd19464ebc14c41a180360aeca96800b0dd21b2c36c86611a260234098d0cd0925005600d84d700160b4c29c83790dd21b2c19e8239269e16d47a387d50d1e18843aa813109c20d7c11484f509ee4f6c0d082e323aa34bc01c92e705c236bc14e838f03a2092c1e385412116510c0ff86f9000a)) (q (ReplayFast.packedGroup 6 0x550c017415b892a0ddc22c402f94a258cc75a802f2622286a015d06d01c64cd423796331d6a02cc512802b02b6033207cccb905562cb2015c02b183903ce0078523002a4cd4240847f090646aca788d9901e603e41ac952d180e0f0498840f9a9ce02cc51240f38c4e4cd48d5878b29e236641ff84fd02de064ca96816906be0e5c1e080f90522033421680391eca3f5415882af204e4064b2680f2832746aca788d99266a11bc18b906d29ce02cc0ad873882df189c99a91ab0f1611bc27e816f2a5a05a41cb80f9144615f4b268cc682df30748d594f11b324cd420d906d29ce4334015415b8cca17b44a0960b10321f3c8268630805728144a08454802b00540158982802b141c0ad80d10056003c291801500aa348c61385e708de13f40b18bdd17f64adc5f68ff5200232cc19e818f104e134c3c9881f074253fc1ba8c23269e33d4b0b8c1e802b056c02a80d10056003c2378d2302c62f7461380150bce05bcb3292b70742486c413881f1846307c1458c1882df309c6118c1f183217bc2cd8bcb2c5a4ac49fa87ec82b700ac512800f0a46056c7fa834f265a40020adc02b184d03ee92480b280eb31ac28a8a3a809314448c140478a26150a017c0e3016500ae283802b001e148c27e802f008e58cc4c284ad03a224da023c047009220448c9848f08de0eec2b585e700ea058c21b4075819a2d4414e402f8056003c29184fd01f6123c0ad816f00aa58cc0e88eb500da0ebc269865f09aa40cc1ef94ff0d2612241df845300ea00bca8290d482df13f421690311fea054c40c88110f26207c3e7919302de348c0b185e7067a064c39c8349095d064e237860f1c5e0a741528343094e064c0c681b682df58cc24781d11d6a4cb422b8a2309a613541ef8693077e0334a9685ed142e13040b7419389a608940c9415b81f600ac007852309fa056c42e8055091e0eec23785e7019a183c71793bf054a0d0c0de415b891e0eec24185e702b603340b18bc711ca30520adc48f077611bc2f6860f02b6058ca1f881910221f3c8c98635053a0a941a184a7190203c20adc48f0776056ca1f88112326169c14e415b8c1e17b424783bb08de05940f086652c16206440887cf232618d414e82a5068613040ad930b1321056e15284d302b6117422d921508290786307846f1446056c0a38eb51fea01e4717932d06520cc49018b912bae4c2c0d6415b89a6117405940fb984200ac007852309fa056cb1980fb00aa078207dd63300ee582c40c87cf0bda11bc0f08d23163e18c4a24859317fa2f7c5f78a9f01f61e5c1d98cfe83c30744513415b891e11bc27e83bb02b507460718eb50165056e5ef8c2501f7230460d402b8a0e003c291846f09fa03ec023815b03a201246bb8811232600ac4cb89bd128a26c460e949f0de2290426f8961134e271c88a816307fe3d3419e402b808e01244089193102e1f1c40c87cf1aee183c90e863506860a940f0816300562604223897883c30d9c49f893d16aa251a0e8c0fb1309056e07d804709fa26140ad80491aee0e0a0adc9bd13620d3c345866f2c1903ee27e80d10b1216640e884fd001e03442c485990a46033421684f504f2034415d943f1022464c07d83430bda11bc30788190f9e18d415288170f8e0b8c123848308da0fa42608695082a08ccaeb81e10b0e34c417586650b923d940ad83010d4212e412589ea8b93203435e459981a2003c29182bb0b1f3fd4996857e875f17b423785932c5a0ebc3f74589801e03442919031204e302425c940e8aff40c42b68f6481c7038c973457d857602cc73693108adb05e4800456b933a276c4ef88c113a9006e00d912c8ac7006cb2e456180364d822aec01b1a5d092600d824884a3006c12845518036543229cc01b2689146e00d95d48247006c091408f8036023a271c01b2861138600d95528957006c93344878036478221dc01b249d10be00d9426880b006c9c643fb803648820a8c01b02a10fa600d8ac88513006c144429380360a4a081c01b02050de600d942885af006ca1642cf803650aa15bc01b085d097600d866084a717b4b16424b8c1e3f6a007c507001d091616b943e82a74e24a1f8c1c82370d3c5a940778cca19bc66e40158c1e1854680400f89fa00541bf800f0b321b2ca7f85390456011c02488190f2600146f88076811709144e7402b936226b44c4860f005501de4c989b1116a267a024c6b50ad64c3a023c5ed0bee265a01bc43b132d003e00a859929fe294406885990a720054a7f84fd09ee13d4b3a808b001e54b41cb807700f60fa49ed92e71d6a3bb4270824b006e12ac19d94ab1fe23fcc7eb8fed1b6a353c7a94037867a09741298046801f00542cc853909ee13d408d94ff14a213f4b3a808b06f22dec36582bb001e00dc1a082b70a72054c02442b7a46e4b9c3148d6309c5054e1868539080a510a024c5e1008d00dea7f84f72cea498c91b830d1fae0124239400f803653fcb3a808b14a20aec2708b7b02ce1b2c1bf8ac90592130436b9571090e44b42f486090ac60bec01b93a70eee031c90a8daf04960b3c510908b20de0f3c06e83fb14fa367c1ed82b702a64aa4007881907e64dea243c31724c648dc02482b9090e1ce208dc6db0aa233342b0867e8117006ca7f8a510d96051c28d811b101a4f84564816700f601e4039868f0db2) (q (ReplayFast.packedGroup 6 0x5cc03280630096019c034847d0916391c0cc83130a6a0f3c8379443000a1a6c48944a79206405425d8f6088db2164236448b82e6122a236c46d092b0194031951288db019401081171062007c026804b00c602a42368d50891711f447e8511124d120e07488a28903048c17c446d8a3e02ca0b4c021003e05cc0b4804b009a3fc4192948688bf20c4281884888bb0d6c00c445b8a5e014402691830cfa459a153cddd10d60a9c44144518556356a222c35909a22d342554439a252112c892443389d64552215c2ab110100f6a6d87ed007910a648d859b123d108e028804b009a3e3c2268e5a88231eb43e58918820b04145448168807700ec41d43f58d06519c26443af854e254a0e1c1c3167d0e2e1d78bc4870f0aac4ac4375870e0e2c02a897f071601540b1837487170e2c11086e7266a46ac40a80d112ee25f44bc89811292137c45d438b87160a821c1c05512fd0dd64ac897113021fcc4b3434580aa259a110c62707060884150c0d112fd08861c3862705420fd411086cb068908861558220868b11148d580d112b108862f686a90c2608841a28411240a18ec31f83751cbe02bc3b687cf0fc222c41f8921e8823088430986a9103220443a987cf237654fc4588571015e11bc50343f5871603444c143a78016344c12e438b8c4e0e0e24592708543058c3658bbf000a46ac0688970851b01544b8426180aa2602058c4712c5a2a1c2288201074e02c205bc60f0be20ab410f94db107a1fb405b4099881a02620e8c34f068e30d20cdc1ff040618ca0acc34f1799053e15c801282071a649ca8691020502e61eb81450df501e602a8958804f0b4c02a40139faa004c7b6801781fe060c34c40139faa005c85380b903a23a440ac8079215a004c0138f01027603d40a78df9278a42c46c4888f2145009e03c801705a214c2009c261088601e48568017214e07440ac8e910172004c84e8045006a04ec07a814f1bf20394a9593c5004e108c219840708d242c441a85df02ee0f741b98e25059e07bc25887a507061abc1ec81c9216640ec22c819a83a3005c484819f0a8215440cf845f002642741ee801700f210e4a7f40b98026427400b952f1e0201e4856849f21520f9c05c81850aa224240cf862b2a4e0fd421c888a817354bc78090b1002e429c74881591b12428c009909d2a5e3c0403c90ad093e42a41f3801706e602e425891f529ed02e6a978f0121623a440bb8017214e11349d687ea80f354bc7808013213a005c8538521216242a425c83d700f23a440ac817707561fac851872529fe1e24203954480f342c4a978f01214e037c0c285511212067c6fc862b0886354c03c840720f2549a03cc3d7097203d409d84790f421c8c093401386fe54bc009964f0a421592009d52f1e0204ec00b90a700f2074400985511bf2354c02790ad0a4242c414690a88027005c85381d100f20f44748815908f21e843ce87810e1a0e2c00980b902ee42c20e8c443033e3a4422690b0829f05ac9c3952480f3101c20682a0802f03b42958525216242a4856813f0972074484e849d07a601e4780814f2586005c266840708220a869e28df883a342c429590a90972149485682a106e654bc780807907b610ac8598df9085215ec0b584e103a205cc0bb88691d2110ae21593c4854342c429590a90a4a42b485183cd00f20986a978f00829f05cc15040798972127c07a80790e3a05dc0b58e910aa237e203cc49f0759009e0aa908102923db40ab90a9029e3c0403c80e51d2209848538525215a42c424f817709720e0c3f582d90e4240ec38b802684c301ec03c81491eda055c854814f1e02055409c80e51d2205641eb826121460eac8584261a1523c04130849f2c9e42b421893ce84c30f5c0ac803521023db4029845b20761174013cd3f05a6423c8e98261004d11761eb90810e3249f425b8203041642ca22dc0f527d60b64b25428d89720a3222cc21718e1115622a8e9b21ba112c86b445588aa3a542248e9688ab113474441bd837a3dca223c827104a1f3c3e3863113ae1a7221bc6890da9091e123855a885b2afc4f485151565106e24f84e8882b12f425a8f9a877746ac00383b7801e14d21d7c59b0b2a316a1c1c4c50fd50dde026906a86eb0d146708e5e844f1d343e7822685d717bca2342e38c1a3f02159d2a3033d0a761568a8c841b0c0c5d641a98352081410694448533199434193be8523003c29942798a7a168c2e8424b8b3637fa123c29903c350540f0422791a605f60d8817c844b4ccc156925c83c3129c58141d1827e03d43f5849f29a906f625d84b921ad064e332947a82df20d4ab692da8297003c0a5815f800e03320a5c00f20c6422428e84dd09fa052c22b815f019a50fc51188170f8e089c2c9826305660afa0afc0cd048e289a0a5cd590b1d03ce1a79000806332dc53480308117288c1a98bc8806f0aac6b5400f8a12003a017c2c3076d00ae1a385fa802b4a9c264400f801e005401580f30a46502c99a84fd006e057c0a58959130625fc593802f0115057e0078523002a00ac07980290d2254f494c4037a81611bc23f91ab01a2052c4ac89830cca00dc2fa897e8297277460e898d0a2e258a079c52328160d6c73c94f102be55548308ffd02964e0c4c8402f8556166c6c2402b8a0e03cc0078523002a4cd427e802b2a5a) (ReplayFast.packedGroup 6 0x1f1cb33896680bb1b9c0564011808a07ec16c828f021e017438c80110139116e33583490606230a222c525001d10ce0028cd0885f2604181896686d3168c15685eb0e5e06c417b830106d21de43e790c1278110ae19982c90d3d1046334866b0cce2e6a204d39d2952003a1d4c97b12fe26044b984bf12e90306060811917950c6604d8fce81832f241d4840909622ef431486dd0d1e502c0e0814b2a5a14942a083190782030483c43a98812104422184b10c521b743478bc50752459c1e19057281a4edc8ce441188121444a058a1288134b245e0414f855a053a1a8c16700cd02de8db80b7061a1604203840906a2100c5b794a909850d4605b840706a110262038fe506a3001420140b7816e46dc02a840708060d44208834f08422f2416185bf2b0e10243ac44119446126c509435180aa2824ac38b6b069e1324412882b0f8e1bd459e836b00ae2b64407962b0b362d9a05bc4110ca6342c005805506ca10bc19a94a5061a101c1a88b6b016e043478184730b4a145478f43518822194c685800b068619e419a822d0c0a4de41a8842116c90d4602a8a1c815f18441a8406f815e01ba214c7cf0f2617bc20c8635012e0a949b54423985a126c5c24403816e100a208c335297d100e08c8bfc879f433c1a386fe816f2f4428683cf0806104434180b715224fb45ba83490992208c8d1842315c210bc5c7896b0c1e0154507887f2b0e58ac39a8b990b9e2e72211c6830c1e0aac4b5805510fe283a05bc50d0c0602dc5df44118c062dac62493ed016e2af2201cbd10a1a180c2018411189202dc55e842316721f44ac395a8884758ac7608cd488231044201c2d306920d3c515805513110f3e286860f0c06351420183cf080614343018d450c1e26cc02a8a4b069e21fc1b68c8f2b521dd466a935b232622cc64f440388062fe428686031a8a25dc34182ad054a015421189e9148a283c40983030fa5108e15682ab069e132441586f526da2a145708b9b04520cd49bc44038a1a180c6a288a108060ab44a78a85157a01544f48421869e1046264919526d9100e28686031a8a2fe430783cf8d0625dc02a887f143100f6307803c87770c0c1a394050af10ede2608638874f19949049620872709d41b24377861a513c9fd412193a204821aac333112a4714189c5230a4e147c14842fd900a0bf2082c2ab0025006600c810485f300641d342ed80320eda166c01907750a4600c829080630064018414b8032052a007c019001d0af600c878681e3006407842a780320b32143c019050d09de00c8c84848b006469842378032119a0d1c0191155066e00c840282df006468c416980320e4a098c019110901fe00c8d1e80d30064689406780323442032c0191a11018e00c94e080a3006411b404d80323302025c0190fc9009600c8ca88047006403f401f8cca17b435a88170f8e20643e7881f0a7e18342cd8b1310061a1435195d9003e066c318814507e255dc3f0870304ee068c0ed40218a06286200fc60d0b361084a398630803304c400c86e7004900660268831003e008c426805500960144010846511de246c098806300ce00641998357057a10ac5eb404d8262012c028802108ca008c00f8831009a0194423806900a90196032883100aa04c4025805100421194011804d00d300640b4833302b50196025805100421194011801f00ca018c033806910ae11f4010801f00a2012c42981691d7e137c4244169804620e2098c04b00a200842328023003e20c4032806300ce01a445c813101a22134423885510ae05bc37888230dde582c3378848826320c4011801f00960144010846500ca018c03380690f5a05a4098884d1232015400c845d088a391c21484c1057a0a9c7884169809601440108465114504c645c8023000e1eb400f802100a2012c0988855109e05bc1d4803b02d245642388507108905a601080510096108c25c8432826320c4011804b00a2008423281308047014402684d3003e008c0b48847004220c4028804b1092561c07488450a3e140401d416980423a12011c7cb00450096028802100961194241402380960134418857506ee0144010846500aa0194011802500ce01a41899587091e228c1cb84db01d21964349851f0dd20be417d85bb27da1aec9ab402182d200820b7c01f08bd05a6418806300d2058c01483772b0e123c28e91a109110086421801f82e6018c028801f08da0084742824502de0bb40b4852500a2013426988e3106200940348575072e240c280864482d309140b442ed848a0084742846d08b605a2122c02100a2012c30b801f1062018c0288173004205bc0548d2d1d0a012caad804d08da134c0128069048a246c49388e305da101448c88810aea0e5c48183550a0210441e78d511cd6128428485f912411046292852f280d0916028801f02e60084031816f1d0a11b4418804d0a2623a448a8501048a14947c8915f097a3e62122c46d00a2012c0268f59079d0086010849502d100862538051009a11b42698831091604640108bd311de246c208892108e21414460891e80430144026846d09a6122c08c851111ee12ac41884a711c214140128023003e00843cd8445048a21ea255c01f00425542253c17300ca018c28384ab033215d4028804d08da134c0258f5f079e51fc24f84a689570144026846d09a6))))) (q (q (q (ReplayFast.packedGroup 6 0xeacaa2965322110006a0b837922420004100801280973fd40aa804b1f11013e016800d004e004488a81551f12068c79180f5027600d402283110dda127c38f911b034a003c025d11f235205e406f8cbb21f500b6006802702aa3e240d18f2301ea00d4861813d002244540aa8f8903463c8c09d802d262613a402587b4804f004488a81551f12068c79180f50276017c1eb83d307b60924887910122423fd415e90c3024e1c9c39087650e2e009c96b8d3f09ca0c22013d48b1c5a109c12c400d802244540aa8f8903463c8c04f9109001a1c8c9f4400d8f423fd4008911503463c8c013804f093e446c0068525221d00362378011222a027c88483cd001a11e423d801508ca1504484409f802244540d18f23004e013c24f911b262653fc20384270862443c70c83d7014a03ac38387a1013e11e47538443033d03ae0aa8f8903463c8c3918c94814b068c008804f222a3c8c24f80ea809f05547c481a31e4603d409d81110e2a012e38f8c94804f00440aa864080233fd40aa8f8903463c8c09d8035008a055c2958521221e447c88d8027235205e406f90fb121215440cf8c93052e386412c84430026419c06c840f009e07cc3d2910107960f648849121282e1eac8619047047a0042013c02702aa3e240d18f151e45009e0aa8f8903463c8c07a813b03ee009c0fb81970a42446c88f852b221e055c0d18f23094a44041f380230096140c12c8055030a4f14a9586c501fa3a9c05281c70026096c22680f88097055c0fb819703463c8c290911b094a44041f3802303de447c295910f02aa3e2409d8035008a043c0c28ea701aa113433d8d891c3244249e2952b0d5e101c0e487a500964b5a0fbc9370a42055c0d191cf04b1009e08880270225068ea978ff482ab005c7fa40eb801e446a016d0c303f600b482340a19e46149488d825929b100b686181f503fe080c833908f005a4482025c21722420f64295910e8003443c70c80d902aa03ac000912108b208dc0d191092202445420682f3223d00063c1910f1c32036402582130002411c135911527164ecc7c440019c32443c0258213014207dc00040a1814244220fbc2e906150286389910f1c32055400695c902e60614a7c8ea6801b110c225819f1d4d00063c1870901b23c8c1e383e107ba4454880931302861034000839109da02842a4800d0472534c37581f720cd09ae1e383e107ce44248808371081a0e12124c3cd07a644241b99100805b4f74016824884a71a4c27941ab831a0aea0d4c16b1e563b440bb8e4e824343e47be81771d4103062b790f2815b41ec97740a5850e08a4303893b04d602940e38022802b02b44c18975051e03040908015013a209c41187cf0dde12fc12995ed0b2626bc1d9824112d5005604e88230dde57b400a894e8243030409089b2818303044c24121835257b2060c0c106264cd44be8975015a25dc09089dd0b3619a430885ef288e45b43f889c10fb61f1c348848f05e1048614780ad018213f4189933512ea0fcc4bb81210356184433788c105b2164caf685f5289220644ac8955257e0d6430083b3067610a216cc97512ee09462f785972bd906ae4e489cb11822712090c5492b160482060c0c1015a27740608975051e101c12884ff2bda20643c988b506fe0b6436581aa85b345dcaf49633000e4f84a034251936603064bb8975015a094414786cb0182230400295e9266a001ca1989ba81830304af489c1000e50ca128c4ff018257a499a89d313810306365822a815b046404bc0c112ea0a3c12889b30a1220b44e4853d13be1a9c1f986110bde0e240568417012e00f404e8955104e18143e787e10c6a086c3b14279807a2552056c0ad0f1909460608975051e14241288279105a0ea41f985ef12e200f404e88270f261f3c20c84bf150e025c54a82a50909094613c86830c2217bc20384fd105a0ea416c800b12e200f404e8827104a1f3cac987c70c622a1cb38896d152a27441528959233218149b595910c4a137412893c505210b6627e83a9105a184401e809d115e0b621d4c82d0752190c01e8349285e2a521d4c00b075109e602e91c508b9030608c80c112ea0a3c13c8679087e11764e6874f136d10fe33c800b007a02741d4882712e21f3c19a84bf15290ea61a4942f135e126c4b64279818219e420389df013a209c3e783a881831424060414f807a253a060c98112ea184414780c1029e09e48db8425849e259a13cc03d1291053e1f986110bde0174360931d0c0a2524354821f04f10306212805d0d82181421f898f129603040a7443f80ba4c74199843f08ba04644e6445d8eba259a21fc6c10c0a2522212c03d12923ecc4b842d993163ecc54a427984f225ea147c47112e909069f981a9902202b68c9809d83520c5c04e80ad0d1225f40b18937116658dc4ba40ad8c1e02b490d409d8c1e35dc04e921a835325c41a484c9130102761a784d7126d00f64c080158be20ab43418015007a10941a6809d12b100562d1897b051e164c34185f1055a183c90c81b1002a12cc90d88270e9a090410f8970802b0a3c2cd85a30b261a0c156823912f625f41aa92191f3a10bc10280150fee0d0c5a889590352586cabd428f851e12cc14c8982851f260c14c80ad82c62d4204ec791130625c42f882ad0d0610941a1861f0be20ab4341843f0fe2) (ReplayFast.packedGroup 6 0x50c3aa85bb0371099e6fa8e351c7a107c16a41b983723ae41339126837306e413383671d15099e02a823d82f611ca0dcd13306c2340c849414380aa0c6c78690db1d323814871907d025611340a183d718a61d5473e90c70b7605ec13e90eb140a280c2d78df6833b015406285272b3652a437386cb033203b406f90912a3a018c00695c901ca04ac19d834118a60c9c3aa8e7d06a207ac464839b047a100409385b881cb03946ea413b82ee11ca072c5030825031606294a904cd031608c80552b92066407690912a3a003406f80cf01ca047406240e580aa4244a8e93350b76003460e82830676579a062d3350b76067402a80010c320cec629906d253253c409a80c507861dc407284730b4a05e40dc40e5827603d401a845501ca0294652859d1255099e02a9091033203b4ae4951d266a16ec03185210b5a033212dce0f02d63c6212cc3d7089a37da0f7c1ef211909261b38336847b181c1fb423b834e27d211bd1171e3e05ac70a4203828a050479e41fd9d7a394c7568e7b062a3b120fbc5d31de5003602a800c83e744c40bb8ea883df37ac0b58ef883cf0f240cf40e5a1be3a747bc81e721b1019e0f981ef030e04dc00085272b3614bc84880e5045a1ffc9e28365090e2b2c463806683e707bc09b8001278a1b6c1fd41ef826e4f14133931480cf019c39b41e5983a3eac5b5419da33a18dc60e406782ce019c27a959a826f04dc24286e90001056e4e8949b183904de76b81f301a61b6400040d39dae1b740f983131fde0d6c06980ff231e04da069ced70dba12140f9822d06260d6c134946d1fde24ecacd926303ca07bc296852f12124244a8e84690b7a0e6480392df077e034c092c01112fd034e09282df1b2a3964069815b024e08720add11d221a3e1c70b819d1d49034e069815b217a4444027911883df3b5c24281f3045a09a4a36893b06b60d0c93181e504de0c5c0f781230522040486681f71fe6084413941f78b264b7c229873883df1b7418981b1014207ba0f9d261262907be4bd898312ee16ac4b941c9837a07220d9cd83088225a44ca894d036652a4a8e95c903aa23cc82590510b0a3bba0dec1bd280d07268c08f4102d654ac71c41c78846321a0e1cd8317a106fe0228f5c837b127cb1c41b988723aaa09ec1bf072e0f9429841278a0a15ca06dc05f09f5035e06d80d71c6502769cd809c822702ecb088bd08177101c05d93c50a6e02ec20394b08177049c08986050d821b1c19a84070056015498e952d1c8a0e740dc8501027a547484894d101760134a0340bb8c0a02ec93941b98056015409386e32882104c13241a3941e0c0c525413d8dc6049e01594a48227044c20381270136571401594a9013614042039397263a00ac02a825921220e7ca8e81e31b0611d46de8e2b0a56345471c85a91b9a0f4c25c81790759049e0898501080e00ac02a9571024e52a44f48119157e0d3c00081e308e9049e01594a5080e55c449c8113a05a044c04d802b00aa52a409389e926722792093d02d0226049c0158055013649d41928407263a42441cf951d03aa52a454a944125ee24cc6a08119069e2afa093c02b03f9044e2038e3f205900ae08986c5066600ac08893ed154a4bac617809b263a3164acd839d188e0e242809009272e389a015c1110226002c36085d70d8a0ccc9f6813d0346049c01541a382322b52015c13d0222044c00586c125d60e8c64b8cd914ce1404015413d8222044c00586c10bae1b1419992eb27da04f4555918f00522f4c46b8a38827b002c36085d7231e044408992eb27da4c7409e8a952b360e7497b8aba827b1b1419981130052044498e81a314b614f410f811301361b1419980290692044400586c10bd2174c97593ed263a068c52983230279068e1a488d70bf61404662413d9492290c2808389047636b47134111827a044408992eb27da068c97586c50666566c98e839d00161b042eb918f0372183c08881130bd24fb454a92f7157a2a8cad485a30cce0d2490e942f088e11bc9cb8d828373002c36093ed03720e8c54f41b9827a044408992eb27da068e1568319002655c42db95c927c224e209ec6c50666044c014800b29761b02088c11300161b042eb86c506660444093d18f00510446975800b0d82175c088918f17a5047e10f83ce8223044497593ed053a2f7c307868b10fe2852089d2eb27da25fc089894d007a04444ce4113822225fc9f6931d130a027401e882712aa2a5452f894e8223002c1d186c0821f25641c383ae81fb0cfc00040f9972a10dc5d840d381f2034ca9140f99d0e035c6d240eb856a070a06ac1430835029608f81bc814306e46e9409f831a4b8a02fc51d0889016e3738568809f05141ea404b80422892016cb010a062bd2013ce1f1b4e05dc6e24011802a25ca006d4ad033100067fa8001001a3a9c06a910f00b6004488a81551f12068c79180f5027619048d481a50e521ef420d8525223500362a880011c32016c06c910f002244540d181551f123c8c07a86410141000600881550c820034008911502aa3e240d18f2301ea04ec013802d009e07bc00084e90f6e1c5c08982d329023fd2000c04f005a003401380eb0f42004488a81551f12068c79180f52626127c88d804b034a1c940078525223e443c02f8ea7030a000202fc011222a068c79181551f12)) (q (ReplayFast.packedGroup 6 0x74c0504101a98604040508123052104ae15b94b081bf1b2c00286e7071e175452489fb0cca184c228406786b20d6ca1e814101be062ca8e9007212214b429783130dce52a419280672a5606040a181690256051608790768287068c0a18144834716941bd803a83030d6c1ac943d064a019ca9580170626566c0a094a901be062ca8e9007212214b429786d90dce13541de81810b4a05a401d4181862604ac22a897482d30394217414186b6547480386d900160b5c192856681bf0d6c29786db0282066406f812e828b043c83e41418a5e1b6c097835900e60d6c924413b85920cc42408067026e52c414840d386b20c349d3956506624f6c0694135a73a1024a548534823b0f7c38540f580160b8412e40ed8232326a062cc0d017b031405e800517e50356343859b051615dc34e83a1082a075c25d880a817b303c05e8a1d018a304c45488ad266a302c2da859b1b36462c0769033001603540818c111f4e05e40bb800122723b2c19291e303ce067c27e801e81db303c5b2830d0a9902f64bd80c5182603546088163017a2f0c0148517117e2be206ac0c50232304a067c00705d9031608e897b018a304407680d4818b033c50e86cb0189033e06788110fda25ec068860f01ea46dc54a824d055a48e42c98c0f0d46302c9bb8be52cc657f45ea40f581ea304208ecb6512f6015450e8421181d035606a80cf102103569f987dd16ca2f54ac38bff01aa30444bd80d1143a59cc41186ef01eb481c076c665181d03568db8a9512f62ffc34580d12cd62872067c60f232603540678a1c81ab0d3c459924d0b862f94605963717fd033e0b18bc30692132460740c5981e304c3418c0d236e59ac54a40bd8a062fca03cc35500f102b69f28e688133003c8c74085842621b2031c5a31c85016619e8000808712cc4c24041819a168c50e4035a8764c6a019c3e92a5a0be2006d58707fe141c2ff87372502222c23f843d2b36021c0838395059e05a48fa82312985002600680552b924244a8e819900c6002408e80330a1203b402a909112864c7405d8f4717a216b40f28b8906060992019c11d001201540cc90912a3a018c00695c901da037c009803304ca3c4c00090e11d3e382c2908f550682314c87790e70472432422683d704fa02b46fb840d096e08040fc90d121e2558c82240338066000462986488067037c020801300020cec629832900660d9c755403380020d0400980ed00660d9c8944033802607fc06f805301da11341b38f2f028200cc23a83d70a4244ba019c033019e4aa404c8741006a448a020c0130002314c1b38e22806b3d1c38d860104d9002608e805900820154062819901da037c848951d00c6003400480351c0236a412d932d047a386a01ac05502d63c647288f09265a08f4792400980b2010402a85270a5a03140cc80df019e4244a8e8063001a572407a844d001205ac20780351e1604acaa2932d0f3a0604386817b29f100d601a8f1b1dfa4cb41b38f26806b00cc2268043028a0f5caa287a50f3e07fc0fa81fb0e0a3bc477392ef04720812004c05900aa572400690912a3a018c0cc80cf01be031402080f50a5a00d46d98dbb028a36c40ff844d0086015400484b1010a02f40bd8db7265a36d205ec851060620fa042c3d70f4a1404042400987ae113402181351b5605dc25c800910963eb201ac0552b920034848951d00c6066406f80c50082016407a85270a5a00d40958de91c064cb41eb818104fa05ec05e87110f72035425884b9026a370201ac04100aa5724848951d00c603142968035093e069201ac04100aa572400690912a3a018c0cc80df018a016407a803503fe37ac9968ded02f6068a01ac0550a4e566c0a08041006a0164ae4800d212254740318199019e037c07680c501ea010c29681b9026a04ec1eb8311036a12d46e383bd0782188c097413b8a5a04ec6e441b9808612c404281a59c2237cc99683671c3903d602a80f51b4636846d2932d06ce369a07ac05502d639347258e49265a0d9c727405980aa149c06290912a3a018c00695c9023a0c6c16d8055046e4cb4124404180aa149c062819921225474031800d2b92010487494a900aa57ac293852d22fa0f5c0a28e3b215607fc06f8ec310e21c3488b932d066e09f45668175002e3e7a020c0550a4e14b40cc80ed01be033c00695c9008252a407a801700b103d602a95c9001a4244a8e80630332033c06f80ed0a5a149c02094a901ea005c258819d034a11cc78690db1c0a41f43f587250e263a64226827d279906967ba8f6b1b9639747ca8f99040607fc13e825881eb015409a805901ea06760bd81791cb903d60ce8f0d21b63a6470290e31eea1134a7c80f5097246c40d2419d80aa11ca02cc1bf1e523e2c89590c71d52449c7ad9093006a03d40bb84b907ae07fc7d6404180aa03140cc90912a3a018c00695c900aa149c29680ed01be547484894a9265a0a6c09580552b36080c374882d00823d1c0ea805904ce0e6c0fe82df072637da062c055033203b406f80cf21225474031800d2b92031429685270dce52a4acd819d0286080c0dc8c53222e07bc709910b1d4644446da81ff008611341eb80990f4a544487f41b9a95201542968527212254743738143037209a2135c443077e00ea134c24905b506e602a852d0a4e4244a8e86e72952) (ReplayFast.packedGroup 6 0x4c10b86bc811f400494c81e08067006c0b1816102ba14dc28484fd05da561c11080f1013a01540198191011d02764cd8985013a260a047c1e1200100ce005866d0596225a00dc01b0a6e13dc28482ed05a20144ac384b10066023424796371fea02d414983b5098e118419482f9011e03f4131822910ca492205ac5411ed255742a3403388863bb423280b329fe408c818900f0a320f443e087c30e461e2413f8478803714dc27b850905da13c427780512b0e123c7fa80a702160234973923704c63d1c432862504a6006c6b1803301f9029e81180b30b050296ac3801080a3014405083130109028e2388bee80a3561c05191a7024a028c0c7918f0bba07640c68017012a175c0b1959b234e04b4ac3848f00aa066c3498133099e0a44a5881470262014476c85b50e760d241c54051828e01445f740a3825a561c24784fd0a120c4c02f816102c613dc00b818d031e026494c92c502663674092805505f20df44f880e917de2fb43078be10cde055419e80f507661af435540a1ab0e469c00b90710aa63ad2042c01720e20bb2040c0eb002501ce8db834480cf164c2d183b3018900b63658005005a2efc03980670d96001401683130dce033450c8bfb0bda0d1c3329205102246ec9c28b6101022fc400595ae81031b9c365800517f601cc3328067019a17b49028811237628643988af5068e020421d81f081031b2c002807300ce03343738bfb143219943988af50c5212c400385ed240a20441898819103e02045cf80850cae1b94acd86872376205c3e387cf17a2028496f8b7b052e25dc0938f5f0a5e42440c440a18c5228641a380cd0b260bac5f083ff0fae433c54885cb1ac612647a387d50331021633285ed240a205c3e38819103e2fd42cd82e301aa298c15285b518c62a42040d1a109f62f840cd96210d1e2fd2039c6cb168d019e365800517f200b403388bf005201cc37382210d9600145fb822b17c22fd41d38bf080cf01cc36580050dce2fdc5fa8bfb00ce2bd2039c6cb000a00b45df86cb0dce0014310868f0eaa0d745fd8bf705022bd2033c2ab05c500b60b1802c80a3377c19c844f05e900b6042802d00e6019c18986e700a211cc0668081248e10bc003829101c603947af408180ce0c4c951405180ce0c4c951806709820214016807306020c5c18992470142014415c8739000e0a44237843501be0ae484580eb0a223a3a028c02d0142019c189959b06a205940289247098218a4151808103ba480c0af853281430c4c033831701dd02160338313014d01ae02a842e805b058ca97831300ce14bc3aa86e72b36424404284c12ba20284052951d1cfa07ac051806b005a2562035c06700e614bc189875521225474acd808509825744a9580a1014a39f40f5830101460b2417d806b04f6043a035c0cd00ce1d54189951d2b36424404284c12ba2028473e81eb0b7601ac77480c5038a0d42051c26b01462bca050c2c900e60c04484952f01420bea042c0732afa104a039c16300e602d4005810300ce1304296852f06261b9ca8e8085200e5694050952f110d021648487552b364244a8e80a5200e021205ac073002e01cc186816300ce14b4297831305661d54acd9091010a02963aa94d71ecd02161df84d3014a11545f140818c524852039c073294a019c05a80850626031c04040d383422562063c1732886029e92382ba8103019c3aa80b5010a01cc18986e7018e09d41198629242a4d8c93180a70c9a557c1a095bd050a08e40ad8e0901023a72063c067016a02140b183130d9624dc00282851fae557c7e18fd91cca09f44fd40b5816a019c1898163254648da05ad5850356019c3aa9585010a01cc373957d016a0a44237811d014a330c6628cc9198e2e64306824a814b02947b98f77096a3dc205ad585000e2fda053c0a7241a4b2c2dd40a787de0fb41484085861a01ce03383130982058c0698073010a031c05a408580ce1304189832f057224dc0428fc505ce373a042d3a7014d01ce033831325460c4c18b806702c6034c03982c905ee03bcacd83290eaa13049238351078a06bc0428291040e3f0c6dc832e81df491c95180e30a66001c39c40d380ce01cc0b182c90626034c06382fb2546552497340c7811a4e9c95180c681a701cc0b182c900ce0c4c069930d0abd034e2609443016a491cacd8351028208d41738d512bba045405340b5846618a43bb829e80e7019c0b180a1062601cc2ef85e5254101ce26082b923f60b9417780b500e60a140878fc280e70de4053944300e63ad205ac2b9065e3f0a050c067098208cc31495df038a072c3aa86291f9607a441b40858a52001c22a8a4280cf0d6c36c86db0626019c19280f70142021418684731fad0216195832506b20fec069848102760a4492a9383010a03ba050c31306860d6c03386db0db203dc49b835906560c9418b80b502024e9c053815101410406240829108de037a05ac2b9061a11cc83b80b50e7103de192835b06b20d0c08080f72986557409b810f1f8903de192832d06b60d6407b8123261a41c475a856705224e0c217812b026e0512091c32506b2050409183fb01a5048ea218567085d03de1958325065a0d6c1ac812301ee0a44095814107f6034c09b944324aa4e0c077842f010b021412241418572043c84541018202433415d80f71d6a))) (q (q (ReplayFast.packedGroup 6 0x204440d87cf23261cb493b84c906861e44a4f8e6f0b26166c0208a1f13ea24dc0b38165071a286c2878a1707fe14e47a685ff13ce464450a40258a1200aa011ca6b011628bc98e8a5d0dee27cc49b80bb016e28ea00ec3310001006e00180ce802f4244a8e85ba8023000cac380170036004402f91a729620574b19801d006625fc08b852b0dc50076008801700be058c00d918f0006123c0c1809f031e0bb4265819b0705006e00b85230a5214bc8d3959b0036028400e9587002e148ca5885290a5e469cacd801b031e000c4bf81471db1007600b85290a5e148c8d3959b0036063c0c68163091e03fc03f80990bba1794016804303c2015426c829f252e480a00bc011003a0c4c0b191a7231e00b40b980032b0e123c374897f184201545ec91b703361a4c0128291002e06540cb8023033e061c03e93b727c22fdc15f81ad0a02091a012c313231e123c0cd86932b0e55c40018bd912fe0fc48d3852d05a2018454c8ddf04be0bd439c844906920c3c657401d8022000c247801d0a6e13f428480251cf222fc94c8c1f15fa0d0c4bf805502a6002c408851b23760b0490b8bc6804b007429b850909fa00440018163183a308460f868309522bf4ad68be901562f1a00ec01100060074284802b07050076008818728aa508cac393c502c6009400e8003183a25fc6108bd9183e14140a984a90002207419e86f500620a940db8afc80630db41a48bc6804b060c008401d803a1484af44023891e149c296959b011100660d38af280230334001c01109e213bc00185d7231e017c18985092b0e008c01282d10bb2175c2e9963711e2549c23188650b6a02341fe84c71aaa155413b84e301fa058c00c40258006175c8c7805f00221484ac3805100460b4427884ef0ba60c4c28485d9014a3fd401280311aaa15642aa855700724dbc4434039891e094c1538561067d00c633f85b5076202749ae82530b2201541dc8018804b02340b080a68047000c2eb801105a2463c29084ef00be0c4c02884b1004600c40128f648063000c2eb8011231e14842e9831300be142402895871fea15740188dd7014d00c66eb92e8804b110c4788c9301c201940658025192a04a47a481791e5d00963948773206215b428c40238006175c008918f0a420c4c02f82628023000c2e985d7231e0c4c02f85090bb20144ac3848f09624f5432f84d509a64ea400794ff278a54bc00880250ee201140114025aa5e4f14a7f802500d2031477488de804b35543b790d480470b7c01c80130fc618643b880d703be04fc2518bd10622080446f4011aa5e4f14a7f83a10ba649c42ec85d707c616ec97a820b241a152c47a8211002635540d780fd02c605940b38031033e00440fb80231a861c0421682a9092223ca011d19f00f600940868b6b14122e1c334828b0fb21bbc01189b901f22bb2012cdbd1dde3bd401f8e5480070144ac3848f0962000c9e2802500764f5432f84d509a600cc284805f09ee54bca7f950f0a9601a4a9788df199e013c03d89090c5e0a24009404f80a6237c10e8ccf0b3e00e4af6881d0dea01ec6bf84770c5e013c1b7407b9e76450c251917080d32f4404891851e96128c8a9403b80760094ac38003278a0144258852105a214ac8d3819f22ee3b1c8c38fa1089a05dc3e4403b804a561c00193c500a213f4acd813d006614ac0e1958700a213f48d380250066029409380030a5613c40cf918f0a0200248d38061022203a46364033ab36469c24793d509a6550c2984025ab0e000c9e28051091e00b4189852d0a5e463c8d393d50cbe134ca7f91bd2a1e0bfca97807b00fa04940128033007620cc20f81cf199e45d4206914c807759bc37491b7001100ce5e880910b1900960128bd1012200cc0b58f3f093a3cca019ce37093a38a2012c501199e1df479c816b1c61000e0289587000600b418991a72b36006c29480a5004a00cc2d9850117f900ce189802d203a028c061402580060c4c8d380512b36006c052918f2b0e13e429482d109ba02540128033010e01a40478a190076285a047cf5f06f20faa01dc47104be45cc79b94f30a2a043401d8061141101a634191a702ba0154005806902624d74047960f0179023e2da8be1199e2ed2043c3130a0a14045fd8be108e2097ca79957101ba46dc02a8a18806700940018313234e0144acd801b014a14a4168918f2b0e469c5fc8beb0a0211c479b825f021a53cc5b5806100750096ac38bdb2b0e01440018313234e2f44acd801b014a463c27c82d109ba19a45e7803302c6009450a85151122377c44f85932ae2516c0624033ab0e0c4c5e886690c1e463c1f8848f17763aec1a48b5d07ea171c0cd80670b3622643498aa88047049cb05401b891e4f5426995430521000eac382ed05a2000c02f94b1234e1b8c008400385da13bc02895870a6e142427b80030e7a55c404380a905a24e9c00d82090001006e05a809d04c5000eac380330022014400d802302c605840b9853709ee142417682d109e213bcac3805500a640c48118ff51dda12c419e80b513e2027415381bb000611c422680911d95000e81185190f821f0c39187890006023c23c40b5a69e07341bb850b134502764f882a70b69023e8118263076652d44f880cb1fca0e046ae40238036058c29b84f705da13c42778191011e02fc144802304c6) (ReplayFast.packedGroup 6 0x11c775404f8022294a023c02d266a0aac50d91ab259228044fc859b04a2561c4fb4045800628940228503126d011601693350d0e137c00980cd10060aac15685ed019228044f78193142218a463184528087000c512404180060d0201fd257272614ea019c003153a00cc4a48503152100ce0198011152500ce0018033153e12c454c8a9d007e279c0228513074900fe0688948807300b40004033805a00e48368032807300b40174033953200cc5364035800609d430982ab0062004c15c806718d100be00180588057000c19d8000804b0ae404040239cde0d1c0ac401580aa25e2001c119000500160de94071e9e4522001c03f004a00e400280030a1200ac00a8023026a142400195710dc5008e00a800500061424015893724ea078c0794015800a00d401c80030a12424401594a9073e005401793970046055c29581b2805f053c4d84023800600aca20842f1ded005601581130012055c0e440058072000c284802b006a181436086c70ca20cd48d08041000a259c5b580bb0d06071c5068b7116fe14541828b89113a227c5688823094624b2002c0030a1200e430286c10ca2468402086c7066a010c00280150046022c05d802f1861010e00185090072010428480030c0a1b0432891a10d8e0cd460e8005893625c405d8a29000a30a2020c6050d8e0cd4015811312d626cc1fc8970807f000c284802b004a00d44c280bb022619cc01f86050d8e0cd4b088b8d147e074461a91eb193500fe2848003130a02ec01c8ab1005600d48e3821501d900e60019610804b000c0128509005601544c2402582c6000c012861d0c3600e402a850924ea259c14689590b4205bc35f85631352126c4cf40258006009401f804100aa000cb08850924ea266460e85a1012e1944946404180aa109201fc28d0073000c012403580064bb2019c2b90209001628a92d4800700b40198c21007e00d40198005062600b402e800300722afc5278c4b27da0eec5d04039806600b402a91b7153d000e019805d007e000c019802d144e00cc01f8005005a00e4625403f806a00cc002802d00ba00fc19a833319b22e842018abf06061d74156843306de1de43e7874d0be2026c121823f0b9605f201fc033006a0014189802d105a00fc0208043236e46cc164834319a22f441b48abe808700b40198005007e0104189882d006a33445d084110b461d7455f8605045a35d4138808300b606c4057403f80660a5201acb47006700cc60e8035007e09e2020c407080500fe01a8033183a00ec511801102e259ac54d403b8022034201cc2ad023d00be161802f0dbd005600a8998805f145403a8c9f0a0200ba01ac03306264fb45b58c1d005a00440b88035066a00e402a808b243a208c8d19385179100e60088b6b137e010c4c685bf12ed00d600880330c0a35d44c0831300664fb460e802d00aa02dc511804708d62f6c2808bf880670c4c01a803327da01b44bf403380662a6401ac313007220b4019803500760d242648a95049a1a0c028887d05825814548403b806a0c4c01c882d27da18141a480c52b46168c9bc845b04522b6201ac313007220b4016803f27da1814321803b12e202dc01a403b8c86194c302882d045a342c1a19379018900d6331897100aa00d45bc8421145900d634195a30bd6168c577822926f20d3c01d8ed5060600d201fc313007220b40198a95007e010454595a306ae29b2020c03f006601544a4403f862600e44168033152a00fc022804e807f0c4c01c882d00662a542d1824d0d06002ca5f804509922ccc4138825053a4b342159317154500e601983130d7601048db8d4500722a2a001c003005100e602091b700662a641a4802d00820c4c35d8d45236e00cc341860f0992208c414882b23461ccc37a894910c6217c0298275007e279c1b1831d10fe18fc162836b063e0a9415882af0022086c2e28a930072144c54b806f02fd014e3e28a6c8073132441387cf103e166c2bb803907e90106020805500a60184039849b12ed0186b0f80538082015435c80330626014c7d9894880a70a34020c041019a014c5ad84211425014e066860f0d7600cc341802d06921324413882310561e643e791a30dea014c5048a8111122234ad58ad9063e259c00882290b8a088c3fd80b716c610141b58b5d058e144c5af83070161014e307824e80770d2401d40418d7200cc1898fb30081014654a804f9666083445e4045869e279a020c0cd150210844f3403380660104141403380662f1c020c2ad0c1e1a0c189804106860d3c0288045018a1d74333804f00c501160288041069a0d3c022823300f227d2028c041005a0142027d1b300d62822022c045101201041a6834f068608e4341802d00a20d5401e805508e627d4504866b2cce57642c98a1f243208140274051869e39bc008802900850116020834d069e17c4156860f005a1d343e786330d46164c2d180c5243206c411f80451cde00fc01e404f8c4a20dca124045a43219e42fe823906aa081401e80550136287c4fa8a150c4a586c2c592fd289a0b3a020c2ad0ef61322019c3130692087c020860f055a13245998827018a00cc416404192fe033418b803f802200a201dc34f141500e6b1681db0e8a02e2019c5f1044d00c601686e88043289c0188021126d00c63078457144619942f686b51032)) (q (ReplayFast.packedGroup 6 0x424402f85132252549c5e9808d2245006600080070032000c01c8040803300e40044017a65a44da005c007003e004400580170032006c5f78bcd0a22000c019802b2061006e2a2811b069e0a643378bf88033001c00f8c09180a0d3c14c4017800e007c18b834706c600bc1149001272a54748488e452a5a067c7c683bd134a3aac0268177010e1da4604400b800e007c030807300ba018c03680690fbe4b54b35882700b200cc40f87cf00ce5884175806f2c56014a003c02d0112009400c802f0012002c04b809100ba019c0348007266a005c00d4019804a00541af8089005a009401782290c52002403c801b00ee4cd4a97822f0cb2547406290071dd2201a007c089004a00b4023800f003246ac848952d0782070402f8540801f0dd4007400382c6010c00e804f00a20084001830d003e05e40188f7a80a3004415d404382c600c400f801d061a000c0278043010a3a7c0bb8f7a809f00c400e830d000643ba01fc01f05da356401f4043864a0de4041401d8062007201fd089011500860188003076d002601f8051012a0114010804329520154a96804f212200240a48057278a01fc3054057846e007c02b806523424f62032c65706f6024c1b1405780ae01940bb8ecf02d6370a032ce4d02d6369202bd1111c26441478e8ea31b163e0a028c03f009e149c000404b825e188c2dd4027802a007c03a860b05ba009a024c065033a3b0c0ba8f9e808700fca54804500aa54b402790910012008400a81390292010c00693c5072e012429780008093110c01190f921ee43d47be8e0d21e612e4060808e8087013c022803f00aa00240a48015003e067c0118120807f0c3402780031fad00d60568e75006a05ec72b402182ae002200fc01f142600940218021011100ae15695d10025007e00f803f062e010c50482c30056008c513821908ae192a015c01f062e00b4015401f808600fc00f80330096012435888170f8e286418b80511436288c0448067101d012e01f83170086008c513801114361a2c9df80888093012c49b403f808619bc3328a4a803f08e418b803e800701ac038802500e2104c001801f06062f24024805100ad025e00a802506bd01c62c0806b002205c402b800310ba11cc28980710111016e018805a804b009400a4095830a079a03ac49701b500d60bc8074801f00d4007401b805a006a049c02d1041024601692c8811f0364073408d8816124a045c17301f50036283800d05f9022606680110541021e97d91248107324c09b4035805a00d2040d1371d9205d47d2407f820e1cda013c1a9004d01f60bc863680f7095417d4077805a598436e406583e63e2a01cc061184a2ff44c280770a0600e41b18023226a400429080112bde302201cc06117fa0cc40198039044a033201cc061130a140cb22881b0e5a207437a8331144e0194164834306ce004c0b681092ba216dc2a7803880cb00cc1b782ad0199015602a804480b701040004035806a2082022c06512e22604022814d130a01ec02d92c9281625e449b89750a2254b499a83c524de25f203dc98100b600fc03d814d0002013c00589852592502c023897912fe019c00382cd002f005c08192e480f726044b880458692011202dc05b005a4cd403d8959007e0004027800b2b7a004c155897e80f725644b8926d0189016e4c2897112b2139c4c04045853225fa01fc031005d003e1af800e80733ad45a44019805a0b3200ac02d257e003e0169299001e1b8400a8039005225fa007c02d253200e4007805b003201140a5400f803200b403f800f0a4248dc4524039805a4a6400380390dc20054014897912e226046bc912f09be25da01cc03f00720116a1e8044807f00b494c80ce807300b494c8007001e00660168256801f00b403f81730072488c94c805f001e1b8400a952d078a50f472280e903da006201cc03f2726003a01ac015004b0c9401c4015805a41b40b1802d0d2200540af82ec802b00540b1943c802b01fc0b19237005a0054347802513221924a8e81eb0476069c2888af2804b00b4009807f02c648dc348830d274e51c426091db01660cba00ac02d20da1a4400a8343004a30140348c03248a00d45b140258d222bda00ac02d00f61a4403f801500fa48dc0128a7713d61d1c55a4025805a1a44260830d00ae432200ac691004a130400a407f805a53c203eca1b06962bda03dc2390d220094016906c804b00c40124079805a1b7203ac1771cd1000e0018dd480e7000c049406f80063062036c003277500c6001803080d3000c60340658006260a031c00317d901860018c2680bb000c611405b8006299202cc00316d9014e0018bdc809f000c19d404b8006012a024c01f0586123433b80490d0e013c2e285cd1a8d013e352841d064217043a54049803e012401693350586305c29f868d1f7e2602024c01f0586123433b8c250d16192c130808a803f2d845b5805316c6137c0278b6f16d2001c01683451412007c0248b5e803f000c5ad8b6b009e2dbc5b4802d111a22245b686a90c4e011c5b3801f09fa0702029c345009e2dbc028c691005a58fa027cb6116b60044365800316d62dbc5b1804f16da1a0c1a28a090a261b4441186ef2c8a259a027c353068a2822023c02d266901165118a19000600b40098045009e01440238a5680a3000c027802d2592) (q (ReplayFast.packedGroup 3 0x83a002c0110009000e004800300b500160038001000a038c6f78290800b02240058007000a007a005c02d019d0016002803502e64cb48668005800e0aea000c007001e00c4000800706ca02240008007002200fca1e80130b6254bc484800d003e0ffca8e90910016017c295959b027a001402480d3006e000c013400b8096002a000c00700620002005c77100fa1d02003c03b02c60112000c089000e007c00580610002144c00880688003007c0038061069e005c000400b801618ac00080190036011401e8241003a259a00dc01f069e0004003801a803b0cc4019401b803e004415d800d265a049c2bf9135226e) (ReplayFast.packedGroup 2 0x1c0b18011000a000400f9395033e000c01880088007001c1958325000a000ca97820e801302046ed80091d55001e000800500220114014819f272a007c0188007002a008c6c3400982ee3e32003c00500220114014951d200e00c40178e450002067c004836306be478cb1f933503d24cf432c952f00f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31643 : (runProg 6 (evenMask 217) (s31643,get4 s31643 0) p31643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2603 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h77 h78 h91 h96 h106 h109 h111 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s31643 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R (R Z7460 u16 16) u64 64),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),Z4932,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),(R (R Z5476 u27 27) u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2786 117),Z6833,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4220,(R Z7642 u64 64),(R u1 Z176 1)⟩,⟨Z1151,(R (R Z5073 u27 27) u91 91),Z1151,Z1151⟩,⟨(R u112 Z2061 112),Z5678,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2999,Z6964,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z427 65),(R Z4555 u106 106),(R (R Z7747 u30 30) u64 64),(R u65 Z427 65)⟩,⟨Z1394,(R (R Z5220 u27 27) u91 91),Z1394,Z1394⟩,⟨Z2366,(R Z5864 u120 120),Z2366,Z2366⟩,⟨Z3357,(R Z7117 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z730 u16 16),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R Z7845 u64 64),(R Z730 u16 16)⟩,⟨Z1717,(R Z5353 u106 106),Z1717,Z1717⟩,⟨Z2648,Z6654,Z2648,Z2648⟩,⟨Z3635,(R Z7252 u30 30),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3881,(R Z7477 u16 16),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4962 u27 27) u91 91) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,(R (R (R Z5505 u27 27) u91 91) u120 120),Z1954,Z1954⟩,⟨(R u117 Z2843 117),Z6854,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z251,(R (R Z4323 u27 27) u91 91),Z7671,Z251⟩,⟨Z1180,Z5103,Z1180,Z1180⟩,⟨Z2150,(R Z5716 u106 106),Z2150,Z2150⟩,⟨(R Z3075 u64 64),(R Z6992 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z500,Z4616,(R (R Z7768 u30 30) u64 64),Z500⟩,⟨(R (R Z1472 u13 13) u30 30),Z5257,(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R u112 Z2493 112),Z6014,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3424,(R Z7135 u30 30),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z819 1),(R Z4850 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1765,(R Z5381 u106 106),Z1765,Z1765⟩,⟨Z2674,Z6719,Z2674,Z2674⟩,⟨Z3691,(R Z7289 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4061 u27 27) u91 91),Z7518,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1098 u30 30),(R Z5002 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1976,Z5541,Z1976,Z1976⟩,⟨(R u57 Z2920 57),(R (R Z6882 u64 64) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z317,(R (R Z4361 u27 27) u91 91),(R Z7695 u30 30),Z317⟩,⟨Z1235,Z5160,Z1235,Z1235⟩,⟨Z2212,(R Z5755 u106 106),Z2212,Z2212⟩,⟨(R Z3205 u125 125),(R Z7030 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4745 u78 78),Z7806,(R u4 Z560 4)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5282 u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6218,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3501,(R Z7166 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z895,(R Z4874 u78 78),Z895,Z895⟩,⟨Z1815,(R (R Z5422 u27 27) u91 91),Z1815,Z1815⟩,⟨(R u53 Z2722 53),Z6753,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3753,(R (R Z7422 u16 16) u64 64),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4130 u27 27) u91 91),Z7586,(R u4 Z158 4)⟩,⟨Z1119,(R Z5048 u124 124),Z1119,Z1119⟩,⟨Z2022,(R Z5582 u120 120),Z2022,Z2022⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z6933 u16 16),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z366 68),Z4472,(R Z7722 u64 64),(R u68 Z366 68)⟩,⟨Z1315,(R Z5198 u106 106),Z1315,Z1315⟩,⟨Z2246,Z5802,Z2246,Z2246⟩,⟨(R (R Z3260 u111 111) u125 125),(R (R Z7079 u16 16) u111 111),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),(R (R Z4780 u78 78) u120 120),(R Z7824 u111 111),(R u109 (R u77 Z640 77) 109)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5317 u27 27) u91 91) u106 106),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2603,Z6406,Z2603,Z2603⟩,⟨Z3582,(R (R Z7199 u16 16) u111 111),Z3582,Z3582⟩⟩,⟨⟨Z950,(R Z4903 u78 78),Z950,Z950⟩,⟨(R u68 Z1853 68),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),(R Z6791 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3799,(R (R Z7441 u16 16) u111 111),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3862,(R Z7464 u16 16),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),(R (R Z4937 u27 27) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1928,(R (R Z5480 u27 27) u91 91),Z1928,Z1928⟩,⟨(R Z2805 u120 120),Z6837,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4253 u27 27) u91 91),(R Z7646 u30 30),(R u65 Z207 65)⟩,⟨Z1158,Z5087,Z1158,Z1158⟩,⟨(R Z2079 u120 120),Z5696,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3010 57),Z6976,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z440,(R (R Z4574 u106 106) u120 120),(R (R Z7753 u30 30) u64 64),Z440⟩,⟨(R Z1418 u27 27),Z5226,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 (R u109 Z2377 109) 112),(R (R Z5869 u120 120) u124 124),(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨Z3376,Z7122,Z3376,Z3376⟩⟩,⟨⟨Z737,(R (R Z4816 u78 78) u106 106),(R Z7851 u64 64),Z737⟩,⟨Z1729,(R Z5359 u120 120),Z1729,Z1729⟩,⟨Z2660,Z6674,Z2660,Z2660⟩,⟨Z3647,(R (R Z7256 u30 30) u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R (R Z7483 u16 16) u111 111),(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),Z4967,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1962,Z5521,Z1962,Z1962⟩,⟨(R u117 Z2847 117),Z6861,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4345 u27 27) u91 91),(R Z7681 u64 64),(R Z276 u78 78)⟩,⟨Z1186,Z5133,Z1186,Z1186⟩,⟨Z2159,Z5723,Z2159,Z2159⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7005,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4681 u124 124),(R Z7786 u64 64),(R Z518 u27 27)⟩,⟨(R u77 Z1481 77),(R Z5264 u120 120),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u112 Z2497 112),(R Z6042 u16 16),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3430,Z7141,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4856 u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z5389,Z1782,Z1782⟩,⟨Z2680,Z6725,Z2680,Z2680⟩,⟨Z3710,(R Z7399 u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4084 u106 106),Z7535,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1103,(R (R Z5017 u106 106) u120 120),Z1103,Z1103⟩,⟨Z1982,(R (R Z5548 u106 106) u124 124),Z1982,Z1982⟩,⟨(R u57 Z2928 57),Z6889,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z330,(R (R Z4366 u27 27) u91 91),(R Z7704 u64 64),Z330⟩,⟨(R u121 Z1268 121),(R Z5179 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,(R Z5759 u106 106),Z2224,Z2224⟩,⟨(R Z3209 u125 125),(R (R Z7035 u64 64) u111 111),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4753 u27 27) u78 78) u91 91),(R Z7811 u64 64),(R u68 Z577 68)⟩,⟨(R u32 Z1557 32),Z5301,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2560,(R Z6302 u16 16),Z2560,Z2560⟩,⟨Z3527,(R (R Z7171 u64 64) u111 111),Z3527,Z3527⟩⟩,⟨⟨Z903,(R (R Z4891 u78 78) u124 124),Z903,Z903⟩,⟨(R u4 Z1822 4),(R (R (R Z5428 u27 27) u91 91) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),Z6759,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3763,(R Z7427 u16 16),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4174 u120 120),Z7601,(R u68 Z163 68)⟩,⟨Z1123,(R Z5054 u124 124),Z1123,Z1123⟩,⟨(R Z2027 u111 111),Z5658,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2949 57),(R Z6937 u16 16),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4512,(R Z7727 u111 111),(R u68 Z373 68)⟩,⟨Z1328,(R Z5204 u120 120),Z1328,Z1328⟩,⟨(R Z2264 u48 48),(R Z5813 u120 120),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7084,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z4787 u78 78),(R Z7832 u64 64),(R (R u77 Z646 77) u78 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R (R Z5323 u27 27) u91 91) u120 120),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2608,Z6474,Z2608,Z2608⟩,⟨Z3591,(R Z7224 u111 111),Z3591,Z3591⟩⟩,⟨⟨(R Z967 u91 91),(R Z4911 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1860 68),(R (R (R Z5460 u27 27) u91 91) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2753,Z6818,Z2753,Z2753⟩,⟨Z3806,(R (R Z7445 u16 16) u30 30),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3873,(R Z7468 u16 16),(R u1 Z13 1)⟩,⟨(R u68 Z1012 68),Z4947,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1942,(R (R Z5497 u27 27) u91 91),Z1942,Z1942⟩,⟨(R u53 Z2809 53),(R Z6843 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4266,Z7655,(R u65 Z214 65)⟩,⟨Z1163,(R (R (R Z5092 u27 27) u91 91) u106 106),Z1163,Z1163⟩,⟨(R u121 Z2123 121),Z5701,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3037 121),(R Z6981 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z462,(R (R Z4579 u106 106) u124 124),(R Z7759 u30 30),Z462⟩,⟨(R (R Z1444 u91 91) u124 124),Z5233,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2419,Z5954,Z2419,Z2419⟩,⟨Z3385,Z7126,Z3385,Z3385⟩⟩,⟨⟨(R u77 Z745 77),(R Z4838 u78 78),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1738,Z5368,Z1738,Z1738⟩,⟨Z2665,(R Z6690 u111 111),Z2665,Z2665⟩,⟨Z3674,Z7274,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3992 u27 27) u78 78) u91 91),(R (R (R Z7487 u16 16) u64 64) u111 111),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),Z4977,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1968,(R Z5529 u124 124),Z1968,Z1968⟩,⟨(R Z2880 u64 64),Z6872,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z290,(R (R Z4351 u27 27) u91 91),(R (R Z7686 u64 64) u111 111),Z290⟩,⟨(R u32 Z1202 32),Z5137,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2189,(R Z5744 u124 124),Z2189,Z2189⟩,⟨(R (R Z3181 u30 30) u64 64),Z7017,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z541,(R Z4721 u124 124),(R Z7791 u111 111),Z541⟩,⟨Z1531,(R Z5268 u106 106),Z1531,Z1531⟩,⟨(R u112 (R Z2501 u111 111) 112),(R Z6098 u64 64),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3460,Z7148,Z3460,Z3460⟩⟩,⟨⟨Z864,(R (R (R Z4864 u78 78) u106 106) u120 120),Z864,Z864⟩,⟨Z1796,Z5410,Z1796,Z1796⟩,⟨Z2689,Z6736,Z2689,Z2689⟩,⟨Z3716,(R (R Z7408 u16 16) u111 111),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4109 u124 124),(R Z7563 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,Z5024,Z1108,Z1108⟩,⟨Z1998,(R Z5556 u124 124),Z1998,Z1998⟩,⟨(R u121 Z2933 121),Z6895,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4380,(R Z7711 u64 64),(R u4 Z335 4)⟩,⟨(R Z1282 u91 91),(R (R Z5187 u120 120) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2236 u111 111),(R Z5778 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3234 u64 64),Z7044,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4762 u78 78),(R (R Z7816 u64 64) u111 111),(R u68 Z586 68)⟩,⟨Z1568,(R (R Z5307 u120 120) u124 124),Z1568,Z1568⟩,⟨Z2583,(R Z6322 u16 16),Z2583,Z2583⟩,⟨Z3534,(R Z7191 u16 16),Z3534,Z3534⟩⟩,⟨⟨Z913,(R (R Z4895 u78 78) u124 124),Z913,Z913⟩,⟨(R u4 Z1831 4),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),(R Z6782 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3780,(R (R Z7431 u16 16) u111 111),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4193 u27 27) u91 91),(R Z7626 u64 64),(R u68 Z167 68)⟩,⟨Z1127,Z5061,Z1127,Z1127⟩,⟨Z2033,(R Z5663 u106 106),Z2033,Z2033⟩,⟨(R u57 Z2953 57),(R Z6941 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z384,(R Z4538 u120 120),(R Z7732 u64 64),Z384⟩,⟨Z1333,(R (R Z5210 u27 27) u91 91),Z1333,Z1333⟩,⟨(R u112 Z2275 112),(R Z5853 u120 120),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3333,Z7095,Z3333,Z3333⟩⟩,⟨⟨(R (R Z677 u13 13) u30 30),(R (R (R Z4799 u27 27) u78 78) u91 91),(R Z7836 u64 64),(R (R Z677 u13 13) u30 30)⟩,⟨(R u1 Z1663 1),Z5328,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R (R Z6565 u30 30) u64 64),Z2613,Z2613⟩,⟨Z3596,Z7241,Z3596,Z3596⟩⟩,⟨⟨(R u4 Z973 4),(R Z4917 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,(R (R (R Z5464 u27 27) u91 91) u106 106),Z1871,Z1871⟩,⟨(R u53 Z2757 53),Z6823,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3828,(R (R (R Z7450 u16 16) u30 30) u111 111),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R (R Z7473 u16 16) u64 64),(R u1 Z18 1)⟩,⟨Z1018,(R (R (R Z4956 u27 27) u91 91) u106 106),Z1018,Z1018⟩,⟨Z1948,(R (R Z5501 u27 27) u91 91),Z1948,Z1948⟩,⟨(R u53 Z2819 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z243,(R Z4301 u124 124),Z7661,Z243⟩,⟨Z1176,(R (R (R Z5098 u27 27) u91 91) u120 120),Z1176,Z1176⟩,⟨Z2138,(R Z5705 u124 124),Z2138,Z2138⟩,⟨Z3062,Z6988,Z3062,Z3062⟩⟩,⟨⟨(R Z490 u106 106),Z4604,(R Z7764 u30 30),(R Z490 u106 106)⟩,⟨Z1458,Z5249,Z1458,Z1458⟩,⟨(R (R Z2423 u45 45) u48 48),Z5982,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3417,(R Z7131 u30 30),Z3417,Z3417⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4846 u78 78) u124 124),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1761,(R Z5373 u106 106),Z1761,Z1761⟩,⟨Z2670,(R Z6710 u64 64),Z2670,Z2670⟩,⟨Z3684,Z7283,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4015 u78 78),Z7510,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,(R Z4998 u120 120),Z1076,Z1076⟩,⟨Z1972,Z5533,Z1972,Z1972⟩,⟨(R u57 Z2914 57),(R Z6877 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z303,(R (R (R Z4356 u27 27) u91 91) u120 120),(R Z7691 u30 30),Z303⟩,⟨(R (R Z1230 u96 96) u120 120),Z5147,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2196,(R Z5748 u120 120),Z2196,Z2196⟩,⟨Z3197,Z7023,Z3197,Z3197⟩⟩,⟨⟨Z546,(R Z4739 u78 78),(R Z7796 u64 64),Z546⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5274 u106 106) u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z6174 u16 16),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3491,Z7161,Z3491,Z3491⟩⟩,⟨⟨Z888,(R Z4870 u78 78),Z888,Z888⟩,⟨Z1805,Z5417,Z1805,Z1805⟩,⟨(R Z2716 u124 124),Z6740,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3727,(R (R Z7413 u16 16) u30 30),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4120,(R Z7568 u30 30),(R u4 Z152 4)⟩,⟨Z1115,Z5042,Z1115,Z1115⟩,⟨Z2007,(R Z5573 u120 120),Z2007,Z2007⟩,⟨(R u121 Z2938 121),Z6904,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4406 u120 120),Z7716,(R u4 Z347 4)⟩,⟨Z1302,(R (R Z5193 u27 27) u91 91),Z1302,Z1302⟩,⟨(R Z2240 u111 111),(R (R Z5785 u106 106) u120 120),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3244,(R Z7073 u16 16),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4769 u27 27) u78 78) u91 91),(R Z7820 u111 111),(R u68 Z592 68)⟩,⟨Z1594,(R Z5311 u124 124),Z1594,Z1594⟩,⟨Z2599,(R (R Z6337 u16 16) u111 111),Z2599,Z2599⟩,⟨Z3564,(R Z7195 u16 16),Z3564,Z3564⟩⟩,⟨⟨Z930,(R (R Z4899 u78 78) u120 120),Z930,Z930⟩,⟨(R u4 Z1837 4),(R (R (R Z5450 u27 27) u91 91) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),(R Z6786 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3786,(R Z7435 u16 16),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4209,Z7634,(R u68 Z171 68)⟩,⟨Z1134,(R Z5069 u120 120),Z1134,Z1134⟩,⟨(R Z2052 u48 48),(R Z5670 u106 106),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2977 121),(R (R Z6945 u16 16) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4549,(R (R Z7738 u30 30) u111 111),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1337,(R (R Z5216 u27 27) u91 91),Z1337,Z1337⟩,⟨(R u109 (R u77 Z2339 77) 109),(R Z5858 u120 120),(R u109 (R u77 Z2339 77) 109),(R u109 (R u77 Z2339 77) 109)⟩,⟨Z3351,(R Z7108 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z724,(R (R (R Z4804 u27 27) u78 78) u91 91),(R (R Z7841 u64 64) u111 111),Z724⟩,⟨(R u65 Z1698 65),Z5334,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z6634,Z2639,Z2639⟩,⟨Z3617,Z7246,Z3617,Z3617⟩⟩,⟨⟨(R u4 Z982 4),Z4926,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R (R (R Z5470 u27 27) u91 91) u106 106) u124 124),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2762 53),(R Z6828 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3835,(R Z7456 u16 16),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R Z7461 u16 16),(R u1 Z5 1)⟩,⟨(R u4 Z990 4),(R Z4933 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R (R Z5477 u27 27) u91 91) u120 120),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2787 117),Z6834,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4240 u120 120),(R Z7643 u30 30),(R u1 Z181 1)⟩,⟨Z1153,Z5076,Z1153,Z1153⟩,⟨(R u112 Z2065 112),Z5679,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z3000 57),Z6967,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4556 u106 106),(R Z7749 u30 30),(R u65 Z428 65)⟩,⟨(R u32 Z1407 32),(R (R Z5221 u27 27) u91 91),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2367,(R Z5866 u124 124),Z2367,Z2367⟩,⟨Z3359,(R Z7118 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R u77 Z732 77),(R (R (R Z4811 u27 27) u78 78) u91 91),(R (R Z7847 u64 64) u111 111),(R u77 Z732 77)⟩,⟨Z1718,Z5354,Z1718,Z1718⟩,⟨Z2649,(R Z6662 u111 111),Z2649,Z2649⟩,⟨Z3637,(R Z7253 u30 30),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3882,(R (R Z7478 u16 16) u64 64),(R u65 Z26 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z4963 u27 27) u91 91) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1957,(R (R (R Z5506 u27 27) u91 91) u124 124),Z1957,Z1957⟩,⟨(R u117 Z2844 117),(R Z6855 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z264,(R (R Z4328 u27 27) u91 91),(R Z7672 u64 64),Z264⟩,⟨Z1181,(R Z5105 u106 106),Z1181,Z1181⟩,⟨Z2151,Z5719,Z2151,Z2151⟩,⟨(R Z3078 u64 64),(R Z6997 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z514 u27 27),Z4617,(R Z7775 u64 64),(R Z514 u27 27)⟩,⟨(R Z1473 u13 13),(R Z5258 u106 106),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u112 Z2494 112),(R Z6018 u111 111),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3425,(R (R Z7136 u30 30) u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z823 1),(R Z4853 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1770,Z5384,Z1770,Z1770⟩,⟨Z2677,Z6720,Z2677,Z2677⟩,⟨Z3692,(R Z7290 u111 111),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4064 u27 27) u91 91),Z7520,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1100 u30 30),(R Z5008 u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1977,(R Z5542 u106 106),Z1977,Z1977⟩,⟨(R u57 Z2921 57),(R Z6883 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z327,(R (R Z4362 u27 27) u91 91),(R (R Z7696 u30 30) u64 64),Z327⟩,⟨(R u57 Z1242 57),(R Z5161 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,(R Z5756 u106 106),Z2213,Z2213⟩,⟨(R Z3206 u125 125),(R Z7031 u111 111),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4746 u78 78),(R Z7807 u64 64),(R u4 Z561 4)⟩,⟨Z1553,Z5283,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6222 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3503,(R Z7167 u111 111),Z3503,Z3503⟩⟩,⟨⟨Z897,(R Z4875 u78 78),Z897,Z897⟩,⟨Z1816,(R (R Z5425 u27 27) u91 91),Z1816,Z1816⟩,⟨(R u53 Z2724 53),(R Z6754 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3754,(R Z7423 u16 16),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4131 u27 27) u91 91),(R Z7587 u64 64),(R u68 Z160 68)⟩,⟨Z1120,(R (R Z5051 u120 120) u124 124),Z1120,Z1120⟩,⟨(R Z2024 u111 111),(R Z5584 u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2946,(R Z6934 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z367 68),Z4480,Z7723,(R u68 Z367 68)⟩,⟨Z1319,Z5199,Z1319,Z1319⟩,⟨Z2252,(R Z5808 u124 124),Z2252,Z2252⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7080 u16 16),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R (R Z4781 u78 78) u124 124),(R Z7827 u111 111),(R u109 (R u77 Z641 77) 109)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5318 u27 27) u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2605,Z6430,Z2605,Z2605⟩,⟨Z3585,(R Z7200 u16 16),Z3585,Z3585⟩⟩,⟨⟨Z956,Z4904,Z956,Z956⟩,⟨(R u68 Z1854 68),(R (R Z5455 u27 27) u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),(R (R Z6792 u16 16) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3800,(R Z7442 u16 16),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3863,(R (R Z7465 u16 16) u111 111),(R u1 Z10 1)⟩,⟨(R u68 Z1006 68),Z4938,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1935,(R (R Z5494 u27 27) u91 91),Z1935,Z1935⟩,⟨Z2806,(R Z6838 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4254 u27 27) u91 91),(R Z7647 u30 30),(R u65 Z208 65)⟩,⟨Z1160,(R (R Z5088 u27 27) u91 91),Z1160,Z1160⟩,⟨Z2083,Z5697,Z2083,Z2083⟩,⟨(R u57 Z3011 57),Z6978,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z453,(R (R Z4575 u106 106) u120 120),(R Z7755 u30 30),Z453⟩,⟨(R (R Z1441 u91 91) u96 96),Z5229,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u109 Z2382 109),(R (R Z5870 u120 120) u124 124),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3378,Z7123,Z3378,Z3378⟩⟩,⟨⟨Z739,(R Z4820 u78 78),(R (R Z7852 u64 64) u111 111),Z739⟩,⟨Z1734,(R Z5360 u124 124),Z1734,Z1734⟩,⟨Z2661,(R Z6678 u111 111),Z2661,Z2661⟩,⟨Z3651,Z7261,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R Z7484 u16 16),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),(R Z4969 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,(R Z5522 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2848 117),(R Z6862 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4346 u27 27) u91 91),(R Z7682 u111 111),(R Z279 u78 78)⟩,⟨(R u32 Z1191 32),(R Z5134 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2160,Z5724,Z2160,Z2160⟩,⟨Z3158,(R Z7008 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z526,(R Z4683 u124 124),Z7787,Z526⟩,⟨(R u77 Z1485 77),(R Z5265 u124 124),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u112 Z2498 112),Z6078,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3452,(R Z7142 u111 111),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z845 65),(R Z4857 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z5403,Z1787,Z1787⟩,⟨Z2681,Z6731,Z2681,Z2681⟩,⟨Z3712,(R Z7400 u16 16),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4085,(R Z7545 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1104,(R (R Z5018 u106 106) u124 124),Z1104,Z1104⟩,⟨Z1984,(R Z5550 u106 106),Z1984,Z1984⟩,⟨(R u57 Z2929 57),Z6890,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z332,(R (R Z4367 u27 27) u91 91),Z7706,Z332⟩,⟨(R u121 Z1270 121),Z5182,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,(R Z5760 u106 106),Z2225,Z2225⟩,⟨Z3211,(R Z7036 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z580 68),(R Z4754 u78 78),(R Z7812 u111 111),(R u68 Z580 68)⟩,⟨(R u32 Z1561 32),Z5302,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2576,(R Z6306 u16 16),Z2576,Z2576⟩,⟨Z3530,(R Z7172 u64 64),Z3530,Z3530⟩⟩,⟨⟨Z905,(R Z4892 u78 78),Z905,Z905⟩,⟨(R u4 Z1825 4),(R (R Z5429 u27 27) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z6760,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3775,(R Z7428 u16 16),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4176 u120 120),(R Z7604 u64 64),(R u68 Z164 68)⟩,⟨Z1124,(R Z5055 u124 124),Z1124,Z1124⟩,⟨(R Z2028 u111 111),(R Z5660 u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2950 57),(R Z6938 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4517,Z7728,(R u68 Z377 68)⟩,⟨Z1329,(R Z5205 u124 124),Z1329,Z1329⟩,⟨(R Z2267 u48 48),(R Z5814 u124 124),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3317,Z7086,Z3317,Z3317⟩⟩,⟨⟨Z670,(R (R Z4789 u78 78) u106 106),Z7833,Z670⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R (R Z5324 u27 27) u91 91) u124 124),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2609,(R Z6490 u64 64),Z2609,Z2609⟩,⟨Z3593,Z7234,Z3593,Z3593⟩⟩,⟨⟨(R Z968 u91 91),Z4912,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1862 68),(R (R (R Z5461 u27 27) u91 91) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2754 53),(R Z6819 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3823,(R (R Z7447 u16 16) u30 30),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3874,(R Z7470 u16 16),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),(R (R Z4952 u27 27) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1945,(R (R Z5498 u27 27) u91 91),Z1945,Z1945⟩,⟨(R u53 Z2810 53),(R Z6844 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4275 u106 106),Z7656,(R u77 (R u65 Z218 65) 77)⟩,⟨Z1165,(R (R Z5093 u27 27) u91 91),Z1165,Z1165⟩,⟨(R u121 Z2125 121),(R (R Z5702 u120 120) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3039 121),(R Z6982 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z464,(R (R Z4580 u106 106) u124 124),(R (R Z7760 u30 30) u111 111),Z464⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5234,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2420,Z5958,Z2420,Z2420⟩,⟨Z3386,(R Z7127 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4839 u78 78) u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1744,(R Z5370 u124 124),Z1744,Z1744⟩,⟨Z2666,(R Z6698 u64 64),Z2666,Z2666⟩,⟨Z3675,(R Z7275 u111 111),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3994 u78 78),(R (R Z7488 u16 16) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),Z4993,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1969,Z5530,Z1969,Z1969⟩,⟨(R Z2881 u64 64),(R Z6873 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z296,(R (R (R Z4353 u27 27) u91 91) u120 120),(R Z7687 u64 64),Z296⟩,⟨Z1205,(R Z5138 u106 106),Z1205,Z1205⟩,⟨Z2191,Z5745,Z2191,Z2191⟩,⟨(R (R Z3182 u30 30) u64 64),Z7018,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4725 u124 124),Z7792,(R Z543 u91 91)⟩,⟨Z1533,(R Z5271 u106 106),Z1533,Z1533⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z6110 u16 16),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3465,Z7150,Z3465,Z3465⟩⟩,⟨⟨Z882,(R (R (R Z4865 u78 78) u106 106) u124 124),Z882,Z882⟩,⟨Z1799,Z5411,Z1799,Z1799⟩,⟨Z2691,Z6737,Z2691,Z2691⟩,⟨Z3719,(R Z7409 u16 16),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4112 u124 124),(R (R Z7565 u64 64) u111 111),(R u4 Z145 4)⟩,⟨Z1110,(R Z5025 u120 120),Z1110,Z1110⟩,⟨Z2000,Z5557,Z2000,Z2000⟩,⟨(R u121 Z2934 121),Z6897,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4382 u106 106),Z7712,(R u4 Z340 4)⟩,⟨Z1288,(R Z5188 u120 120),Z1288,Z1288⟩,⟨(R Z2237 u111 111),(R (R Z5779 u106 106) u120 120),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3235 u64 64),(R Z7070 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4764 u78 78) u120 120),(R Z7817 u64 64),(R u68 Z587 68)⟩,⟨Z1569,(R Z5308 u120 120),Z1569,Z1569⟩,⟨Z2585,(R Z6326 u16 16),Z2585,Z2585⟩,⟨Z3540,(R (R Z7192 u16 16) u30 30),Z3540,Z3540⟩⟩,⟨⟨Z914,(R Z4896 u78 78),Z914,Z914⟩,⟨(R u4 Z1833 4),(R (R Z5445 u27 27) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R (R Z6783 u16 16) u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3782,(R Z7432 u16 16),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4194 u27 27) u91 91),(R (R Z7631 u64 64) u111 111),(R u68 Z168 68)⟩,⟨Z1128,Z5062,Z1128,Z1128⟩,⟨Z2034,(R Z5666 u106 106),Z2034,Z2034⟩,⟨(R u57 Z2954 57),(R Z6942 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z387,(R Z4540 u120 120),(R Z7733 u30 30),Z387⟩,⟨Z1334,(R (R Z5211 u27 27) u91 91),Z1334,Z1334⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5854 u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3337,Z7098,Z3337,Z3337⟩⟩,⟨⟨Z705,(R (R (R Z4801 u27 27) u78 78) u91 91),(R Z7837 u111 111),Z705⟩,⟨(R u65 Z1689 65),Z5329,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R (R Z6566 u30 30) u64 64),Z2623,Z2623⟩,⟨Z3613,Z7243,Z3613,Z3613⟩⟩,⟨⟨(R u4 Z976 4),(R Z4918 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),Z6824,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3829,(R (R Z7451 u16 16) u30 30),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R Z7474 u16 16),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z4957 u27 27) u91 91),Z1023,Z1023⟩,⟨Z1949,(R (R Z5502 u27 27) u91 91),Z1949,Z1949⟩,⟨(R u53 Z2820 53),Z6850,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z248,(R Z4303 u124 124),Z7663,Z248⟩,⟨Z1177,(R (R (R Z5099 u27 27) u91 91) u124 124),Z1177,Z1177⟩,⟨Z2140,(R Z5706 u124 124),Z2140,Z2140⟩,⟨Z3072,(R Z6989 u111 111),Z3072,Z3072⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4608 u120 120),(R (R Z7765 u30 30) u64 64),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1469 u30 30),(R Z5254 u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2426 u48 48),Z6002,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3418,(R Z7132 u30 30),Z3418,Z3418⟩⟩,⟨⟨Z811,(R Z4847 u78 78),Z811,Z811⟩,⟨(R Z1762 u106 106),(R Z5376 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2671,(R Z6711 u64 64),Z2671,Z2671⟩,⟨Z3686,Z7285,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4031 u78 78),(R Z7511 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,(R Z4999 u124 124),Z1082,Z1082⟩,⟨Z1973,Z5536,Z1973,Z1973⟩,⟨(R u57 Z2916 57),(R Z6878 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z304,(R (R (R Z4357 u27 27) u91 91) u124 124),(R Z7692 u30 30),Z304⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5153 u106 106) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2198,(R Z5750 u124 124),Z2198,Z2198⟩,⟨Z3199,(R Z7026 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z548 4),(R Z4740 u78 78),Z7801,(R u4 Z548 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5276 u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 Z2506 112),Z6206,(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3495,(R Z7162 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z891,(R Z4871 u78 78),Z891,Z891⟩,⟨Z1808,(R (R Z5419 u27 27) u91 91),Z1808,Z1808⟩,⟨(R (R Z2717 u120 120) u124 124),Z6743,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3729,(R Z7414 u16 16),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4124,Z7574,(R u4 Z154 4)⟩,⟨Z1116,(R Z5043 u120 120),Z1116,Z1116⟩,⟨Z2009,(R Z5574 u124 124),Z2009,Z2009⟩,⟨(R u121 Z2942 121),Z6910,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4409 u124 124),Z7719,(R u4 Z353 4)⟩,⟨(R Z1310 u30 30),Z5194,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2241 u111 111),(R (R Z5786 u106 106) u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3246,(R Z7075 u16 16),Z3246,Z3246⟩⟩,⟨⟨Z595,(R Z4772 u78 78),Z7821,Z595⟩,⟨Z1595,(R (R Z5313 u27 27) u91 91),Z1595,Z1595⟩,⟨Z2600,(R (R Z6338 u16 16) u111 111),Z2600,Z2600⟩,⟨Z3566,(R Z7196 u16 16),Z3566,Z3566⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4900 u78 78) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1838 4),(R (R (R Z5451 u27 27) u91 91) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),(R Z6787 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3787,(R Z7438 u16 16),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4212,Z7638,(R u68 Z172 68)⟩,⟨Z1135,(R Z5070 u124 124),Z1135,Z1135⟩,⟨(R Z2055 u48 48),(R Z5671 u106 106),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2979 121),Z6955,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4551,(R (R Z7740 u30 30) u64 64),(R u65 Z421 65)⟩,⟨Z1338,(R (R Z5217 u27 27) u91 91),Z1338,Z1338⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z5859 u120 120),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3352,Z7109,Z3352,Z3352⟩⟩,⟨⟨Z725,(R (R (R Z4807 u27 27) u78 78) u91 91),(R Z7842 u64 64),Z725⟩,⟨(R u65 Z1700 65),Z5335,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z6642 u111 111),Z2645,Z2645⟩,⟨Z3619,(R Z7247 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u4 Z984 4),(R Z4927 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2763 53),(R Z6829 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3837,(R Z7457 u16 16),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R Z7462 u16 16),(R u1 Z7 1)⟩,⟨(R u68 Z999 68),(R Z4934 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R (R Z5478 u27 27) u91 91) u124 124),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2788 117),Z6835,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4245,(R Z7644 u30 30),(R u65 Z202 65)⟩,⟨Z1154,(R Z5078 u106 106),Z1154,Z1154⟩,⟨(R u112 Z2067 112),Z5693,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3001 57),(R Z6970 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4567 u106 106),(R Z7750 u30 30),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u32 Z1412 32),Z5223,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2368,(R Z5867 u124 124),Z2368,Z2368⟩,⟨Z3373,Z7119,Z3373,Z3373⟩⟩,⟨⟨(R u77 Z733 77),(R (R (R Z4812 u27 27) u78 78) u91 91),(R Z7848 u64 64),(R u77 Z733 77)⟩,⟨Z1720,Z5357,Z1720,Z1720⟩,⟨Z2658,Z6666,Z2658,Z2658⟩,⟨Z3642,(R (R Z7254 u30 30) u111 111),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3883,(R (R Z7480 u16 16) u111 111),(R u65 Z27 65)⟩,⟨(R u53 Z1043 53),(R (R Z4964 u27 27) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1959,(R (R (R Z5507 u27 27) u91 91) u124 124),Z1959,Z1959⟩,⟨(R u117 Z2845 117),Z6858,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z270,(R (R (R Z4330 u27 27) u91 91) u106 106),Z7674,Z270⟩,⟨Z1182,(R Z5111 u120 120),Z1182,Z1182⟩,⟨Z2154,Z5720,Z2154,Z2154⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6999 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z515,Z4619,(R Z7781 u64 64),Z515⟩,⟨(R u77 Z1476 77),Z5259,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u112 Z2495 112),Z6022,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3427,Z7139,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z825 1),(R Z4854 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1771,(R Z5386 u120 120),Z1771,Z1771⟩,⟨Z2678,(R Z6721 u30 30),Z2678,Z2678⟩,⟨Z3696,(R (R Z7291 u64 64) u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4076,(R Z7521 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1101 u30 30),(R Z5015 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1978,(R Z5545 u106 106),Z1978,Z1978⟩,⟨(R u57 Z2922 57),(R Z6886 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z328,(R (R Z4363 u27 27) u91 91),Z7700,Z328⟩,⟨(R u57 Z1253 57),Z5163,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2217,(R (R Z5757 u106 106) u120 120),Z2217,Z2217⟩,⟨(R Z3207 u125 125),Z7032,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4747 u78 78) u120 120),Z7808,(R u4 Z566 4)⟩,⟨(R u32 Z1555 32),Z5284,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6294 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3505,Z7168,Z3505,Z3505⟩⟩,⟨⟨Z899,(R Z4889 u78 78),Z899,Z899⟩,⟨Z1817,(R (R Z5426 u27 27) u91 91),Z1817,Z1817⟩,⟨(R u53 Z2725 53),Z6755,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3756,(R (R Z7424 u16 16) u30 30),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4142,(R Z7588 u30 30),(R u68 Z161 68)⟩,⟨Z1121,(R Z5052 u120 120),Z1121,Z1121⟩,⟨(R Z2025 u111 111),(R Z5585 u124 124),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2947 57),(R Z6935 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4501 u124 124),(R Z7724 u111 111),(R u68 Z371 68)⟩,⟨Z1325,Z5202,Z1325,Z1325⟩,⟨Z2256,Z5810,Z2256,Z2256⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7081 u16 16) u64 64),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R Z4782 u78 78),(R Z7829 u64 64),(R u109 (R u77 Z644 77) 109)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5321 u27 27) u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2606,Z6442,Z2606,Z2606⟩,⟨Z3586,(R (R Z7201 u16 16) u64 64),Z3586,Z3586⟩⟩,⟨⟨(R Z964 u91 91),Z4905,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1857 68),(R (R Z5458 u27 27) u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),Z6795,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3801,(R (R Z7443 u16 16) u64 64),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R Z7466 u16 16),(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),Z4940,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,(R (R (R Z5495 u27 27) u91 91) u120 120),Z1937,Z1937⟩,⟨(R u53 Z2807 53),(R Z6839 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z4255 u27 27) u91 91),(R Z7648 u30 30),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1161,(R (R Z5090 u27 27) u91 91),Z1161,Z1161⟩,⟨(R u57 Z2086 57),(R Z5699 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3013 57),(R Z6979 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z459,(R (R Z4576 u106 106) u120 120),(R Z7757 u30 30),Z459⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5231 u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2388 112),(R Z5871 u120 120),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3382,Z7124,Z3382,Z3382⟩⟩,⟨⟨(R u77 Z742 77),(R (R Z4823 u78 78) u124 124),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1735,Z5362,Z1735,Z1735⟩,⟨Z2662,Z6682,Z2662,Z2662⟩,⟨Z3671,(R Z7264 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3963 u124 124),(R (R Z7485 u16 16) u64 64),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),Z4973,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1965,Z5526,Z1965,Z1965⟩,⟨Z2869,(R Z6868 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4347 u27 27) u91 91),(R Z7684 u64 64),(R Z280 u78 78)⟩,⟨(R u32 Z1197 32),(R Z5135 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2161,Z5742,Z2161,Z2161⟩,⟨(R Z3179 u64 64),Z7012,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z532,(R (R Z4709 u120 120) u124 124),Z7789,Z532⟩,⟨(R u77 Z1487 77),Z5266,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u112 Z2499 112),Z6082,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3456,Z7143,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4859 u78 78) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z5404 u120 120),Z1788,Z1788⟩,⟨Z2683,(R Z6733 u16 16),Z2683,Z2683⟩,⟨Z3713,(R Z7402 u16 16),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4088,(R Z7556 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,(R Z5019 u106 106),Z1105,Z1105⟩,⟨Z1986,Z5553,Z1986,Z1986⟩,⟨(R u121 Z2930 121),(R Z6891 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z333,(R (R Z4368 u27 27) u91 91),Z7707,Z333⟩,⟨(R u121 Z1271 121),(R Z5183 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,(R Z5774 u106 106),Z2230,Z2230⟩,⟨(R Z3232 u64 64),(R Z7038 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4756 u78 78),Z7813,(R u68 Z581 68)⟩,⟨(R u32 Z1562 32),(R Z5303 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2581,(R (R Z6310 u16 16) u30 30),Z2581,Z2581⟩,⟨Z3531,(R Z7188 u16 16),Z3531,Z3531⟩⟩,⟨⟨Z908,(R Z4893 u78 78),Z908,Z908⟩,⟨(R u4 Z1827 4),(R (R Z5430 u27 27) u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),(R Z6763 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3776,(R Z7429 u16 16),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4177 u124 124),(R Z7617 u64 64),(R u68 Z165 68)⟩,⟨Z1125,(R (R Z5058 u27 27) u91 91),Z1125,Z1125⟩,⟨(R Z2029 u111 111),Z5661,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2951 57),(R Z6939 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4519,(R Z7729 u64 64),(R u68 Z378 68)⟩,⟨Z1330,Z5206,Z1330,Z1330⟩,⟨(R Z2268 u48 48),(R Z5815 u124 124),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3319,Z7087,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z675 u13 13) u16 16) u30 30),(R Z4793 u78 78),(R Z7834 u111 111),(R (R (R Z675 u13 13) u16 16) u30 30)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z5325 u27 27) u91 91),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2610,Z6526,Z2610,Z2610⟩,⟨Z3594,(R Z7237 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R Z969 u91 91),Z4915,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1863 68),(R (R Z5462 u27 27) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2755 53),Z6820,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3826,(R (R Z7448 u16 16) u30 30),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R (R Z7471 u16 16) u111 111),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R (R Z4954 u27 27) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1946,(R (R (R Z5499 u27 27) u91 91) u120 120),Z1946,Z1946⟩,⟨(R u53 Z2817 53),(R (R Z6845 u30 30) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z4290,Z7658,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1169,(R (R Z5096 u27 27) u91 91),Z1169,Z1169⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5703 u120 120),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R Z3050 u91 91) u124 124),Z6985,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4588 u106 106),(R (R Z7762 u30 30) u64 64),(R Z487 u78 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5247,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2421,Z5962,Z2421,Z2421⟩,⟨Z3412,(R Z7128 u30 30),Z3412,Z3412⟩⟩,⟨⟨(R u112 Z791 112),(R Z4843 u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1750,Z5371,Z1750,Z1750⟩,⟨Z2667,(R (R Z6706 u64 64) u111 111),Z2667,Z2667⟩,⟨Z3677,Z7279,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4007 u78 78),Z7499,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z4996,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1970,Z5531,Z1970,Z1970⟩,⟨(R Z2883 u64 64),Z6874,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z301,(R (R (R Z4354 u27 27) u91 91) u120 120),(R Z7688 u30 30),Z301⟩,⟨Z1209,Z5139,Z1209,Z1209⟩,⟨Z2194,Z5746,Z2194,Z2194⟩,⟨(R Z3183 u30 30),(R Z7019 u111 111),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4728 u124 124),(R Z7793 u64 64),(R Z544 u91 91)⟩,⟨Z1535,(R Z5272 u106 106),Z1535,Z1535⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6125,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3488,(R Z7151 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z885,(R (R Z4866 u78 78) u106 106),Z885,Z885⟩,⟨Z1802,(R Z5414 u120 120),Z1802,Z1802⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6738 u30 30),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3725,(R (R Z7410 u16 16) u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4116,(R Z7566 u64 64),(R u4 Z147 4)⟩,⟨Z1113,(R Z5026 u124 124),Z1113,Z1113⟩,⟨Z2001,Z5558,Z2001,Z2001⟩,⟨(R u121 Z2936 121),(R Z6900 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4384 u106 106),Z7713,(R u4 Z341 4)⟩,⟨Z1290,(R Z5189 u120 120),Z1290,Z1290⟩,⟨(R Z2238 u111 111),(R (R Z5780 u106 106) u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3237,(R Z7071 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4765 u78 78) u124 124),Z7818,(R u68 Z589 68)⟩,⟨Z1573,(R Z5309 u120 120),Z1573,Z1573⟩,⟨Z2597,(R Z6330 u16 16),Z2597,Z2597⟩,⟨Z3550,(R Z7193 u16 16),Z3550,Z3550⟩⟩,⟨⟨Z916,(R Z4897 u78 78),Z916,Z916⟩,⟨(R u4 Z1834 4),(R (R Z5448 u27 27) u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),(R Z6784 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3783,(R (R Z7433 u16 16) u64 64),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4195 u27 27) u91 91),(R Z7632 u64 64),(R u68 Z169 68)⟩,⟨Z1129,(R Z5063 u106 106),Z1129,Z1129⟩,⟨Z2040,(R (R Z5668 u106 106) u120 120),Z2040,Z2040⟩,⟨(R u57 Z2955 57),(R (R Z6943 u16 16) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4541 u124 124),(R Z7735 u30 30),(R u1 Z389 1)⟩,⟨Z1335,(R (R (R Z5212 u27 27) u91 91) u106 106),Z1335,Z1335⟩,⟨(R u109 (R u77 Z2328 77) 109),Z5855,(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,⟨Z3339,(R Z7106 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z722,(R (R (R Z4802 u27 27) u78 78) u91 91),Z7838,Z722⟩,⟨(R u65 Z1692 65),(R Z5330 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R Z6626 u64 64),Z2634,Z2634⟩,⟨Z3614,Z7244,Z3614,Z3614⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4922 u27 27) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),(R (R (R Z5468 u27 27) u91 91) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2759 53),Z6825,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3830,(R (R (R Z7452 u16 16) u30 30) u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R Z7475 u16 16),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),(R (R Z4960 u27 27) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1950,(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),Z1950,Z1950⟩,⟨(R u53 Z2821 53),Z6851,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z249,(R (R Z4314 u27 27) u91 91),(R Z7666 u64 64),Z249⟩,⟨Z1178,(R (R Z5100 u27 27) u91 91),Z1178,Z1178⟩,⟨Z2147,(R Z5708 u106 106),Z2147,Z2147⟩,⟨(R Z3073 u64 64),Z6990,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4609 u124 124),(R (R Z7766 u30 30) u111 111),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1470 u13 13) u30 30),(R Z5255 u124 124),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨(R u112 Z2491 112),Z6006,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3420,(R Z7133 u30 30),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z814 1),(R Z4848 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u106 106),(R Z5377 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2672,(R Z6716 u16 16),Z2672,Z2672⟩,⟨Z3689,(R Z7286 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4037 u78 78) u124 124),(R Z7512 u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,Z5000,Z1088,Z1088⟩,⟨Z1974,(R Z5538 u120 120),Z1974,Z1974⟩,⟨(R u57 Z2917 57),Z6879,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z306,(R (R (R Z4358 u27 27) u91 91) u124 124),(R Z7693 u30 30),Z306⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5154 u106 106) u124 124),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2207,(R Z5751 u124 124),Z2207,Z2207⟩,⟨Z3200,Z7027,Z3200,Z3200⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4741 u78 78) u106 106),Z7803,(R u4 Z554 4)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5280,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6210,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3496,Z7163,Z3496,Z3496⟩⟩,⟨⟨Z892,(R (R Z4872 u78 78) u120 120),Z892,Z892⟩,⟨Z1813,(R (R Z5420 u27 27) u91 91),Z1813,Z1813⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6747 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3732,(R Z7417 u16 16),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4126,Z7576,(R u4 Z156 4)⟩,⟨Z1117,(R Z5044 u124 124),Z1117,Z1117⟩,⟨Z2010,Z5576,Z2010,Z2010⟩,⟨(R u121 Z2943 121),Z6913,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4412 u124 124),(R Z7720 u111 111),(R u68 Z361 68)⟩,⟨(R Z1311 u30 30),Z5196,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2242,(R (R Z5787 u106 106) u124 124),Z2242,Z2242⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7076 u16 16),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),(R (R Z4774 u78 78) u106 106),(R Z7822 u64 64),(R u109 (R u77 Z638 77) 109)⟩,⟨Z1599,(R (R Z5315 u27 27) u91 91),Z1599,Z1599⟩,⟨Z2601,(R Z6342 u16 16),Z2601,Z2601⟩,⟨Z3568,(R Z7197 u16 16),Z3568,Z3568⟩⟩,⟨⟨Z944,(R (R Z4901 u78 78) u124 124),Z944,Z944⟩,⟨(R u68 Z1848 68),(R (R Z5452 u27 27) u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),(R Z6789 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3789,(R Z7439 u16 16),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4214 u106 106),Z7639,(R u68 Z173 68)⟩,⟨Z1137,Z5071,Z1137,Z1137⟩,⟨(R Z2056 u48 48),Z5675,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2981 121),(R Z6958 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4552,(R Z7743 u30 30),(R u65 Z422 65)⟩,⟨Z1339,(R (R (R Z5218 u27 27) u91 91) u120 120),Z1339,Z1339⟩,⟨Z2348,(R Z5860 u124 124),Z2348,Z2348⟩,⟨Z3353,Z7113,Z3353,Z3353⟩⟩,⟨⟨(R (R Z726 u13 13) u16 16),(R (R (R Z4808 u27 27) u78 78) u91 91),(R Z7843 u111 111),(R (R Z726 u13 13) u16 16)⟩,⟨Z1706,(R Z5337 u124 124),Z1706,Z1706⟩,⟨Z2646,Z6646,Z2646,Z2646⟩,⟨Z3620,(R Z7248 u30 30),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z986 4),Z4928,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),(R (R (R Z5472 u27 27) u91 91) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2784 117),Z6830,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3841,(R (R Z7458 u16 16) u111 111),Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R Z7463 u16 16),(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),Z4935,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,(R (R Z5479 u27 27) u91 91),Z1924,Z1924⟩,⟨(R u117 Z2789 117),(R Z6836 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z4247,(R Z7645 u30 30),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1157,Z5082,Z1157,Z1157⟩,⟨(R u112 Z2071 112),(R Z5695 u124 124),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z3002 57),(R Z6972 u30 30),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4573 u106 106) u120 120),(R (R Z7751 u30 30) u111 111),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u32 Z1413 32),(R Z5225 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 (R u109 Z2376 109) 112),Z5868,(R u112 (R u109 Z2376 109) 112),(R u112 (R u109 Z2376 109) 112)⟩,⟨Z3375,Z7120,Z3375,Z3375⟩⟩,⟨⟨(R u77 Z734 77),(R Z4814 u78 78),(R (R Z7850 u64 64) u111 111),(R u77 Z734 77)⟩,⟨Z1726,Z5358,Z1726,Z1726⟩,⟨Z2659,(R Z6670 u64 64),Z2659,Z2659⟩,⟨Z3645,(R Z7255 u30 30),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,(R (R Z7482 u16 16) u64 64),(R u65 Z29 65)⟩,⟨Z1044,(R (R Z4965 u27 27) u91 91),Z1044,Z1044⟩,⟨Z1961,(R (R Z5508 u27 27) u91 91),Z1961,Z1961⟩,⟨(R u117 Z2846 117),Z6859,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4331 u27 27) u91 91) u106 106),(R Z7677 u64 64),(R Z275 u78 78)⟩,⟨(R u32 Z1184 32),(R Z5112 u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2157,(R Z5722 u124 124),Z2157,Z2157⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7000 u30 30) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4620,Z7783,(R Z517 u27 27)⟩,⟨(R u77 Z1479 77),Z5263,(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u112 Z2496 112),(R Z6026 u64 64),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3428,Z7140,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4855 u78 78) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1776,(R Z5387 u124 124),Z1776,Z1776⟩,⟨Z2679,Z6722,Z2679,Z2679⟩,⟨Z3707,(R Z7292 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4080,(R (R Z7530 u30 30) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1102 u30 30),(R Z5016 u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1981,(R (R Z5547 u106 106) u120 120),Z1981,Z1981⟩,⟨(R u57 Z2927 57),Z6888,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z329,(R (R Z4364 u27 27) u91 91),Z7701,Z329⟩,⟨(R u57 Z1254 57),Z5164,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2223,(R (R Z5758 u106 106) u124 124),Z2223,Z2223⟩,⟨(R Z3208 u125 125),(R Z7033 u64 64),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4748 u78 78) u124 124),Z7810,(R u68 Z574 68)⟩,⟨(R u32 Z1556 32),(R Z5299 u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6298 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3521,(R Z7169 u64 64),Z3521,Z3521⟩⟩,⟨⟨Z901,(R (R Z4890 u78 78) u120 120),Z901,Z901⟩,⟨Z1818,(R (R (R Z5427 u27 27) u91 91) u120 120),Z1818,Z1818⟩,⟨(R u53 Z2726 53),Z6757,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3757,(R Z7425 u16 16),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4166,(R (R Z7596 u30 30) u64 64),(R u68 Z162 68)⟩,⟨Z1122,(R Z5053 u120 120),Z1122,Z1122⟩,⟨Z2026,Z5654,Z2026,Z2026⟩,⟨(R u57 Z2948 57),(R (R Z6936 u16 16) u30 30),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4502 u124 124),(R Z7726 u64 64),(R u68 Z372 68)⟩,⟨Z1326,Z5203,Z1326,Z1326⟩,⟨Z2258,(R Z5812 u120 120),Z2258,Z2258⟩,⟨(R u112 Z3293 112),Z7083,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R (R (R Z4784 u27 27) u78 78) u91 91),(R (R Z7831 u64 64) u111 111),(R u109 (R u77 Z645 77) 109)⟩,⟨(R u32 Z1611 32),(R (R Z5322 u27 27) u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2607,(R Z6446 u64 64),Z2607,Z2607⟩,⟨Z3589,Z7220,Z3589,Z3589⟩⟩,⟨⟨Z966,(R (R Z4906 u27 27) u91 91),Z966,Z966⟩,⟨(R u68 Z1859 68),(R (R Z5459 u27 27) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6809,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3803,(R (R Z7444 u16 16) u30 30),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R (R Z7467 u16 16) u64 64),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),(R Z4942 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1939,(R (R (R Z5496 u27 27) u91 91) u124 124),Z1939,Z1939⟩,⟨(R u53 Z2808 53),(R Z6842 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4258,(R (R Z7651 u30 30) u64 64),(R u65 Z213 65)⟩,⟨Z1162,(R (R Z5091 u27 27) u91 91),Z1162,Z1162⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5700,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z3036 121),Z6980,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z461,(R (R Z4577 u106 106) u124 124),(R (R Z7758 u30 30) u64 64),Z461⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5232 u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2418,(R Z5872 u124 124),Z2418,Z2418⟩,⟨Z3384,(R Z7125 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R u77 Z743 77),(R Z4825 u78 78),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1736,(R Z5363 u106 106),Z1736,Z1736⟩,⟨Z2663,(R Z6686 u64 64),Z2663,Z2663⟩,⟨Z3672,Z7272,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R Z7486 u16 16) u111 111),(R u65 Z33 65)⟩,⟨(R u117 Z1059 117),(R Z4976 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,(R Z5528 u120 120),Z1966,Z1966⟩,⟨Z2878,Z6870,Z2878,Z2878⟩⟩,⟨⟨Z281,(R (R Z4349 u27 27) u91 91),(R Z7685 u111 111),Z281⟩,⟨(R u32 Z1200 32),Z5136,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2162,(R Z5743 u120 120),Z2162,Z2162⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7015 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4711 u120 120) u124 124),(R Z7790 u64 64),(R Z540 u91 91)⟩,⟨(R Z1495 u125 125),Z5267,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u112 Z2500 112),Z6094,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3458,(R Z7144 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z859,(R (R Z4862 u78 78) u106 106),Z859,Z859⟩,⟨Z1789,Z5407,Z1789,Z1789⟩,⟨Z2684,Z6734,Z2684,Z2684⟩,⟨Z3715,(R Z7405 u16 16),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4104,(R Z7560 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1107,(R Z5020 u106 106),Z1107,Z1107⟩,⟨Z1995,(R Z5555 u120 120),Z1995,Z1995⟩,⟨(R u121 Z2932 121),Z6892,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z334,Z4376,Z7708,Z334⟩,⟨(R u121 Z1279 121),Z5186,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,(R (R Z5776 u106 106) u124 124),Z2235,Z2235⟩,⟨(R Z3233 u64 64),(R Z7043 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4758 u78 78) u106 106),(R Z7814 u64 64),(R u68 Z583 68)⟩,⟨(R u32 Z1563 32),Z5305,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2582,(R Z6318 u16 16),Z2582,Z2582⟩,⟨Z3533,(R Z7190 u16 16),Z3533,Z3533⟩⟩,⟨⟨Z911,(R (R Z4894 u78 78) u120 120),Z911,Z911⟩,⟨(R u4 Z1828 4),(R (R Z5443 u27 27) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),(R Z6781 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3778,(R Z7430 u16 16),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4192,(R Z7622 u64 64),(R u68 Z166 68)⟩,⟨Z1126,Z5059,Z1126,Z1126⟩,⟨Z2030,Z5662,Z2030,Z2030⟩,⟨(R u57 Z2952 57),(R Z6940 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4520,(R (R Z7731 u64 64) u111 111),(R u68 Z379 68)⟩,⟨Z1331,(R (R Z5208 u27 27) u91 91),Z1331,Z1331⟩,⟨(R u112 Z2273 112),Z5816,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3331,(R Z7094 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z676 u13 13) u16 16) u30 30),(R Z4798 u78 78),Z7835,(R (R (R Z676 u13 13) u16 16) u30 30)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R Z5326 u27 27) u91 91),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2611,(R Z6530 u64 64),Z2611,Z2611⟩,⟨Z3595,(R Z7238 u30 30),Z3595,Z3595⟩⟩,⟨⟨Z970,Z4916,Z970,Z970⟩,⟨(R u68 Z1864 68),(R (R Z5463 u27 27) u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2756 53),Z6821,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3827,(R (R Z7449 u16 16) u30 30),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R Z7472 u16 16),(R u1 Z16 1)⟩,⟨(R u68 Z1016 68),(R (R Z4955 u27 27) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1947,(R (R (R Z5500 u27 27) u91 91) u124 124),Z1947,Z1947⟩,⟨(R u53 Z2818 53),(R Z6846 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z228,(R Z4298 u120 120),(R Z7659 u64 64),Z228⟩,⟨Z1172,(R (R Z5097 u27 27) u91 91),Z1172,Z1172⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5704 u120 120),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3060,Z6986,Z3060,Z3060⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4600,(R (R Z7763 u30 30) u111 111),(R (R Z488 u78 78) u106 106)⟩,⟨Z1447,(R Z5248 u106 106),Z1447,Z1447⟩,⟨(R (R Z2422 u45 45) u48 48),(R Z5970 u16 16),(R (R Z2422 u45 45) u48 48),(R (R Z2422 u45 45) u48 48)⟩,⟨Z3413,(R Z7129 u30 30),Z3413,Z3413⟩⟩,⟨⟨(R u112 Z793 112),(R (R Z4845 u78 78) u120 120),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R Z1760 u106 106),Z5372,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2668,(R Z6709 u64 64),Z2668,Z2668⟩,⟨Z3682,(R Z7282 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4010 u78 78) u106 106),Z7501,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),Z4997,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,(R Z5532 u106 106),Z1971,Z1971⟩,⟨(R Z2885 u64 64),Z6876,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z302,(R (R (R Z4355 u27 27) u91 91) u120 120),(R Z7689 u30 30),Z302⟩,⟨Z1211,(R Z5145 u124 124),Z1211,Z1211⟩,⟨Z2195,(R (R Z5747 u120 120) u124 124),Z2195,Z2195⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7021 u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4736 u27 27) u78 78) u91 91),(R (R Z7795 u64 64) u111 111),(R Z545 u91 91)⟩,⟨Z1544,(R (R Z5273 u106 106) u120 120),Z1544,Z1544⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6146,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3489,Z7159,Z3489,Z3489⟩⟩,⟨⟨Z887,(R (R Z4867 u78 78) u106 106),Z887,Z887⟩,⟨Z1803,(R Z5416 u124 124),Z1803,Z1803⟩,⟨(R (R Z2714 u120 120) u124 124),Z6739,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3726,(R Z7411 u16 16),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4118,Z7567,(R u4 Z149 4)⟩,⟨Z1114,Z5027,Z1114,Z1114⟩,⟨Z2004,Z5572,Z2004,Z2004⟩,⟨(R u121 Z2937 121),(R Z6902 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4398,(R Z7715 u111 111),(R u4 Z346 4)⟩,⟨Z1291,(R Z5191 u124 124),Z1291,Z1291⟩,⟨Z2239,(R Z5782 u106 106),Z2239,Z2239⟩,⟨Z3242,(R (R Z7072 u16 16) u30 30),Z3242,Z3242⟩⟩,⟨⟨(R u68 Z590 68),(R Z4767 u78 78),Z7819,(R u68 Z590 68)⟩,⟨Z1593,(R Z5310 u124 124),Z1593,Z1593⟩,⟨Z2598,(R Z6334 u16 16),Z2598,Z2598⟩,⟨Z3563,(R Z7194 u16 16),Z3563,Z3563⟩⟩,⟨⟨Z917,(R (R (R Z4898 u78 78) u120 120) u124 124),Z917,Z917⟩,⟨(R u4 Z1836 4),(R (R Z5449 u27 27) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),(R Z6785 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3784,(R (R Z7434 u16 16) u30 30),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4208,(R Z7633 u30 30),(R u68 Z170 68)⟩,⟨Z1130,Z5064,Z1130,Z1130⟩,⟨Z2046,(R (R Z5669 u106 106) u124 124),Z2046,Z2046⟩,⟨(R u57 Z2956 57),(R Z6944 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4548,(R Z7736 u30 30),(R u65 Z415 65)⟩,⟨Z1336,(R (R Z5213 u27 27) u91 91),Z1336,Z1336⟩,⟨(R u109 (R u77 Z2330 77) 109),Z5856,(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,⟨Z3341,Z7107,Z3341,Z3341⟩⟩,⟨⟨Z723,(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),(R Z7839 u64 64),Z723⟩,⟨(R u65 Z1694 65),Z5331,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,Z6630,Z2635,Z2635⟩,⟨Z3615,(R Z7245 u111 111),Z3615,Z3615⟩⟩,⟨⟨(R u4 Z980 4),Z4925,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),(R (R (R (R Z5469 u27 27) u91 91) u106 106) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2761 53),(R Z6826 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3833,(R Z7455 u16 16),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R (R Z7476 u16 16) u111 111),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R (R Z4961 u27 27) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1951,(R (R (R Z5504 u27 27) u91 91) u120 120),Z1951,Z1951⟩,⟨(R u53 Z2822 53),(R Z6853 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z250,(R (R Z4316 u27 27) u91 91),(R Z7670 u111 111),Z250⟩,⟨Z1179,(R (R Z5101 u27 27) u91 91),Z1179,Z1179⟩,⟨Z2149,(R (R Z5714 u106 106) u124 124),Z2149,Z2149⟩,⟨(R Z3074 u64 64),(R Z6991 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z493,(R Z4612 u124 124),(R (R (R Z7767 u30 30) u64 64) u111 111),Z493⟩,⟨(R (R Z1471 u13 13) u30 30),Z5256,(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,⟨(R u112 Z2492 112),Z6010,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3422,(R (R Z7134 u30 30) u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4849 u78 78) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u106 106),(R (R Z5379 u106 106) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2673,Z6718,Z2673,Z2673⟩,⟨Z3690,(R Z7287 u111 111),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4057,Z7514,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1097 u30 30),Z5001,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1975,(R Z5539 u124 124),Z1975,Z1975⟩,⟨(R u57 Z2918 57),(R Z6880 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z315,(R (R (R Z4359 u27 27) u91 91) u124 124),(R (R Z7694 u30 30) u111 111),Z315⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5156 u106 106),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2210,Z5752,Z2210,Z2210⟩,⟨Z3202,(R Z7028 u111 111),Z3202,Z3202⟩⟩,⟨⟨(R u4 Z555 4),(R Z4742 u78 78),Z7804,(R u4 Z555 4)⟩,⟨(R Z1551 u78 78),(R Z5281 u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6214,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3498,Z7165,Z3498,Z3498⟩⟩,⟨⟨Z894,(R (R Z4873 u78 78) u124 124),Z894,Z894⟩,⟨Z1814,(R (R (R Z5421 u27 27) u91 91) u106 106),Z1814,Z1814⟩,⟨(R u53 Z2721 53),(R Z6749 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3750,(R Z7421 u16 16),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4129 u27 27) u91 91),(R Z7577 u64 64),(R u4 Z157 4)⟩,⟨Z1118,Z5045,Z1118,Z1118⟩,⟨Z2016,(R (R Z5581 u120 120) u124 124),Z2016,Z2016⟩,⟨(R u121 Z2944 121),(R Z6916 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4414,Z7721,(R u68 Z365 68)⟩,⟨(R Z1313 u30 30),Z5197,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2245,(R Z5788 u106 106),Z2245,Z2245⟩,⟨(R Z3259 u125 125),(R Z7077 u16 16),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u77 Z639 77),(R Z4779 u78 78),Z7823,(R u77 Z639 77)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5316 u27 27) u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2602,(R (R Z6346 u16 16) u64 64),Z2602,Z2602⟩,⟨Z3570,(R Z7198 u16 16),Z3570,Z3570⟩⟩,⟨⟨Z947,(R (R Z4902 u78 78) u124 124),Z947,Z947⟩,⟨(R u68 Z1851 68),(R (R Z5453 u27 27) u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),(R (R Z6790 u16 16) u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3794,(R Z7440 u16 16),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4216 u106 106),Z7641,(R u68 Z174 68)⟩,⟨Z1146,Z5072,Z1146,Z1146⟩,⟨(R u112 Z2058 112),(R Z5677 u124 124),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6961 u30 30),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4553 u106 106),(R Z7744 u30 30),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1340,(R (R (R Z5219 u27 27) u91 91) u124 124),Z1340,Z1340⟩,⟨Z2365,(R Z5861 u124 124),Z2365,Z2365⟩,⟨Z3355,(R Z7115 u111 111),Z3355,Z3355⟩⟩,⟨⟨(R (R Z729 u13 13) u16 16),(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),Z7844,(R (R Z729 u13 13) u16 16)⟩,⟨Z1712,Z5352,Z1712,Z1712⟩,⟨Z2647,(R Z6650 u64 64),Z2647,Z2647⟩,⟨Z3633,(R Z7250 u30 30),Z3633,Z3633⟩⟩,⟨⟨(R u4 Z987 4),Z4931,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5475 u27 27) u91 91),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2785 117),Z6831,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3854,(R Z7459 u16 16),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31643 ok31643)
