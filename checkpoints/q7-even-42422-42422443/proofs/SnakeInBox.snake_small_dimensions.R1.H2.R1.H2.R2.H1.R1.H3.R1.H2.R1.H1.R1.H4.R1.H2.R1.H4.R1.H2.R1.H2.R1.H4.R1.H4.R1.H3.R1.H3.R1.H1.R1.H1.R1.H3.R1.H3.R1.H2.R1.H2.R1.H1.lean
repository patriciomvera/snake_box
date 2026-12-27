import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s29034 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 56628003282983) (lf 116553870114844) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 1144026463994642508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859755) (lf 127558584336488) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 3408255) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511117) (lf 927828389891833886) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 1022398488668962828) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 828750302298963988) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 1135002772535476270) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337364) (lf 1135001672419639340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839151175) (lf 140754333909014) (lf 5839151175) (lf 5839151175)) (node (lf 2056315) (lf 828753601639153702) (lf 2056315) (lf 2056315))) (node (node (lf 102265185853586) (lf 1035944471454072916) (lf 102265185853586) (lf 102265185853586)) (node (lf 4228341807) (lf 139646433181748) (lf 4228341807) (lf 4228341807)) (node (lf 811075) (lf 140754334040102) (lf 811075) (lf 811075)) (node (lf 3227927) (lf 990896384243122236) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3227993) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 138546787041308) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 1026933971449806926) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 936836692819181580) (lf 16980484325) (lf 16980484325))) (node (node (lf 80999653353768227677749252) (lf 9060433948) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189316623) (lf 837756398552432670) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 140752723214348) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 990896381558767636) (lf 1859763) (lf 1859763))) (node (node (lf 83417800140907063963435012) (lf 139646903238708) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638710399003) (lf 1135002771930923054) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287332425) (lf 137999716450340) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224522429) (lf 140750240350270) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2080595983) (lf 138547391594586) (lf 2080595983) (lf 2080595983)) (node (lf 140200551866527) (lf 113256140750902) (lf 140200551866527) (lf 140200551866527)) (node (lf 8707908163813707907236) (lf 1130517868027969592) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211559))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 15637881001) (lf 1035941170838618140) (lf 15637881001) (lf 15637881001)) (node (lf 13893197963) (lf 9371981933915436531796) (lf 13893197963) (lf 13893197963)) (node (lf 17114718439) (lf 720657313769357326) (lf 17114718439) (lf 17114718439))) (node (node (lf 81605370723237347941498886) (lf 86870344810526) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458745999) (lf 1134993975838195742) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 140752723230734) (lf 14430150867) (lf 14430150867)) (node (lf 8523800679) (lf 990888685111476246) (lf 8523800679) (lf 8523800679))) (node (node (lf 711652314142883974) (lf 102263641866298) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224218816401005428890) (lf 9371909855430677545006) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696388194831515674) (lf 15235514528) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2105597) (lf 1153024869706203172) (lf 2105597) (lf 2105597))) (node (node (lf 855771900802187414) (lf 1144039658134208519) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 97322144410151951708749891) (lf 139646433230902) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731273498697) (lf 140754334220348) (lf 57731273498697) (lf 57731273498697)) (lf 3375413))) (node (node (node (lf 1253511) (lf 3391859) (lf 1253511) (lf 1253511)) (node (lf 1417261) (lf 138546787336220) (lf 1417261) (lf 1417261)) (node (lf 130306960662733) (lf 138546787385434) (lf 130306960662733) (lf 130306960662733)) (node (lf 17248886993) (lf 990883187016384526) (lf 17248886993) (lf 17248886993))) (node (node (lf 5435957261) (lf 1135001673023848492) (lf 5435957261) (lf 5435957261)) (node (lf 11879686313) (lf 9297996777246626889772) (lf 11879686313) (lf 11879686313)) (node (lf 134705007239381) (lf 1044959918052671508) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577667257) (lf 120957017735194) (lf 16577667257) (lf 16577667257))) (node (node (lf 12416393365) (lf 963883578881130574) (lf 12416393365) (lf 12416393365)) (node (lf 4094009373) (lf 963872580610506804) (lf 4094009373) (lf 4094009373)) (node (lf 8523620383) (lf 1044959919126413348) (lf 8523620383) (lf 8523620383)) (node (lf 3178765) (lf 1153024870511509552) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 927836086473162780) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 1144016568389943354) (lf 125908377247941) (lf 125908377247941)) (node (lf 892971) (lf 1022435875957178438) (lf 892971) (lf 892971)) (lf 3473723)))) (node (node (node (node (lf 548875) (lf 3490125) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 125351036878876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 954876377143345230) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023323630321834) (lf 140753059471464) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 1026907583170379806) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300559) (lf 1022407284762116108) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056437) (lf 936836693356052500) (lf 2056437) (lf 2056437))) (node (node (lf 14161191059) (lf 102263507337268) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 9371981911925203976236) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1022408385213284378) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 936845490254381104) (lf 1007675) (lf 1007675))) (node (node (lf 15944730714125) (lf 117656670388310) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309023) (lf 1135032458745249844) (lf 4228309023) (lf 4228309023)) (node (lf 1859747) (lf 1022425978875985968) (lf 1859747) (lf 1859747)) (node (lf 3162395) (lf 1153030368875036732) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 102261024309276) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 9371972923417646891086) (lf 14564335817) (lf 14564335817)) (node (lf 16980484269) (lf 6936714439023520940044) (lf 16980484269) (lf 16980484269))) (node (node (lf 112711552835723) (lf 126452897726492) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637770711055) (lf 7896134291938117009438) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396644407632368042000) (lf 1022401787338113038) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389566549) (lf 720660612841160726) (lf 8389566549) (lf 8389566549))) (node (node (lf 83572884127876) (lf 113258757996598) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178115550791936065562) (lf 837765194645454894) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691792317210438565912) (lf 124807187529788) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9445872513900345000124) (lf 140751448309840) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4228112407) (lf 139647037456474) (lf 4228112407) (lf 4228112407)) (node (lf 1144019321196232862) (lf 1135023662652096566) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731273252903) (lf 140754334187576) (lf 57731273252903) (lf 57731273252903)) (lf 3326247))) (node (node (node (lf 1237127) (lf 3424615) (lf 1237127) (lf 1237127)) (node (lf 3959791659) (lf 116554273030172) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 1035945568885227606) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 990876589946519566) (lf 17114718383) (lf 17114718383))) (node (node (lf 113810124955787) (lf 1035914784774340638) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781505959783715651726) (lf 1134993975838244894) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 137999447916564) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 1153024868766679062) (lf 7986798647) (lf 7986798647))) (node (node (lf 963857191810515078) (lf 1035930177937129530) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094124077) (lf 1144009971320176686) (lf 4094124077) (lf 4094124077)) (node (lf 16913244372) (lf 17181728928) (lf 16913244372) (lf 16913244372)) (node (lf 3326211) (lf 1153018272770555942) (lf 3326211) (lf 3326211))) (node (node (lf 88521290481808) (lf 1144040758115811430) (lf 88521290481808) (lf 88521290481808)) (node (lf 13624729795) (lf 7896134307331279798330) (lf 13624729795) (lf 13624729795)) (node (lf 15638257893) (lf 124809335259198) (lf 15638257893) (lf 15638257893)) (lf 3506485))) (node (node (node (lf 1253509) (lf 3449251) (lf 1253509) (lf 1253509)) (node (lf 33538124849165) (lf 138546787385372) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 1144040757645852762) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153052362330144976) (lf 1153018271159943182) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 11879456911) (lf 95666437537838) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 9371873825534146887724) (lf 3959857203) (lf 3959857203)) (node (lf 134704738771093) (lf 137999447932950) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443580633) (lf 990888685379911706) (lf 16443580633) (lf 16443580633))) (node (node (lf 14564139161) (lf 113258623926350) (lf 14564139161) (lf 14564139161)) (node (lf 68723570810925) (lf 1144016568389681204) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523571279) (lf 1022418281623388198) (lf 8523571279) (lf 8523571279)) (node (lf 3162383) (lf 1153030368069730352) (lf 3162383) (lf 3162383))) (node (node (lf 55528894341157) (lf 94564442800156) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 9371972912422530613306) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 614443) (lf 140754334302278) (lf 614443) (lf 614443)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 102258474139676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 8412679181188222074958) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 990869992742436876) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476787339) (lf 95666437472284) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 963857187447685150) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813078204559) (lf 1022420478901846028) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056439) (lf 6789140490831622602772) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 116557158711348) (lf 12013756563) (lf 12013756563)) (node (lf 93696104703966975552176150) (lf 95663954493486) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108004270019068102) (lf 1022424877887946778) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2072701) (lf 972878685319921720) (lf 2072701) (lf 2072701))) (node (node (lf 1279055281468424212) (lf 1035945570965700694) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8523341855) (lf 963872580610506806) (lf 8523341855) (lf 8523341855)) (node (lf 57731139018789) (lf 138003474677808) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440925) (lf 1044956072446328892) (lf 3440925) (lf 3440925)))) (node (node (node (lf 172037) (lf 3539291) (lf 172037) (lf 172037)) (node (lf 11879653543) (lf 112156226453532) (lf 11879653543) (lf 11879653543)) (node (lf 5167996995) (lf 116554675732564) (lf 5167996995) (lf 5167996995)) (node (lf 7449927727) (lf 990893082486964236) (lf 7449927727) (lf 7449927727))) (node (node (lf 7527046280383705464964) (lf 139647037456412) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524510375) (lf 954849988461625374) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448465) (lf 1022418280012775438) (lf 14027448465) (lf 14027448465)) (node (lf 7852433461) (lf 846764700942696470) (lf 7852433461) (lf 7852433461))) (node (node (lf 1237015) (lf 125353251864630) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 8486430111093989425198) (lf 103916399648939) (lf 103916399648939)) (node (lf 119311441764553) (lf 124807724400708) (lf 119311441764553) (lf 119311441764553)) (node (lf 1153061709118619886) (lf 17181671584) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 105014166282395) (lf 138547525812320) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228325425) (lf 1144031961552699446) (lf 4228325425) (lf 4228325425)) (node (lf 131407277777095) (lf 1130512370738184252) (lf 131407277777095) (lf 131407277777095)) (lf 3506477))) (node (node (node (lf 204817) (lf 3309929) (lf 204817) (lf 204817)) (node (lf 11745468587) (lf 117654187327516) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301387) (lf 1035945568885276758) (lf 121510062301387) (lf 121510062301387)) (node (lf 17248936145) (lf 846764700405825550) (lf 17248936145) (lf 17248936145))) (node (node (lf 7600842263877932630150) (lf 94566925893676) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189365801) (lf 9372080983420424912926) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135043605) (lf 1022418280415428628) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023639) (lf 747685509408800794) (lf 2023639) (lf 2023639))) (node (node (lf 3825410069) (lf 1144016568994218042) (lf 3825410069) (lf 3825410069)) (node (lf 33539064504349) (lf 9371972905825460846638) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510305359) (lf 1022418281489170468) (lf 6510305359) (lf 6510305359)) (node (lf 3547567) (lf 990895283255083046) (lf 3547567) (lf 3547567))) (node (node (lf 88521290481808) (lf 927828389891653660) (lf 88521290481808) (lf 88521290481808)) (node (lf 1613893) (lf 954865381624414266) (lf 1613893) (lf 1613893)) (node (lf 15638241449) (lf 1022425980218163268) (lf 15638241449) (lf 15638241449)) (lf 3473719))) (node (node (node (lf 1384593) (lf 3391869) (lf 1384593) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 1135033558256893980) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 1144040757645852768) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153052362061512880) (lf 990900779202691086) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 14026940557) (lf 927837189676056622) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 9371900847131911159852) (lf 12550824099) (lf 12550824099)) (node (lf 9002984002601856041108) (lf 1022420479572934678) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248755897) (lf 1153024869035114522) (lf 17248755897) (lf 17248755897))) (node (node (lf 50031738724379) (lf 1135020364855738446) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685099180) (lf 1144027563506122804) (lf 12685099180) (lf 12685099180)) (node (lf 5839118367) (lf 1022424878693253158) (lf 5839118367) (lf 5839118367)) (node (lf 3293455) (lf 1153040263674527792) (lf 3293455) (lf 3293455))) (node (node (lf 88255274414894044227608580) (lf 927837185984806940) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217785703672605851654) (lf 954875277229064268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056429) (lf 140752723771472) (lf 2056429) (lf 2056429)) (lf 3490115)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 117653515976732) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 113256140849230) (lf 7047159881) (lf 7047159881)) (node (lf 1941733) (lf 720660612170072076) (lf 1941733) (lf 1941733))) (node (node (lf 7453250302387237781643) (lf 8925921308) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1035914782559354910) (lf 1433647) (lf 1433647)) (node (lf 8781587041621250719886) (lf 1022431474018287628) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056419) (lf 1153018271562596372) (lf 2056419) (lf 2056419))) (node (node (lf 29139004465171) (lf 125353251864628) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825655833) (lf 927837185984872494) (lf 3825655833) (lf 3825655833)) (node (lf 1108004270018969750) (lf 1022435873004388378) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1711436586065690684) (lf 855787294031331388) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 17044242358287) (lf 9060483162) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705583) (lf 1144016568389681206) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307766132933) (lf 1022420481854636088) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195173) (lf 1153049060707205182) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1220741) (lf 3490145) (lf 1220741) (lf 1220741)) (node (lf 12416524453) (lf 963883575726948380) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 1035944469373648980) (lf 13893214411) (lf 13893214411)) (node (lf 1958119) (lf 990899679556829196) (lf 1958119) (lf 1958119))) (node (node (lf 43433863553039) (lf 86865042718725) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015240155279) (lf 963857188119035934) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 1022431474152505358) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 120957017702422) (lf 16980549861) (lf 16980549861))) (node (node (lf 84023517546408279848181766) (lf 139647037456438) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015911211163) (lf 9298113871936450363438) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 124808529707088) (lf 14564368585) (lf 14564368585)) (node (lf 1148555360443678910) (lf 1153018272636338212) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 87421577519247) (lf 1035953267547095140) (lf 87421577519247) (lf 87421577519247)) (node (lf 175926021685296) (lf 138546787336246) (lf 175926021685296) (lf 175926021685296)) (node (lf 9076870068535266394278) (lf 138003474776124) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522863))) (node (node (node (lf 598057) (lf 3539307) (lf 598057) (lf 598057)) (node (lf 12550791339) (lf 1144031961552699420) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849485) (lf 9371981935014948159574) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906709681) (lf 120957017636878) (lf 15906709681) (lf 15906709681))) (node (node (lf 1140973581) (lf 94566926204972) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526737) (lf 1135001672419278892) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510599237843) (lf 1022425976996937748) (lf 121510599237843) (lf 121510599237843)) (node (lf 17249001705) (lf 882793498230161434) (lf 17249001705) (lf 17249001705))) (node (node (lf 10805780631) (lf 1135019265209892940) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860061) (lf 6442893364) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523620439) (lf 1022425978070679588) (lf 8523620439) (lf 8523620439)) (node (lf 3227913) (lf 1153029267886997542) (lf 3227913) (lf 3227913))) (node (node (lf 3422871587) (lf 94561490010140) (lf 3422871587) (lf 3422871587)) (node (lf 97926090784102505085681668) (lf 963872581281824826) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908905) (lf 1044959921273897028) (lf 1908905) (lf 1908905)) (lf 3309881))) (node (node (node (lf 1646761) (lf 3506557) (lf 1646761) (lf 1646761)) (node (lf 95119232770189) (lf 9371720695450234617886) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 9372081023002843512934) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958515) (lf 720660612706942996) (lf 958515) (lf 958515))) (node (node (lf 7674638256168252850316) (lf 95666572050478) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538930286613) (lf 94564443177004) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973401671) (lf 1022431474689376278) (lf 5973401671) (lf 5973401671)) (node (lf 1153056760913395896) (lf 140752253567002) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 102815008776339) (lf 116557292978260) (lf 102815008776339) (lf 102815008776339)) (node (lf 138551150198956) (lf 117654187327540) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510288977) (lf 1022435873809694758) (lf 6510288977) (lf 6510288977)) (node (lf 3227925) (lf 8560136028093227171896) (lf 3227925) (lf 3227925))) (node (node (lf 1026913085091496068) (lf 1144009971319816220) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 118211393151171) (lf 963882476886474828) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056431) (lf 138003475005528) (lf 2056431) (lf 2056431)) (lf 3162439))))) (node (node (node (node (node (lf 286727) (lf 3375437) (lf 286727) (lf 286727)) (node (lf 56628540203047) (lf 117653515960348) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 9371972922318135263308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056395) (lf 138004280344680) (lf 2056395) (lf 2056395))) (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 130304812916909) (lf 954849988058710046) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465167) (lf 1022399588180606988) (lf 5436465167) (lf 5436465167)) (node (lf 679987) (lf 846764700808478740) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 1144009971790233646) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 1144008871808598060) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839052823) (lf 124805308432410) (lf 5839052823) (lf 5839052823)) (node (lf 1024123) (lf 855775199403425830) (lf 1024123) (lf 1024123))) (node (node (lf 102265185853578) (lf 1144030862511161428) (lf 102265185853578) (lf 102265185853578)) (node (lf 4228341791) (lf 126450683084852) (lf 4228341791) (lf 4228341791)) (node (lf 1876195) (lf 1022418282294476848) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 1153025970828460092) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 139646432886812) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 1035941170838765646) (lf 14027399365) (lf 14027399365)) (node (lf 15906676941) (lf 972865489838211084) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000833945388945089052676) (lf 8926265372) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 61026184060967) (lf 9371783745845017919518) (lf 61026184060967) (lf 61026184060967)) (node (lf 101553310987325458780586000) (lf 140754333827084) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 990899680093700116) (lf 1728691) (lf 1728691))) (node (node (lf 83418980732527781374738436) (lf 139647037456436) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665770) (lf 1144009971319881774) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287332377) (lf 124805711134758) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104127525053) (lf 120959433703492) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4228112411) (lf 138547525812314) (lf 4228112411) (lf 4228112411)) (node (lf 140200551768223) (lf 1144027563506122806) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074083391570215076) (lf 124809335210040) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227943))) (node (node (node (lf 319495) (lf 3506533) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 1135020364117164060) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 9372081013107238862932) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911055) (lf 990873291411587086) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723245044590043142) (lf 86870479028254) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7010555477762724118670) (lf 1144001175227154462) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916739) (lf 140754333843470) (lf 14295916739) (lf 14295916739)) (node (lf 8523800663) (lf 1153018271696814102) (lf 8523800663) (lf 8523800663))) (node (node (lf 7895918115861830975622) (lf 1026922978548154426) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227823600260169882) (lf 95663954804782) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053717709) (lf 16846127264) (lf 139103053717709) (lf 139103053717709)) (node (lf 3162371) (lf 1153025969217847332) (lf 3162371) (lf 3162371))) (node (node (lf 855771900802187406) (lf 1144039658738401380) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13356277955) (lf 1144039658134208566) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 1022424880303865918) (lf 57731273498665) (lf 57731273498665)) (lf 3391797))) (node (node (node (lf 1384583) (lf 3424627) (lf 1384583) (lf 1384583)) (node (lf 33538393350181) (lf 139646433181724) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301325) (lf 139646433230938) (lf 121510062301325) (lf 121510062301325)) (node (lf 17248886961) (lf 6936768483318561112078) (lf 17248886961) (lf 17248886961))) (node (node (lf 5436219409) (lf 1144008872278605868) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 9371864818334892130348) (lf 11879686289) (lf 11879686289)) (node (lf 121510599237781) (lf 140752723279892) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248985321) (lf 1044923084815794202) (lf 17248985321) (lf 17248985321))) (node (node (lf 14563877013) (lf 963883579015348302) (lf 14563877013) (lf 14563877013)) (node (lf 8389107757) (lf 102261024309300) (lf 8389107757) (lf 8389107757)) (node (lf 6107619407) (lf 140752723410980) (lf 6107619407) (lf 6107619407)) (node (lf 3195149) (lf 990896383437815856) (lf 3195149) (lf 3195149))) (node (node (lf 8338730055520019054755) (lf 954857684640038940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 1035930175722487866) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909411) (lf 124809335324742) (lf 909411) (lf 909411)) (lf 3506491)))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 127005338443943) (lf 126450682724380) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973286983) (lf 9371900865823608832078) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 140754334580840) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 8925904903) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 1144001175226843166) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967751) (lf 1022408384273760268) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007267) (lf 972865490375082004) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 102263641554996) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 9372080991117006307372) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 1022413882771505178) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 120958091526192) (lf 2072827) (lf 2072827))) (node (node (lf 33537051025429) (lf 117656804606038) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341879) (lf 1144039658134208564) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 1022431476434206768) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 1153035866433257532) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 1026922976333217820) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 9371981930616901648462) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 1153011673955860492) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 139646432673797) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 927828390697353246) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448525) (lf 124805308334094) (lf 14027448525) (lf 14027448525)) (node (lf 8389566517) (lf 990876590483390486) (lf 8389566517) (lf 8389566517))) (node (node (lf 954846693886673028) (lf 116557158711350) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559987) (lf 9371783754641110941742) (lf 105016045559987) (lf 105016045559987)) (node (lf 12691760790363645214744) (lf 138001327063100) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9335178535360133824700) (lf 120960775880792) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4228112399) (lf 125353251864672) (lf 4228112399) (lf 4228112399)) (node (lf 139650795946142) (lf 1144030862041055286) (lf 139650795946142) (lf 139650795946142)) (node (lf 108203214782563847118798918) (lf 1022421581634715708) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375405))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (node (lf 3959808043) (lf 116554675683356) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531386436) (lf 1135024762163773526) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040714415) (lf 747685508603494414) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198828687) (lf 1144001175697211422) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715618958) (lf 1144001175227203614) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 1022407285298987028) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 990896381692985366) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 1135009369605242938) (lf 1677910037) (lf 1677910037)) (node (lf 4094124061) (lf 1035923578652721198) (lf 4094124061) (lf 4094124061)) (node (lf 16913244364) (lf 17181925536) (lf 16913244364) (lf 16913244364)) (node (lf 3416479) (lf 7231952430489609371686) (lf 3416479) (lf 3416479))) (node (node (lf 88521290481808) (lf 1144040758250029158) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161600707) (lf 927843783860142138) (lf 14161600707) (lf 14161600707)) (node (lf 15638257893) (lf 138003474792510) (lf 15638257893) (lf 15638257893)) (lf 3522869))) (node (node (node (lf 1384581) (lf 3187075) (lf 1384581) (lf 1384581)) (node (lf 90671650296583557193433100) (lf 139646433230876) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 1144052852273938522) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153052362330144944) (lf 990895281644470286) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 14026940559) (lf 95666571755566) (lf 14026940559) (lf 14026940559)) (node (lf 3959873587) (lf 954857685043019820) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 1022408384944848918) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443449529) (lf 1153018271965249562) (lf 16443449529) (lf 16443449529))) (node (node (lf 1269787) (lf 113258758144078) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 1144026463994478644) (lf 68723570810909) (lf 68723570810909)) (node (lf 6107553823) (lf 1022420480646676518) (lf 6107553823) (lf 6107553823)) (node (lf 3211535) (lf 990906279042613296) (lf 3211535) (lf 3211535))) (node (node (lf 88253503491431971867082756) (lf 1135001672419213340) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172896167501956) (lf 9371981919621785370682) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 109412288176133264657432618) (lf 1022435876628267088) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 112155286749212) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028805) (lf 8486466157483194499150) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 720657313635139596) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 8925904924) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 86867458834462) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532684431) (lf 1022421578413490188) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023651) (lf 6936714443421567451156) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 117656670355508) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 1144009971319865390) (lf 1515577) (lf 1515577)) (node (lf 972895731106496662) (lf 1022425977399590938) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1711436586065756268) (lf 120958628397112) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1279055281468424204) (lf 1144031962022789206) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 34638576148527) (lf 102260621656118) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280644) (lf 1044959919931719728) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490077) (lf 140752253845564) (lf 3490077) (lf 3490077)))) (node (node (node (lf 303109) (lf 3162463) (lf 303109) (lf 303109)) (node (lf 12416524455) (lf 1026932871938015260) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 1135023662652145748) (lf 6107537483) (lf 6107537483)) (node (lf 8523735119) (lf 990895281510252556) (lf 8523735119) (lf 8523735119))) (node (node (lf 918828891447050372) (lf 774706006252159006) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524510351) (lf 954849988864278558) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432137) (lf 1022421578547707918) (lf 14027432137) (lf 14027432137)) (node (lf 2072821) (lf 855771900197453846) (lf 2072821) (lf 2072821))) (node (node (lf 84022336846697872777953286) (lf 126452763508790) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916399648923) (lf 9371873826633658515502) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384981) (lf 138001863934020) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099734106302) (lf 6789149506826970382372) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521357582479) (lf 139646903238752) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094107697) (lf 6443188278) (lf 4094107697) (lf 4094107697)) (node (lf 128108608413863) (lf 1022431477239513148) (lf 128108608413863) (lf 128108608413863)) (lf 3522861))) (node (node (node (lf 335889) (lf 3359083) (lf 335889) (lf 335889)) (node (lf 11611234467) (lf 1026938369496236060) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 1135024762163822678) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248936113) (lf 855771899660582926) (lf 17248936113) (lf 17248936113))) (node (node (lf 7600842271574581174406) (lf 94566925910060) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288719405) (lf 9371729710346070769708) (lf 3288719405) (lf 3288719405)) (node (lf 12544308436063486623812) (lf 1022420479438716948) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114783975) (lf 828750302701617178) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893717) (lf 954875280114745420) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860085) (lf 9372080992216517935150) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523620443) (lf 1022420480512458788) (lf 8523620443) (lf 8523620443)) (node (lf 3383707) (lf 1153024869840420902) (lf 3383707) (lf 3383707))) (node (node (lf 10805772432) (lf 86867458637852) (lf 10805772432) (lf 10805772432)) (node (lf 55530505150531) (lf 954865382027067450) (lf 55530505150531) (lf 55530505150531)) (node (lf 15638241481) (lf 1022431477776384068) (lf 15638241481) (lf 15638241481)) (lf 3522871))) (node (node (node (lf 1646737) (lf 3416479) (lf 1646737) (lf 1646737)) (node (lf 90673421238059478307602444) (lf 1144040757645852700) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707800064226900869260) (lf 1144052852273938528) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1153051262549885104) (lf 990906276760911886) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 11879587985) (lf 954858787440328750) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 963864884297777196) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 1022421579084578838) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 15638143161) (lf 990896381961420826) (lf 15638143161) (lf 15638143161))) (node (node (lf 50031738740763) (lf 1144027563976278094) (lf 50031738740763) (lf 50031738740763)) (node (lf 138551150198956) (lf 116554675683380) (lf 138551150198956) (lf 138551150198956)) (node (lf 8523538463) (lf 1022425978204897318) (lf 8523538463) (lf 8523538463)) (node (lf 3326223) (lf 140752253747248) (lf 3326223) (lf 3326223))) (node (node (lf 95119098552483) (lf 963865983540641820) (lf 95119098552483) (lf 95119098552483)) (node (lf 98531217821732469624815622) (lf 954875277631717452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 140754334384208) (lf 1941707) (lf 1941707)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 6040240156) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 1035941170838716494) (lf 13490512069) (lf 13490512069)) (node (lf 2072813) (lf 846764700271607820) (lf 2072813) (lf 2072813))) (node (node (lf 1155085) (lf 113258757996572) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 1134993975837900830) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071971074416656526) (lf 1022435872064864268) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2056403) (lf 990893083023835156) (lf 2056403) (lf 2056403))) (node (node (lf 46732801122323) (lf 126452763508788) (lf 46732801122323) (lf 46732801122323)) (node (lf 11511025036863824265240) (lf 95663551856686) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1108003719927611542) (lf 124809334964250) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020088513050675347516) (lf 120958896832572) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 34636696870935) (lf 125353251864666) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216672815) (lf 112156629106742) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108474179749) (lf 1022421581366280248) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260709) (lf 990906280519008326) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 15637749925) (lf 113255738097692) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 1135023662652194900) (lf 13758980291) (lf 13758980291)) (node (lf 2089199) (lf 990906276626694156) (lf 2089199) (lf 2089199))) (node (node (lf 43433863667727) (lf 837756401169678366) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403519221903) (lf 9371909846634584522782) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 1130517865209397262) (lf 5839167571) (lf 5839167571)) (node (lf 16980549845) (lf 1044923084547358742) (lf 16980549845) (lf 16980549845))) (node (node (lf 118207768879251) (lf 918836587491065914) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150620029098) (lf 9371900848231422787630) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564368537) (lf 138002669240400) (lf 14564368537) (lf 14564368537)) (node (lf 17249067261) (lf 7231952429390097743908) (lf 17249067261) (lf 17249067261))) (node (node (lf 105014032031887) (lf 1135032459349426276) (lf 105014032031887) (lf 105014032031887)) (node (lf 175925887434800) (lf 139646433181750) (lf 175925887434800) (lf 175925887434800)) (node (lf 9076843046387410583718) (lf 1044959920737026108) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178801))) (node (node (node (lf 79791760605869320014184452) (lf 3285391) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 6443188252) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301381) (lf 9372081014206750490710) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248919761) (lf 1044923084010487822) (lf 17248919761) (lf 17248919761))) (node (node (lf 3288473615) (lf 94566926254124) (lf 3288473615) (lf 3288473615)) (node (lf 11879702701) (lf 1144008871808237612) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530437) (lf 1022431474555158548) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249001689) (lf 891800697484918810) (lf 17249001689) (lf 17249001689))) (node (node (lf 12416393367) (lf 1144026464464650316) (lf 12416393367) (lf 12416393367)) (node (lf 4094074925) (lf 126450682740788) (lf 4094074925) (lf 4094074925)) (node (lf 6510272543) (lf 1022431475628900388) (lf 6510272543) (lf 6510272543)) (node (lf 3260681) (lf 990906278371524646) (lf 3260681) (lf 3260681))) (node (node (lf 11208532131) (lf 94561624227868) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 9371909862027747311674) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909421) (lf 140752723673156) (lf 909421) (lf 909421)) (lf 3359035))) (node (node (node (lf 7379454317793767374980) (lf 3539325) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915460059277) (lf 783713203023888414) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 124805710831654) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 990876590349172756) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 95666437881902) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 1026915279752085548) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986683991) (lf 1130517865746268182) (lf 7986683991) (lf 7986683991)) (node (lf 1108019664322756792) (lf 846766900637040676) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 102815008776331) (lf 116557158809684) (lf 102815008776331) (lf 102815008776331)) (node (lf 16912982188) (lf 1144031961552699444) (lf 16912982188) (lf 16912982188)) (node (lf 193520556769360) (lf 124809335062566) (lf 193520556769360) (lf 193520556769360)) (node (lf 3277077) (lf 1153024871048380472) (lf 3277077) (lf 3277077))) (node (node (lf 1026915284114751620) (lf 3624304668) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023109831) (lf 9371909871923351961676) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958091) (lf 1044959922616074328) (lf 1958091) (lf 1958091)) (lf 3211591))))) (node (node (node (node (node (lf 155659) (lf 3440973) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 6040223772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 9372081008709192351820) (lf 1646665) (lf 1646665)) (node (lf 2056363) (lf 17181728988) (lf 2056363) (lf 2056363))) (node (node (lf 1812062219) (lf 3473791) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577741) (lf 86867458818078) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302181903) (lf 1022401787203895308) (lf 5302181903) (lf 5302181903)) (node (lf 111830139851395718072385586) (lf 855771900063236116) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 1144009971924451374) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 9298185928430976794668) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441748167) (lf 137999447965722) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040507) (lf 120957420437542) (lf 1040507) (lf 1040507))) (node (node (lf 102264984453258) (lf 1144030862041055239) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341883) (lf 138546787385396) (lf 8523341883) (lf 8523341883)) (node (lf 1892579) (lf 1022421580829409328) (lf 1892579) (lf 1892579)) (node (lf 3293463) (lf 990899682778054716) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3342681) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 963872580610506780) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 1135020364117311566) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 120957017620492) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 6442680327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 918821191845249054) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396576851988690042896) (lf 1022398488803180558) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056518695862450) (lf 990906277163565076) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980840614172431630340) (lf 102263507337270) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665754) (lf 7600896323561772761134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691792317210438565960) (lf 124806382223408) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445872513900345131228) (lf 120959567921222) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 34636696838159) (lf 139646903238746) (lf 34636696838159) (lf 34636696838159)) (node (lf 139650796044462) (lf 116554273030198) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 1044959920468590648) (lf 1892455) (lf 1892455)) (lf 3260711))) (node (node (node (lf 581639) (lf 3539301) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 1144027563506122780) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 117654187360342) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 720658413281001486) (lf 16040911023) (lf 16040911023))) (node (node (lf 113810124972175) (lf 86870479077406) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781505959783715651750) (lf 1026907583170740254) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 1022401787740766228) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 990893083158052886) (lf 8523800631) (lf 8523800631))) (node (node (lf 963853893275631750) (lf 1026922978682372154) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548349) (lf 1035923578652672046) (lf 1548349) (lf 1548349)) (node (lf 138553297895628) (lf 127558583844968) (lf 138553297895628) (lf 138553297895628)) (node (lf 3195139) (lf 6936768496512700645414) (lf 3195139) (lf 3195139))) (node (node (lf 855771900802154638) (lf 1135033558861054054) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13624713411) (lf 1144040757645852726) (lf 13624713411) (lf 13624713411)) (node (lf 1621353597059530792) (lf 1022431477373730878) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3424565))) (node (node (node (lf 1646727) (lf 3539315) (lf 1646727) (lf 1646727)) (node (lf 26941055082509) (lf 125351037239324) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1144039658134208602) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638077617) (lf 7674638246268285353998) (lf 15638077617) (lf 15638077617))) (node (node (lf 9731956877) (lf 1144008872412823596) (lf 9731956877) (lf 9731956877)) (node (lf 797232803100295312) (lf 927836087278747692) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134704738771141) (lf 1022401787874983958) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248985305) (lf 140748227035162) (lf 17248985305) (lf 17248985305))) (node (node (lf 12416458905) (lf 113258623877198) (lf 12416458905) (lf 12416458905)) (node (lf 8389107741) (lf 1026922976333217844) (lf 8389107741) (lf 8389107741)) (node (lf 8523571287) (lf 140754334023716) (lf 8523571287) (lf 8523571287)) (node (lf 3244301) (lf 1153025970023153712) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 963864884028997660) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1144016568389992506) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909355) (lf 1044959921408114758) (lf 909355) (lf 909355)) (lf 3522875)))) (node (node (node (node (lf 548899) (lf 3211601) (lf 548899) (lf 548899)) (node (lf 127005338427555) (lf 138546787024924) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028807) (lf 963883575995449422) (lf 7047028807) (lf 7047028807)) (node (lf 8389501029) (lf 720654015100207116) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624254603) (lf 86870344319004) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 837756396002263070) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 1022413881831981068) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007251) (lf 120957017686036) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 112159112134708) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 95661135921198) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 1022418280818081818) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 1044931881311469616) (lf 2089211) (lf 2089211))) (node (node (lf 33537051025421) (lf 117656670437462) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228243487) (lf 1144040757645852724) (lf 4228243487) (lf 4228243487)) (node (lf 59930430971941) (lf 1022435874480783408) (lf 59930430971941) (lf 59930430971941)) (node (lf 3277083) (lf 990910677894496316) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3473755) (lf 1089541) (lf 1089541)) (node (lf 7046897705) (lf 1135009369000722460) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 9372081009808703979598) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 990888684440387596) (lf 8523735143) (lf 8523735143))) (node (node (lf 774698310208405636) (lf 139646903238684) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 927828391100006430) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858316945) (lf 1022408384407977998) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852564565) (lf 747685509140365334) (lf 7852564565) (lf 7852564565))) (node (node (lf 116558232961156) (lf 117656670355510) (lf 116558232961156) (lf 116558232961156)) (node (lf 105016045559979) (lf 927837186790375470) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691792317210438467608) (lf 124807321747518) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089087) (lf 140751985180760) (lf 2089087) (lf 2089087))) (node (node (lf 88521357615255) (lf 125353386082400) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228358201) (lf 117653784674358) (lf 4228358201) (lf 4228358201)) (node (lf 108203214782563847118798886) (lf 1130507972691607612) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440941))) (node (node (node (lf 1630343) (lf 3539303) (lf 1630343) (lf 1630343)) (node (lf 3959775267) (lf 1144030862041055260) (lf 3959775267) (lf 3959775267)) (node (lf 12249124496039062568972) (lf 1144031961552732246) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17248936169) (lf 792721504877281294) (lf 17248936169) (lf 17248936169))) (node (node (lf 6420178585566483398790) (lf 1144001175831429150) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 9298185920734395400222) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 1022408384810631188) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089207) (lf 990906277297782806) (lf 2089207) (lf 2089207))) (node (node (lf 3825410071) (lf 1135009369739460666) (lf 3825410071) (lf 3825410071)) (node (lf 8389107771) (lf 1135002771931267118) (lf 8389107771) (lf 8389107771)) (node (lf 138553297895628) (lf 1022408385884373028) (lf 138553297895628) (lf 138553297895628)) (node (lf 3449251) (lf 990893084231794726) (lf 3449251) (lf 3449251))) (node (node (lf 10805821592) (lf 1144052852743716988) (lf 10805821592) (lf 10805821592)) (node (lf 14161633475) (lf 927843784262795322) (lf 14161633475) (lf 14161633475)) (node (lf 1908967) (lf 1044959920871243838) (lf 1908967) (lf 1908967)) (lf 3408183))) (node (node (node (lf 1646725) (lf 3219847) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 1135032458745249820) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629901) (lf 1144039658134208608) (lf 130306960629901) (lf 130306960629901)) (node (lf 1071986469257216176) (lf 1153024868229808142) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10805715085) (lf 837765197128482862) (lf 10805715085) (lf 10805715085)) (node (lf 3959840803) (lf 954857685445673004) (lf 3959840803) (lf 3959840803)) (node (lf 9003002018649834406084) (lf 1022413882503069718) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248887001) (lf 990893083426488346) (lf 17248887001) (lf 17248887001))) (node (node (lf 32437673631771) (lf 1026933973664432206) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570745373) (lf 113255738097716) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523571231) (lf 1130506871703568422) (lf 8523571231) (lf 8523571231)) (node (lf 3244303) (lf 1153035865627951152) (lf 3244303) (lf 3244303))) (node (node (lf 88255274378863047984037892) (lf 1144008871808172060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 9372080998813587701818) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 124809335406672) (lf 1958125) (lf 1958125)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 1035923583082487942) (lf 113254932594716) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973352521) (lf 9298122896727891165262) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 7231790286609372577804) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 3489890311) (lf 11476885643) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 86867861487646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416656582) (lf 1022424876948422668) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2023635) (lf 1153011674492731412) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 8926216244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 837765192095285294) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270019068054) (lf 1022431474957811738) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020088513050675347516) (lf 1044936279357980728) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1279055281468375052) (lf 1144031962157006934) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 34638576148511) (lf 102261024309302) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076773038304280612) (lf 140752723509296) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522845) (lf 1153049060572987452) (lf 3522845) (lf 3522845)))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (node (lf 15637749927) (lf 1144026463994478620) (lf 15637749927) (lf 15637749927)) (node (lf 5167996939) (lf 1144030862041104468) (lf 5167996939) (lf 5167996939)) (node (lf 8523735087) (lf 1153024868095590412) (lf 8523735087) (lf 8523735087))) (node (node (lf 918828891648401540) (lf 783713205506916382) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015240155303) (lf 9371900839435329765406) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432081) (lf 1022424877082640398) (lf 14027432081) (lf 14027432081)) (node (lf 2007269) (lf 891800697216483350) (lf 2007269) (lf 2007269))) (node (node (lf 84023517438318590189256710) (lf 138547391594550) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916399583387) (lf 954858784554647598) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384969) (lf 124807858618438) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118619838) (lf 7010510435711887654948) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 105014166282391) (lf 139646433230855) (lf 105014166282391) (lf 105014166282391)) (node (lf 1441185969646010416) (lf 125351037190198) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 131407143297191) (lf 1022435875286089788) (lf 131407143297191) (lf 131407143297191)) (lf 3408175))) (node (node (node (lf 598033) (lf 3391851) (lf 598033) (lf 598033)) (node (lf 12550774955) (lf 1035945568885194780) (lf 12550774955) (lf 12550774955)) (node (lf 121509793849541) (lf 1144031961552781398) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040730801) (lf 891800696679612430) (lf 16040730801) (lf 16040730801))) (node (node (lf 7600842271574514024582) (lf 837764097616855084) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11215841098488869093392) (lf 837764092583641132) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308436063486623764) (lf 1022421578950361108) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783959) (lf 846764701211131930) (lf 17114783959) (lf 17114783959))) (node (node (lf 5973155865) (lf 1026932874152804428) (lf 5973155865) (lf 5973155865)) (node (lf 33539064438813) (lf 102258474139700) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510305311) (lf 1022421580024102948) (lf 6510305311) (lf 6510305311)) (node (lf 3178761) (lf 7231979452087373643814) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 86867861291036) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 9298113878533520130106) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638241449) (lf 1022435875822960708) (lf 15638241449) (lf 15638241449)) (lf 3178809))) (node (node (node (lf 1384601) (lf 3441021) (lf 1384601) (lf 1384601)) (node (lf 103915728511147) (lf 1144052852273938460) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132620) (lf 9371981942711529554020) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974965) (lf 140752253468686) (lf 974965) (lf 974965))) (node (node (lf 14027071633) (lf 963865986829303854) (lf 14027071633) (lf 14027071633)) (node (lf 102266595197074) (lf 963864884700430380) (lf 102266595197074) (lf 102266595197074)) (node (lf 1761367) (lf 1022424877619511318) (lf 1761367) (lf 1761367)) (node (lf 1153056760913527000) (lf 990899680496353306) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 85231410240267290920763402) (lf 1144027564110495822) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16912982202) (lf 1144030862041055284) (lf 16912982202) (lf 16912982202)) (node (lf 8523472927) (lf 1022431475763118118) (lf 8523472927) (lf 8523472927)) (node (lf 3178773) (lf 1153049059767681072) (lf 3178773) (lf 3178773))) (node (node (lf 774711505958748292) (lf 95663551791132) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217821735768226848774) (lf 9371900864724097204300) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941675) (lf 120960775381080) (lf 1941675) (lf 1941675)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3178841) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 6442893340) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 1135020364117262414) (lf 14027399367) (lf 14027399367)) (node (lf 1941709) (lf 855771899526365196) (lf 1941709) (lf 1941709))) (node (node (lf 42333143965709) (lf 116557158711324) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189349391) (lf 1144001175226859550) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071971074416623758) (lf 124809334849548) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2056371) (lf 990895282047123476) (lf 2056371) (lf 2056371))) (node (node (lf 29139004497941) (lf 138547391594548) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416516248) (lf 95663954509870) (lf 12416516248) (lf 12416516248)) (node (lf 1777753) (lf 1044959918455324698) (lf 1777753) (lf 1777753)) (node (lf 1711436585663037500) (lf 140750106132540) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2080595991) (lf 125353386082394) (lf 2080595991) (lf 2080595991)) (node (lf 105015911243935) (lf 1144026463994478646) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074085041039229124) (lf 1022424879901212728) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309861))) (node (node (node (lf 1613957) (lf 3375461) (lf 1613957) (lf 1613957)) (node (lf 12416589993) (lf 113256140750876) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 1144030862041153620) (lf 13758980235) (lf 13758980235)) (node (lf 1958095) (lf 990910674673270796) (lf 1958095) (lf 1958095))) (node (node (lf 81604190059559036492267526) (lf 927828393717252126) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105904783) (lf 86867861782558) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107603027) (lf 124809334865934) (lf 6107603027) (lf 6107603027)) (node (lf 16443547861) (lf 140748227002390) (lf 16443547861) (lf 16443547861))) (node (node (lf 118208171548823) (lf 102263507599418) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224227824150620029082) (lf 963865983809404974) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 977398781112287384) (lf 124809066578008) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 17249067261) (lf 7305739405685070168100) (lf 17249067261) (lf 17249067261))) (node (node (lf 105014031999119) (lf 1135032459483644004) (lf 105014031999119) (lf 105014031999119)) (node (lf 1597507) (lf 125351037239350) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 1130531062436134972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244337))) (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 12550758563) (lf 125351037190172) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323589) (lf 125351037239386) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248919729) (lf 140748226936846) (lf 17248919729) (lf 17248919729))) (node (node (lf 5435957263) (lf 1026915281966759980) (lf 5435957263) (lf 5435957263)) (node (lf 11879702697) (lf 1144008871808253996) (lf 11879702697) (lf 11879702697)) (node (lf 119311307530389) (lf 1022435872601735188) (lf 119311307530389) (lf 119311307530389)) (node (lf 17249001657) (lf 936836693758705690) (lf 17249001657) (lf 17249001657))) (node (node (lf 14563877015) (lf 1144026464598868044) (lf 14563877015) (lf 14563877015)) (node (lf 4094074909) (lf 138546787041332) (lf 4094074909) (lf 4094074909)) (node (lf 8523620431) (lf 1022435873675477028) (lf 8523620431) (lf 8523620431)) (node (lf 3293449) (lf 1153022671488221232) (lf 3293449) (lf 3293449))) (node (node (lf 11476967587) (lf 837764092583575580) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 102261024571450) (lf 117111747289283) (lf 117111747289283)) (node (lf 893027) (lf 140754334285892) (lf 893027) (lf 893027)) (lf 3391803))) (node (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 9371729702649489375262) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465223) (lf 124809066274904) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 1153006176934510612) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 1026916381478387758) (lf 1543675923) (lf 1543675923)) (node (lf 33538661720085) (lf 1144008871808548908) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401623) (lf 1022435872735952918) (lf 5973401623) (lf 5973401623)) (node (lf 1153056760108089528) (lf 120957286219812) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 837756402512576650) (lf 116557293027412) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1564735) (lf 6443188276) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 1044959919260631078) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 990896383974686776) (lf 3162391) (lf 3162391))) (node (node (lf 1026915284316102788) (lf 102258474123292) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7896134315035445444742) (lf 112156629221452) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958059) (lf 140752723837016) (lf 1958059) (lf 1958059)) (lf 3227975))))) (node (node (node (node (node (lf 286731) (lf 3457357) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 6442876956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 954876376740692046) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 17181925596) (lf 1663147) (lf 1663147))) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 86867861471262) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300615) (lf 124805308317708) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023669) (lf 882793497827508244) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 8925921332) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 9371972904725949218860) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441748119) (lf 1022407285701640218) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007707) (lf 828759099197292592) (lf 1007707) (lf 1007707))) (node (node (lf 837756402512576650) (lf 1144030862645379156) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228309039) (lf 139646433230900) (lf 4228309039) (lf 4228309039)) (node (lf 1859779) (lf 1022424879364341808) (lf 1859779) (lf 1859779)) (node (lf 3326231) (lf 1153029269363392572) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 102260621656092) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 1144027563506270286) (lf 15638012101) (lf 15638012101)) (node (lf 16980484301) (lf 140748226920460) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000834017453136398098436) (lf 9060483100) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 61026184060943) (lf 9371864810638310735902) (lf 61026184060943) (lf 61026184060943)) (node (lf 12396644407632502259728) (lf 1022399588314824718) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389566565) (lf 140752253517844) (lf 8389566565) (lf 8389566565))) (node (node (lf 117108257235091) (lf 112159112134710) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124558541550600218) (lf 837765194242801710) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103971162662587912732344344) (lf 124806919094328) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 9445872513900345131196) (lf 120960239009872) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2080563215) (lf 139646433181703) (lf 2080563215) (lf 2080563215)) (node (lf 139650796044446) (lf 116554675683382) (lf 139650796044446) (lf 139650796044446)) (node (lf 65428391796839) (lf 140752723574840) (lf 65428391796839) (lf 65428391796839)) (lf 3309863))) (node (node (node (lf 1171591) (lf 3408231) (lf 1171591) (lf 1171591)) (node (lf 3020251171) (lf 963886874261880860) (lf 3020251171) (lf 3020251171)) (node (lf 42336231399437) (lf 1026938369496268886) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718415) (lf 720660612304289806) (lf 17114718415) (lf 17114718415))) (node (node (lf 113811198713999) (lf 1035914784640122910) (lf 113811198713999) (lf 113811198713999)) (node (lf 8781442908838841073806) (lf 1035914782559698974) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 124805308383252) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 990895282181341206) (lf 7986798679) (lf 7986798679))) (node (node (lf 963857191877664902) (lf 1035930177802911802) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094124085) (lf 1135002771931217966) (lf 4094124085) (lf 4094124085)) (node (lf 14832795852) (lf 138004279853160) (lf 14832795852) (lf 14832795852)) (node (lf 3260675) (lf 990888686185218086) (lf 3260675) (lf 3260675))) (node (node (lf 855771350710796430) (lf 1135033558995271782) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14161584323) (lf 1144052852273938486) (lf 14161584323) (lf 14161584323)) (node (lf 1621353596925313064) (lf 1130517868430622782) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3473717))) (node (node (node (lf 1187973) (lf 3252619) (lf 1187973) (lf 1187973)) (node (lf 33538393350157) (lf 126450683084828) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306960629957) (lf 1135033558256894042) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248690353) (lf 990888684574605326) (lf 17248690353) (lf 17248690353))) (node (node (lf 10805715087) (lf 95666437521454) (lf 10805715087) (lf 10805715087)) (node (lf 3691421747) (lf 927836087681400876) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 124805308399638) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248985273) (lf 990883187821690906) (lf 17248985273) (lf 17248985273))) (node (node (lf 14563942553) (lf 113258758094926) (lf 14563942553) (lf 14563942553)) (node (lf 33538661785629) (lf 1135009369000722484) (lf 33538661785629) (lf 33538661785629)) (node (lf 6107619359) (lf 1022413883576811558) (lf 6107619359) (lf 6107619359)) (node (lf 3260685) (lf 1153029268558086192) (lf 3260685) (lf 3260685))) (node (node (lf 55528894308389) (lf 94564040146972) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670170696942895236) (lf 9298185936127558189114) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811051) (lf 140752723689542) (lf 811051) (lf 811051)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 139646432870428) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416069) (lf 963883576398102606) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 6493893502061884063756) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403045515) (lf 94566925828124) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 927828389891850270) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405666967695) (lf 1022418279878557708) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007219) (lf 140748226986004) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 113258623778868) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 954858784151732270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 1022421579353014298) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056379) (lf 140749300826160) (lf 2056379) (lf 2056379))) (node (node (lf 33537050976269) (lf 117656804655190) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341871) (lf 1144052852273938484) (lf 8523341871) (lf 8523341871)) (node (lf 64328477483045) (lf 124809335144496) (lf 64328477483045) (lf 64328477483045)) (node (lf 3375389) (lf 1153040264479834172) (lf 3375389) (lf 3375389)))) (node (node (node (lf 106501) (lf 3490139) (lf 106501) (lf 106501)) (node (lf 11342766245) (lf 1144016568389681180) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 963886874932985940) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 1153018271025725452) (lf 7449927759) (lf 7449927759))) (node (node (lf 918813498284261508) (lf 139646432673799) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122137102) (lf 9371873817837565493278) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448521) (lf 1022413881966198798) (lf 14027448521) (lf 14027448521)) (node (lf 7852564533) (lf 828750302433181718) (lf 7852564533) (lf 7852564533))) (node (node (lf 116558434312324) (lf 9060433974) (lf 116558434312324) (lf 116558434312324)) (node (lf 105016045559963) (lf 927837187193028654) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691792317210304249880) (lf 138001461280830) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14093884496544902529086) (lf 127558114082920) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521357615247) (lf 138547391594592) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228358193) (lf 117654187327542) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563297027211302) (lf 1022424880169648188) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457325))) (node (node (node (lf 139271) (lf 3211625) (lf 139271) (lf 139271)) (node (lf 3959775243) (lf 117653784674332) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082885) (lf 1026938369496318038) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040927409) (lf 828750301896310798) (lf 16040927409) (lf 16040927409))) (node (node (lf 7600770206283894702214) (lf 783720902088310828) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450033) (lf 9371972897029367824414) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1022413882368851988) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023655) (lf 140752253534230) (lf 2023655) (lf 2023655))) (node (node (lf 5972893719) (lf 1144016568860000314) (lf 5972893719) (lf 5972893719)) (node (lf 33539064504365) (lf 1144009971320225838) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510305367) (lf 1022413883442593828) (lf 6510305367) (lf 6510305367)) (node (lf 3514795) (lf 8560118003799113007142) (lf 3514795) (lf 3514795))) (node (node (lf 10805821584) (lf 1144052852877934716) (lf 10805821584) (lf 10805821584)) (node (lf 8338874188302428700867) (lf 9371873833230728282170) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908965) (lf 140752723623998) (lf 1908965) (lf 1908965)) (lf 3424567))) (node (node (node (lf 1253521) (lf 3375485) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 1144039658134208540) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 1135033558256894048) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153052362329948336) (lf 990896381156114446) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 11879456909) (lf 918829990421299246) (lf 11879456909) (lf 11879456909)) (node (lf 3959840787) (lf 9298113870836938735660) (lf 3959840787) (lf 3959840787)) (node (lf 9003002018649834406036) (lf 1022418280549646358) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248886969) (lf 990895282449776666) (lf 17248886969) (lf 17248886969))) (node (node (lf 50029859676187) (lf 1026933973798649934) (lf 50029859676187) (lf 50029859676187)) (node (lf 139100906021037) (lf 113256140750900) (lf 139100906021037) (lf 139100906021037)) (node (lf 8523538511) (lf 1022421580158320678) (lf 8523538511) (lf 8523538511)) (node (lf 3260687) (lf 990910677089189936) (lf 3260687) (lf 3260687))) (node (node (lf 88255274414891845003001860) (lf 95661135872028) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 927853679867445324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941731) (lf 1044959922079203408) (lf 1941731) (lf 1941731)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 116553870131228) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047094345) (lf 9371909873022863589454) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 990874390789013516) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624369291) (lf 9060122652) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 1026907583170396190) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936862535504150670) (lf 1022425976460066828) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023603) (lf 990888684977258516) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 8926265396) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 918829986595913774) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076770979996205891734) (lf 1130517866014703642) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436586065756220) (lf 140749837697080) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1302559) (lf 8926265434) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 1135009369000722486) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076771388835266596) (lf 140754334122032) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178789) (lf 1153029269497610302) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155205) (lf 3408225) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 954876376337989660) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 1026937269984690260) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 990896381021896716) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 86870478716958) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 963857187716382750) (lf 97318524477583) (lf 97318524477583)) (node (lf 941365585509941392) (lf 1022425976594284558) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007253) (lf 972865490509299734) (lf 2007253) (lf 2007253))) (node (node (lf 84023517546404981246148614) (lf 139646903238710) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276715) (lf 954858784957300782) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384921) (lf 138001998151750) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118554302) (lf 1153012775078117412) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 105014166282383) (lf 139647037456480) (lf 105014166282383) (lf 105014166282383)) (node (lf 175926021685304) (lf 126450683035702) (lf 175926021685304) (lf 175926021685304)) (node (lf 9076870068535266394310) (lf 124809335242812) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457327))) (node (node (node (lf 598041) (lf 3457387) (lf 598041) (lf 598041)) (node (lf 11611234443) (lf 1135024762163740700) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 9371972927815693402198) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906709713) (lf 936836692953399310) (lf 15906709713) (lf 15906709713))) (node (node (lf 1187857) (lf 918828890909671468) (lf 1187857) (lf 1187857)) (node (lf 97318524526761) (lf 1026915279751774252) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308434414017740820) (lf 1022424877485293588) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577781975) (lf 855771900465889306) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893333) (lf 1035940073407561804) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860077) (lf 116553870131252) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510272591) (lf 1022424878559035428) (lf 6510272591) (lf 6510272591)) (node (lf 3211529) (lf 990896382766727206) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 1144001175226662940) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 963872580879171642) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908937) (lf 124809335308356) (lf 1908937) (lf 1908937)) (lf 3277113))) (node (node (node (lf 1646745) (lf 3473789) (lf 1646745) (lf 1646745)) (node (lf 97318390292621) (lf 774706003769131038) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 9372081021903331885156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 720658413683654676) (lf 958547) (lf 958547))) (node (node (lf 14027202705) (lf 95666437832750) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 9371909854331165917228) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973401683) (lf 1022425977131155478) (lf 5973401683) (lf 5973401683)) (node (lf 1153056760913526968) (lf 990906277566218266) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 85232590831888008332066826) (lf 116557158760532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 138551150198956) (lf 117653784674356) (lf 138551150198956) (lf 138551150198956)) (node (lf 12913288357932064948254) (lf 1130517866820010022) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3195157) (lf 990895284463042616) (lf 3195157) (lf 3195157))) (node (node (lf 8412490009117514285188) (lf 95663954444316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393167559) (lf 963882476483821644) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958115) (lf 124809335472216) (lf 1958115) (lf 1958115)) (lf 3293509)))) (node (node (node (node (lf 1204363) (lf 3211609) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 126450682740764) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 1144027563506221134) (lf 14564270279) (lf 14564270279)) (node (lf 1941677) (lf 882793497290637324) (lf 1941677) (lf 1941677))) (node (node (lf 42334217805837) (lf 8926216220) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637904994343) (lf 7600896314765679738910) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071970524325265550) (lf 1044959917515800588) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1859795) (lf 1153024868632461332) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 138547525812276) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 1026916379263418414) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 124805576917028) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224719069) (lf 120959031050302) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 34636696870927) (lf 126452897726554) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551866543) (lf 113255738097718) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229092) (lf 1022431476971077688) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162407))) (node (node (node (lf 122887) (lf 3424613) (lf 122887) (lf 122887)) (node (lf 15637815465) (lf 1026933971449659420) (lf 15637815465) (lf 15637815465)) (node (lf 13893198019) (lf 9371972926716181774420) (lf 13893198019) (lf 13893198019)) (node (lf 1958063) (lf 140752253452300) (lf 1958063) (lf 1958063))) (node (node (lf 81605370651179753903570950) (lf 954849991347306526) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105872015) (lf 1035914782559649822) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107619411) (lf 138003474399246) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 990883187553255446) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 102263641817146) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150619963546) (lf 963865984212058158) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6107521051) (lf 138003206111320) (lf 6107521051) (lf 6107521051)) (node (lf 2105599) (lf 990895283120865316) (lf 2105599) (lf 2105599))) (node (node (lf 720663361889681550) (lf 1144039658604183652) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4765294659) (lf 138546787385398) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 140752723607612) (lf 1908841) (lf 1908841)) (lf 3309873))) (node (node (node (lf 1187975) (lf 3359091) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 126450683035676) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 126450683084890) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906513073) (lf 6936723447322287325198) (lf 15906513073) (lf 15906513073))) (node (node (lf 3288473613) (lf 1035922481221517356) (lf 3288473613) (lf 3288473613)) (node (lf 11879702673) (lf 8412553061706957799468) (lf 11879702673) (lf 11879702673)) (node (lf 121510599237829) (lf 124809334915092) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577798361) (lf 972865490777735194) (lf 16577798361) (lf 16577798361))) (node (node (lf 10805780629) (lf 954876379626373198) (lf 10805780629) (lf 10805780629)) (node (lf 8389107765) (lf 139646432886836) (lf 8389107765) (lf 8389107765)) (node (lf 6510207007) (lf 124809335046180) (lf 6510207007) (lf 6510207007)) (node (lf 3326217) (lf 990895283926171696) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 918828887084204060) (lf 12013838499) (lf 12013838499)) (node (lf 117111747322053) (lf 1035930175722438714) (lf 117111747322053) (lf 117111747322053)) (node (lf 893003) (lf 1022431477910601798) (lf 893003) (lf 893003)) (lf 3440955))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 86865042898974) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523106831) (lf 1022395190134030348) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 738678309751390228) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 1035923580733145134) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 1026915279752134700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 124809334931478) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153055660596461752) (lf 140748495519780) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 86871821664394) (lf 1026937272199315540) (lf 86871821664394) (lf 86871821664394)) (node (lf 4228341815) (lf 138546787336244) (lf 4228341815) (lf 4228341815)) (node (lf 843875) (lf 140752723427366) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 990906279579484216) (lf 3211543) (lf 3211543))) (node (node (lf 1368103) (lf 112155286732828) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1144026463994593356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859787) (lf 140754334449752) (lf 1859787) (lf 1859787)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p29034 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x309c2b18c549b7b15942b48c0e9adb1c346b68c631b6330642b78c449adb1c345f38c0d989a155c60f4be78ab215746064b6582ba0502582cc731293252463047cf90d21f3a56fc35d06c22b624e3c6af10c721a443186848f8721cc3e1482190ce20823b4c86b0ed125be82e87e0901b20343b1c86d0ec52536074849a92931594629494582ce247e079807a8e03242c4de86990d2217e4344866b0cd21bdc846823d01ee1c044a2807b1fce01342dc891f138d1c063808945807600f47058d650b223772380c0f70d121a4437b823d059e423403d8fe70bf21a6434885b9009a1a9c30686890dee0c4c38687010e1e247c4a489cb069a0e141da88390e29247e7058d810b5237a2485c9bd0d321a442fc868920f62d944a285cf0cd619a42ce86f7047a03dc01e807b1fce247c3878dc106be0d34485491f8bf21a6434885b9009a1c3c4e3894d12de0d1c48f496f9b7a35b42d48db0928b26f42fc896f128a08f42ec866a937b1a442fc86890bae19a421486f4928b2d9483d86050bf21c3c56f866f128a2f9c4dd89bd00f603c41498b04928b1c3c6e0834d128a250c6a58b8981ea01ea56fcb6520f61c3c5c48dc106c60d3456f89451286420a5c4cb6520f61c3c5f389bb137a01ec1718b05960a0d246e0496f96ca41ec34886890dee17642eb8dc11b520ecc6a58d970cca25ba5b2d07b0e1e42346e085cf16ca2f9c1a38b8896cb173c1af834d16c9423634886890dea05a437b507b8d221a2484686f920f642060b38d4aa0f71a24348908d0dee175c2ec907b0e1a352c4b780f520fa26742a9909492df180c2fc866f1be64204079807b1fc2011c6f48499198611fc4b750978ec621b43bf4c478aa6311a84ad095135926764ce899b00f526b64d589ad00f5425638684b1184231b42b48c5ca11b17e4846866f1a96424e0b2909181ea074a847cff709dd14be297875b80b61d6c4115085a10a1d62846cd4b211703cc844c16503a5421e410908590ce203a841c2e300f542066f98603007a00dc2398ddd194611244aa507f808e0b3283ec9bf138601ea83dc6990bf21c3c34485cf0cd6167c13e8372a0f303ac03d50779f420ed283ac16900f5060e29985488303060c00f8180a0e70b6c31f82c8a0e30f2c1e184eca0df0d9478d506d8c2a0d8c38c506b85e60bc421d439f8e1a19241cf50698fca1fbc418506781e60742832c169047a418e07b807aa0c31fbc3f2505f8fa2417642e884aa0131c241cb9008a0b71c241758395064541661fd85b6a0af21f43ed867f8e0a1cbc33f8322a0ab3f1443750538e120dfc8045051839a352241bc873106d413e07480cea09b12ac24c504b887211ba824c42700f51e264358788a08f1d6c02d47d9906a1f62822c61d0cd1215e42b85eaa08718ec39850418c7e0b1281fc6d50e611d2e3a58870a07b0964304503b8196126a81cc68f0d4613ba413c87f104d40de039807703951cde31d8736a06b0ee441cc87110e61faa3a7c74f107140ce085817ea063042c0a444c389861314015502f8c26409a28cc61f06f5144e28c86950a2540b631a87050d8a0e6c397502b8c7a1822814c441087e00aa813c7050e2640963dc90238e0a1b04316872ea04310e480b471d8c261aa438e48558e7a1cca1cfc39f0e65214e2c2858904211d4e3a988530bd51ed62f582ab10aa21cc3da501f8bd621bc43f8852905f1d3c417482990e620a221dc43d087600aa80ec02702fd0f3604b83cd022600aa424c8491105406e2c385890055201e42e8806a03305e40bd802aa02f18ac7f650158e0a1cba809c5830d7218842cf5011819609641ce82c8a01f096416447b9a00a21f22d7c4850b5d1d463a887b8a01b0ecc186484990d22122805c24b055540261758322a00f209c802c87f10dd400e42e87b6a003012c10786451fa51d6e42d875a9fff0f0c1ff4ffd807608bc0ed81f89ff703cc0e940ad806e0a040564ff98212041c352425b8c7e02d4056861d011a096c3044f1580721adc0974f0d8d2e1a8c2884f079e2a3c1c1168f0c9e2b08a41158f149fef00e40b0807a9fc716cc2108fe29feb16142da86089fe701341e4843907f93fc62c1858707c93fbe118822f051d3fb638782550c113fae3218fe9887218227f1c04b1fc53f9e025823300f53f96082816102513f8e109802908013f86026842100f53f7e1438fd69fbb04140944fdb9fae02bc315828e9fb303b40e44fd7806e02b23ccc86d0f313f4e1178fd29fab05940e84fd38096076c10947f990d61fe238dc75310de1c6a3a6c1e906ce1d327e8c70b0c421ae43934fcf885601ea7e5cfcb0e3621bc7e6c7530fb6217c19185e70d093f2e2ee85e10d0a0c8c43188690fbd2016081812c8e9b0f5c356809f0afa165c41f874d0f5a20147e4cfaf0bd211327e3c06f0a793f1643f87da9f870fe40154faf8c2e3eba7d5c57d0d5e18447d54fc1862a0eda7dfc1c1057206fa7dec5830b393eee3c088670ed93ee644483b90fdb1d443f64fb7884a1bd27dac7190bc20c8a7d9c6ab0c2a0da438a4fa9864a19e47d44fb191021f7643987dc9f5f027c1384fad85d20c8a7d5c1e90b2d3ea619385e10e293e9e3b4886b10153e961e1841b0d6a1adc1f34fa385a618d41c783b50e5e3e863f48f9f90fe21f27cec6bb0e55073e1b0809f032507360e6806f039d) (ReplayFast.packedGroup 6 0x16e47cb896d0cd216dc15884871fe90ad648587e900ba426c43e803d11b6183435382b50fb60e2c1c289248fb73e84381860d0d4e1c54437887f0fb600ec01e90251e8621cc2e68e86856b426c7d087030e2a21bc43f87db007a236c1be902510e6161436782b490e73e847aa88df213a251a3f4c90b00ba426c43e8fa1007a236c0348067006e00ec30289290d9a3d3c1be83a310e6250c49888dd213a1f6c43f87e903a23bfa439c05d1216426c43e860512521b347a783a306fa3e84381806900ce00dc01d860d0d4e074438a886f10e221fc43987db0fd63eb477f88d511660bac192816d111d3eb601b803b11a63bfe77f83b904ca389a7d0c363069a2352494c703007a236c4a789bf11c624dc1a6860d0d4e1c6c84e48c78e061834353871510e221cc3f583b690fb242c02e8929073e248412c88c7007a236c48c860d0d4e21f4367891b215a241a43ec90b0c0a0174494839f124209644638703007a236c48c86a70c1a1c54437887f10fa426c7d0909f00d201ac3478907063a0e2c37b90230b9a246a7d0c37d2046246c2c282b4873f1b341cf4f37872240923d7c85d0f5d24a602e806900d60c74485835f21360dec49442b58c7e17342dc82b51f2d24a601c803b116b3d0474f82fb1ef50176485803d11b61814494805d116925be3e78874916b1a4c2c288b51e9e25bc4768dce916b1a4c82183a480bb24a445a805d11cd393e6638c871343062468148c7806e00ec1a28363118d017602e806b10a616144838d7f0406246a463c29511a122d64948585121600f446d86051f421a4c345806900d60c7437b85bf0b0a00f446d8f371e9e0e847d688b51c9e1a4c034806b063a00f446d85851e6e3d3c1d08fad06be2684197805d10a6231a7d6c06900ce0742463c01100ce0174066806900d60c7446349a1807200ec6698d5305f63662494c6051f5a268401e88db00ba0054035820f214e24a4854c38b071e23a2494c05d00d6005410788e7123618d43609023110a21744258919120e080c4944f5592621a9c8544f358d963f2a4b7c05d00d60054107803b007a24dc48189bf13920e944a783870afa18c436482031eaa3cd41a6824b0b22414c4b785ac934326844904fad921600f446d805d002a01ac10790a71f5a3e86355835f215e0d7c3558703071e18d485486c5062a1cbc7d083b6a15f23f447488ff0c1a42b61c59024a15324c4499860d20493eb602e806b002a083c853803d11b618144d08f3780d201ac18e805d002a083c49b8903137e3c064e4838705ce0c542be86310d92080c79b830d0b7e1f4c2d687ef10993b4e12590528e2f1c0c38b4eaf84963eb2727c8fd11d2210446748b580ba01ac00a820f00d2019c01b8013002200ec12a829521521b347a783a1065e050406688c711d222d418a8e4e918f004c034805d028242b418a8f01118e393e7578e4f03323b4a856c899007200dc7cc50ab9d1e062471350a980ba01ac00a820f126e240c4e48f01862a080c78050a78b9a1b3c4d750a584ea182282bcf97200b07fc16782aa9f333a3c71381891dc93e5e2e686390cd53b6638a900520ad3a1e7cc85911f2d23b61c7838511d9386e70d81891da9387e01c8037007a3a1c70f81891db11c6e38d87daa04b1c0c8128714908307a4420483f83d220fa851c0692143019c0e9505fa0be4262420c6110afa1abc1ad82e7062a165417f884110ba1f1a84fc37b06754276124834920a5426e01b803b05b60944148483f8d5e15f430882d3048a0d6c2ca826d107e21a43d6509985ce0c541865095a0061f82846c1e91aa5421610d8d7c9eb30acc15c83429e9f18ec3994f4b806e00ec33585fd05213a4e01c803b023e0dec7494f37807600f47998f4f0b223d2a4d7c6390b71242e302890b139a2686366904292b33f143f449298afa00ec01e8f370b5a16447ac490b935e154c4d048db8b061ad42e7859c8e030d141dc46058c0a1c04494803b006e242c46d8037007a180c239908512b1242e4948037007a1c042e6890b0c061834353908d08e600dc01e870d212a42144ad5095806e00f4387908512ae24ec1c29026a11b24a401b803b0e02181446dc6650522199446d4ca38a66144246dc70d1946238c46c855311b5328e01b803b1945359642e88409947365c6b28265194542166f98ddd0892328a83dc62d0b551d66433875900b536a6842805a937b20fc434887492531a2434889bd0e0217642fc907b0cde24a46618d4a9b03056c03d4d01856a0842661c945123e1be2497c81d0efb21ac3be491f82ca247a494c5f90c06011c026849912521bcc4978cc31a01218643988610d09330e6f98de908fe330a680c69b00920134348851712c637fc27f8de8925f012468049298c06011c2fc804d0932012438689291a0224bc1848da8925f012c6c04929925e24a42b48938a10713fc4b1507b8e0226f484186910d1241ec37c86650bb2423403d81651a9542366ff8d970d361a4430285f90092011c025804d1a02330c6c082c71bd2145c15084ff11e91dde4368776a10712d42a58e06a103016c05087630ead41ee83d80f51a951dc63df88350ee141ee37986650bb241ec840807aa0f717e4023860500960b1c0248da91b2e34046618d8106120a844754e0b81fa04d26b6c70d1ada36f66de854f0aa2154c60b4dbd9b7a)) (q (ReplayFast.packedGroup 6 0x50400f80d4a1d70dac15a45d38c421ae4392459d8ba61672874c2590599433e31090cea1cf023c06650e582b60502871c23d063943863ab87a70409437e01390dd82c204a286dc2590675436604780d4a17b188c85e50d79ff204a27acc60f1eb1435680382b4a1a7185415a50d18efa1d22867c6b91f794336047904ea197023c06750c98c921cc63668730a18f164c862c4d32187206c42150c18c261c4a85fc6230d7a42f61f08fbca16f03ac06950a78c4e1c9a83dc647207d41b631385430e49409e07a81ca9fb7150c1f34fcb8d661bda7dac81710553ea608581409f4718348134f5987ae164a757c6cd0c8e1cc2705c0e901a534061228824892f17ec24b49298786100248fc7031f9521fe3818fb490db011c85b486b85b2429a425c5831095096e01b825a90d300dc7ed48678e063ea2432c7051f4516762c1859c90bf1c3c7ac485d8e123aba42dc0411c1521662bf907a90af012c6804855847a247a428c6d1125120ee381906c906b056c18e48338e1a2152408c23906390c9e38483268b2715f42c94121806204822d5c57f0b5507b601981ec83df00cc0f741eb806607aa1ecc03507b1029601780a4814300bc05040a3805e028a053c02f014d04de0208136826b010409a4139808204e2099c041026504960188124817b00fc05e40c1807e030205fc03f017d030e01f80c2840f010c103420980860822102c04304090f6e01a83da83e300cc0f841238062048a1f8c04507e10fce02283f287df01141f743f5808a0fd22d6c57f0b591d7643f875c8e8f216c3a347a590b61e923cdc85b0f351d9e42d87668edf216c3b747ff90b620423fec85b0ffd1fd643387f48f47219c3d1478190ce1e023bcc8670ef11fbe43387fc8fa71fbc3e947cb8fde1f2a3d9c7ef0f651e563f78794878320ec1e0481b9076206a404c83b10111e4e41d8792904b217442b47c590d21f1240bc869102d1f9e3f3882490271f9c40948018fce20023f9c83510a11efe41a87be8f4f20d43d3479d906a1e723a2c86d0e891fc643687f28e8721ac3a1479f90d620ca3afc86b0f3d1a1643286848ebb217c34245eb90b217aa1e0c7f10781016e3af805a8eaf1d7402d47558eae016a3a4c75500b5003e3a4800e8e8f1d1c00747458e8a003a85dc3d70c1e1ab4226809b052a07942cb43238e120c8a192c70906490ca638483288e271c0c38947198e061c622a0c7070a8116562be85948b2f15f42cb474d8c2e1d3284fc04d213d16be30f85ae96cb01245b2504f808e413a4d7c585135d22ce25588b2906f187441b46058e161812839c25120e51cde3868736a0871c34821503f8e1a40fa800c22f200102b607780ac9f3b1c2c7ce4fff809a3ffa808c64b202140c602490309fcb00e47f24fe3846a3f8a7eec0391fb9083e025820e8423012c10842138096084a10bc04b042d100602684008807013420143ff809a0ffa1fec04d07f91cd638687348e671c3439947318e1a1cc239cc70d0e710856025821483ef00ec0fb43438e1e0d0a394c70b0e5102ce01b80b2815f00dc05741e38b12078a1e7c587079d04b601c812c825700e40954129807204a2068c04701a1035602380d48b7b16142de4805807220120a1c049028505160248144829301240a441478092051a069c04701a5033602380cc819f011c06740b1806e02c205ac037016905060248140825f00e4097459f8b06167a2ddc5850b7516e62c285b88b6f16142db41f5807607d20fec03b03f907e601d81f883f700ec0fd43e5807a0f921f1c03d07c50fa601e83e887cf00f41f343eb807a0faa19dc70f06750cf6387833c867f1c3c19f43418e1e0d027d9c7031f6516862c185a08b47160c2d1472b8e161caa393c70b0e4d1c9638587249f6f011c7db4eff8e063bfa00ec03b0039236e30c88daa137187c84d48538096214a7f8c03d1fe13e9601e8fa484cf099c1318e2aa173183435390268e871d0c00750b7819a024485ac0930c1142ce200858707961a92858c6a5022a3cf2857c60104be097435290ad898e13240154f3d8c0217fc04c901a9e670c5442081e91e7a16a47994fb781d612247db50a784a203ac07882c71fa60a4284fc48707920ffa82cc68b0d261bd27dbc093019d3eb6023804b058d3e862c1859f0dee08e44854f558d6a173c37a4f4f8c2207a41364f439e8615842a98ac09e8731842b68ac89dff1c1c3828c6a9deb1b4431e85850b9a416271cce391db30134289484b8b1218040fc82908f6f1adc29d86f88b5f0b8c3f442af8d8a18d41c7857f040642643e8885d0f6e212c2d782ae8b3b1ad47db859c8dff251c37f4ea38da2145434686f89d0f1b4435b85330df138e636885130a2a0f2c1ff4c1d898213c24a3c55d0aa6307237fcc250ad2318237ec6fd0d0e1bfa4a1c16703a524a629b851692171bd437b8169063922ce31e843909350076031801d03f121f67708eb903323962439c019003605fa438cea31dea062471c48378c7a12ac33747e98c7a12c433744af8c7a175c25786688e371c0c38d47db8afe18c436487da8fcb15ec41b88708fb7080c2d6472f8e063b6238ac6a70c1a0ad6381871485631614853405d80ba426c31f890b0e0600f446d860510fa3e843f482b512862374124838512621b1480487e50fde2224811872f137218cc2c285cd0d9e) (ReplayFast.packedGroup 6 0x116c950c42307c94a7e17082410cd54a76345862924f54a6e1848ce6a4f300e493c529982c204ba941c2fb1abd49de1c29282a14349dc0b290a0a52f1a4c345927712861be294ac2db05214a4e07884b6a523175c334528f8ade2ab2946c575181d4a2e34985f70bfe1a7c0248047009a146c24f898f12d715bc4b55289847207e26d8c72d1b7a36c2943cd271a3e0bec66352859286352293bd27721114a0e1c58b94a5030b6c335527f82de2f7293ec241063949ee3a08724a4f30414044901aa4ef01c407980ed109549d603881d2a4e7138c8c552718e7a410a937c5650aa62f62936cbd70ab22f723adc75b0a4d49ae20583bf099e0fcc934c52b0ffa208a933c6251f79473e0ae91cea4cb040c094450f87860f9a286c50d0a1e1a92931c2330425498608181570289497e0ed81f4a0db1aec836525d81de3f5a7a2c2a91e8916ee118823f0b75496e178825d067549660af8128a4af168c11d8fbca4ab058c7ee525381de03dc23946dd8dba1b9c352512381ea448a928c4b501da11d2927c0e721cd49360248047038d492e0798942a4930f5c91152478e7e40fa918c2b11f2e490c1189230a48b1acc8af52438c72173433452418c323e8635a85cf1f4145360f2914ca47f13c423484eea47b1dbc3c6523b8b7e210291cc3a10e6f1cfc39b467383d2489a338c6730bda19c291bc15b028d48d63a582b49f3b150c7ce4feb8b0a3faa919d06111124052918c0f705c948be80a85e5064548b622584a10cd148ae2e486390cd140fe31d903ea4531d4c3d55227a35e0b9c89052259aca20b2911c593089648864048842a43f08ec0fe521da1ba1be2909d21313ed486e2e586faa427484c4fc873f242627e43669042a433152c79852178626147437c521587c2236a4f7c38b13dd484e2a989f4a4233e7c80a520f8d2a1bea8e5c6ab06a60ad2374c34d0e31043e086810f0dd2472a09dc025003e04ec8cd520d85f607aa905c1452413043c08686a4a40f021c0728fd7015e46e406692058872192c8f1520387de48064008772a3ff138c3fb51fda3ee1d228fdc4cf01fa049223cc5ed0bf611ca238c4790be611c2236c46d08b218228fcc2f104ba0d023fbc15f02551e763ce87f68f5316a410383f510021ea28fbc77d0ebe04cc1028197053203328fac02f01c21d222ccc59908ba0f928f9c5b109260ffa8f8c025004206127f4c7630fe202941ed82610b1607f224ec4210b6618747f483fe892f125c24e46418c821ce23dfc7570f7e0b528f7c38f07020e1c5cc51ed80f201dc18e51eb8266002c10251bf810a46fc8d251e98d0e1a5427751e780e6074a8f2c5791ed9478e3159144a3c301d40e951df81da250a8eec40d0eb1476e2f98607051d119622984650c11139626d84e50d49476608886a4a3af03f409151d583be07e28e9c22f041d474609080050141473e2848144a39b1ad42cf51cb8dbe1a928e4c1050255471e07f8189024546fe8df80a4a38b022405751c38612075c10451c180fe02fc05191bf8ec61daa8dec06f096d46ee271812aa373021c07280ce8cff3e7c7e2867e8d031c2433d88250fc2221433f467b8cf61a048dbd015236b3ec41914fc3a15a466c288813f1f8546ce11b81f8a36308e40fb51af85ce0c5417f5049807a41221f5c59b07d546b61d280cb074d46ae41d9055213946a62ac856518b9469e2ed90149e13036c78451a5810a02fa726c0dd1c99468e31a824b0e5d468620a8deea33f1d5c3f985c6a33b12fc25d8c34a33742b428a50f98d5643e2494c41b125146660eb81eaa32f09fc0fb5195868e0d6c1ae89dc988f315c6238c4ea3270ae407482e4a3230d8c1a6835f15a944361a0910d0679463e1b6918d8c2a1c628c5c163025d462612a833ea30f1a3c1a051858f721c628c1c7b90e2d460628f811f097613528bfc0ed016945f60ac8146a2f71ddc3bf5179811e05fa8bbc0e5016945d60cc8e52a2e71f1418051718d6245be18a82e722db047c180516b90723f028b4c36d21a71aa486951418c1e45028b3c2e9068e0c928b2c4330899458e08f84d6a2c3209c3c7515f8c520dbc393515d8d661c9a406c80d0149456e3098718a2b3042c0a15157862a0b9c18751558c521c9a321c6430dae0fec2db515383d21abc2ca515186a621728a7c6a90e2d45362df8594a297178415a514984a20a4a8a3c251059145161288608a28707a417f514187ae165a7e0c35f1f8144fe19986a4a27b3c841978ee48ea340a430445eb8ea217aa89dd0af0681440e21c8643220544e6043802aa1d71aac875513782ae050289ac2030555212642487daa26715fc36488629a0318dc680513186d644be3558716a0b709241ab905a817702ec31b82aca25b0524818810d067944ae3ae886ea2531d643b6512785d60c92892c15d028d448e0768472a2431f2c342511f8466085288ec07100ea072a88dc15f09e1446603983e4a22f0cbc0c0511582b20502889c7770ea944461748328a21f192c304510d84b20eaa6d4cda90949442e440874b0e25442630686a70e25035604880d4a20f097412f84c2a20b022c7eb510387f6125285ec5cb217944060b58342a1ff18541b182b4a1fb008417a50fb8f720ad287cc11f06d6135c15a881b10f143de1e183fca1eb0ad4879d055064943c61eb90ef89a6112c4038818a1db))) (q (q (ReplayFast.packedGroup 6 0xab652582ad17e60d2c1b2922b17a52fce5f98bd3275a0e149d74bf3855a3f445f986132457174461d4fd1855a095438785d31876183461b8583270a30244a6c5691861174e15685d18e824912156caed0c2a30ec3a08aed0c2230dc30a8c3b0c2e2fcc2e982ad08b6236a156caed0c2230dc30582ad187a18ec157c5cf0cd10ab63058aed0c2e2fcc3088c370c2a30ec35c85d3129a30e45258c311fa20d142c1870b055a2f4c2e88c09055e2cdc31f82590c12115446d494d8b9248ac22d8fbc855f0b4c5b982af174d1746576861717e6184461b861518763f441a28c3114960ab45e985830e16182c31e8837095610e49c2866904b217444a682e4855b176c2f0838502e20c9c3f090030ad215b46048ab3116620dc05b80cb059e0ab459b53afa7521b145d353ad85d62e9a9d5d06906514ea62ed85e1236d41d611e9074a74f08dc0fa53638a160512294c8610f9a0c32292c3e326c60f9a02bc52500ae14a29d2c41501c61d223cec0f1016907b62098591015e3f5c222826107b61e740f64d07868e341a97dc041029e1d620f6c2210b22075c0f650b581d2034497d90b4a747120c0d380c2a74318f433685f309350fae21383eaa73f166c0fc539d8af2120c251539b845a4e660aa8758a72f187c336539581de4dba873c0e921cd4e4e7d384a2a72303c423191c4a71f17b42fe828ea71b03d44a1538b81d603427e7c23f1f9d025604b80950c11476635e91d8891716c424583fea69f03c49a7538981ee12da8e9c1db23a54e1e07584b6a70b18f421c93838c3a1822683c2e90926341c18053818c2610cc2254b8982b22e229bfc6d50e69410e39f90428e6719241d18732a6fb187421c88b326f70acc9bcc0e910d944ae87582e722554dde2c385850d3e1a4c288841d07fd0b2e0af81c885870b2c2fe82c2a6d74dac2375375a0363e941e186a505e200aa9b9c5870b060f9a9b8c0e721954dbe0448fd6a6db02a412b8098a6d718ac7eb8470a6d318e433652ef81fa4bba993c40f077e11f499351d78296475a9b3c3e326760f1424a51d98c32167a089c11323b14d9603f9364a4eb01d493a536581b2028a9b1c6230b3d4d8613c8608a6bf075c102535d88ca02ba9adc035081e411a9acc41f00f54c5e0429316a6af1b843758ff8a6ab039c9905353a08e208c29645b78d9e16da9a8c16506394d3e22f80aea5a303c4968534d890602fa14bc45b07c50a3614685f5052d4d2e0b3880ca69306bc9035347803e3f5a9a2c5b304254cde0c49336a687109c1f3534188421002933c1f524ce07e299fc469015d4cf607680aea6770f0c20d83e2a673117c25b53378102028a323c6d50c8d4cd6120807aa667059c97ec0e703a14bbe0a592fd25dd4cc606c8449090647028acc1ad22b14cbe03f80d9017d4cb62e786190cd54cae0858144a653021c07280aea61b06e498653278a060fba992d1b9073a4b12466c8cd119601ea991c08910d146ee08291baa3bb01148ee53218026006c03d531f8022006403d51d18ec6474298ec3c507c93c560948f151ff14c6e08981848117022c0468608a633166c1f2525f845e497a98bc47f017d4c560cc82a101794c4e0cc91a4a5d700c49755311945628241a98a6c87e30efc2d483f0a61f06ec87340a580fe112405250a38c3e428a986c15d22b14c2e0728fd6901b00dc076807a894b103c06e844900fe203425244898912123c3045077880e0efc1f783d90fe21fea323c6470e71124e1a3838110b91246362838b062a41dc80a42bb8922124c30442b385660aec304530989fe04d2983c0ff05f60482139c265014909ae13585e104e54c16039807107ce00a40fc5303804603428ddc16323753f1e0398fc683df086c0eb81eea603090411c859ea5ff130429986b709e14bf68bd812288ef187423b52fb81220acc0684fcf81ee3f3a97cc2b70422008406852f7810a02f297ac591186d4b66047901a99a34b646a88d9905fa334282fc6290d16417c979c7410e4d029e22480e1014d4bc617c815102414bbe07e8132a59f16446a952cba59637642078deea10b4b3c8428d60a5db0bf48cc52eba08e1dec09152e981ca021c06652e7807600dc14a52e5810202828d9c5830b1246ca971c07723cd4b8607180db19714b7e0e98d269fb73f6c1f252dd81e64b6e0af81d2a5b34b6466982f719954b6617c82fb1aa54b5e0af92d581da074a969cd271a520ecc69252d188c602ba967c22704423532966c0350066355a965c4170826374a8e8c77723a14b26275846907d14b1e00c805f015d4b1604380d0a58734f42bc8d38a5831e0c09a4825904a1f8419452bf82b24af60da81c8a577057c09752b9826a24bc29352b78d261a2c37b52b581b2411a932c15724c94ace2c185892511341e7e287c0998b343468382fb19894ac624683fea55f164469852ad808a010467b52ab8d261a7c28a40c5818a126a954c5850b12084a953c3290bd21502952c5830b1208ec0fc50c78c1e0f5c863529d9bb6133c6fe52979a62133c69e50a385c619ba7f8c5830b0e0f9c8368ff0a0bf4a74390862920bd42862c1858709be0f9a3f9c7f30ead417e349868b20be1bdc8508d48a0bf17dc2ec905f00ce0b8c42580f10cdd417e82f8d488f7f0a843df505fa1464a5a44bc6c9070e1f6c101905e9127224c44b807aa547) (ReplayFast.packedGroup 6 0x46de1cc8635049646daa38c2b50bbe4f02a37c5fd052551b617485e6a8d7187c148546990ea205c26a51a7a34e1c4aa33c61f052551662b28ab88e7b0d4c39e529f84624a7a412c57f1049513e1eb8f22a73b1e749e6866ea26b18cca274865a8b221945f24b01848a0b4c89a415782ae4e724f4c38f28c10bbea3382ee8f6b15fc31882030f690bbe580836513d10bb617782ed0e861e5c0f545738ae63112a20d441170a0d74534546786c60d8453454658c7a12ac33645e78e0a179a9a2d3a92689518e06588b2a8c318d480a5421895650849f1528fa51a15cc947528da51a2ae2908d21110dd48be1b2871690cb51641c88aa08d0b0d6c432467b8fbe19ea2f3c5e70d0a218c830867b910648ba2f3c5e70cf5517e1b0886496530e3c5945457a8ae5176a2e85750ada3062a2ecc630ad6309aa2dc1c50382023c068473d8e7a2172a2cc38507062b2a8c1c635071e0d948c19014a8af2b2ca2acabd0ad22ab2a29c63f207951467c78f87099e3a7aa27c61506c643ea98cc63f263151362108512a897145428984c707fd51261c08b4ea88f08c41725445a6fa20daa21c2e916b151061b2835f140d50fe73681a71d915076a0e8342a75f12ac9d7543d8b9219b279ac4bb1e694f8e30e84ab27c52e6e5cd83d7177950ee255843908e550e60b993d4a86f05b476a50d1a1a204d29f8c09527e138660c78e18a86b059c0e851458c52417c8a2542f8daa50baa19c03d0076168aa18c6d50a2150be32483a30e7150b602f802a84df185487f82d3048a09bc43b542b8e2e50a63e5887aa84f18fc1d554258d361a7c9c2542386be0d945075421a14212629efc24505a64f7a9f6c86f104e4f5425e8875102e21dc40393ed22c9507e167866c9e6b0d34381837f05d63cd248fc2eb0d52247aa0ec25506f5506e0b88540923f12ec48f541982e605b4531541789f6218aa0acbbb070e2d22907c68d241d504e0c48e24a823047c490516fa2de24daa07c259073a0cfaa06c68f0d2e1bea82ad05521fd247e365891ea8170c5418045bd809601342de54098c0e0a423d2c2050f4a1e0aa03c16f032150160ed821090170ec478f479f8c463ef22bbc5770f3e202a9f5c57f27d5500e7fc812ca187430c2cb43278702092c1935401899e3caa910d22122c94ffe04f8e32a7fb209c9ea53fb90521f749fcc5410bd20c9a9fbc08903094fd60b893d4a54f209c7e292a6a7e706c40e453f182260612137c7af04dd4eae9d593d48f631e4c3d853ef82e22b0a9f6c18909ad4fae3638862a7d310941f153e7807600dc14653e586960d244f553e3887211d29f0c6d7135d4f7e04f861704dd4f7603a806f05c902c607780b0a7b739440d38eb0a7b3063c78d43c5878a110a9ebce59034e3ae2716c259067d11ae74b8ee9031238b222bc45708d61822912c6ad07ae48949eac4bd27a542ee6b2880721754f4e2198540a7a3022c05753cfa35e288a912d2250b2d4f3607780b4a79717b42fd846ea79310941f34e9b9d360d841ae8adaa03b008c80e53c7878a0f8a74dca0f06b627b2718ce9b1dda062471853c581e24dba0a1c15d0285025e04b808908e94f0e089817ea78312f42a053bf85264ca48a353bd8092011c0e24f0d9e1a2d9428d53bb94fa0e1c54e53b98e0e12f443053b78b46495c0fa53b585b640429d9c61d0c7a10e445984952142143c239503b8c9640ea9d8c259073a0d0a9d7c4390c3a22cc8508474a75b0224059539f8c3e19ba3e8c30d0556400c3e850058c7219b480289ae872b2eac1ca8ab4a73b040c0a145e58d8a3e7c7e290150bca414a2f5c60d0d4e165205dc4370bd602ea9cdc61f26db09541475363a39647e2412c24b0c621c244124f4f86b60b4c1228f4ea68b0d3415a886f1f8a0e1436290530bca43ea992c63f04a20b6c30f82c51ffa0a3a2e9c86f0bca174a82bd05705614c66128861f0c11472e010802502fd38a604f83671c511ece3d9887aa1f743ec80a5151a39641548a8513b8e1e44ea3d4c40d0f5142be38790aea16701348594fd18d8a3f4298bc41527394c5620c939aa4df021498a526da4de49b2935c15324d546fe06c91be827701a409d5137820644da33dc5e30cf5212e2f7884a86470bac1914b8980922e22983c151260d4c2606e931684e7037c13943f188260fc297cc14f2611029606e80a4a5db086c976529f81d24be2906c61f253d470606c91c0a3f7053c8fd4581844a48321e0c58107814c2e0ae9362a58b08ec9cf459988561662245c421091548ce21e936ca457039499251f3884e4c628ccc2352689465e10d9198a29310848f950f7846e465a784c0dd1e1139360718e4ca17b1ad485e485b8296216a42cc6c110b1215e1188856906718ec41950a1810e4c2a84fc15f2391143e20d850ea087039496246d3884a4282320c6d30c813e763138f9ca07f106c87b5009883a427a302c5f10c0940060ed90009fff106c7ff4fd1872e48cc804432384920e5c1914bf385b6452239ed06110f61c5a305c6cd2085174e7e28322855b292c2e98bd30c16292c5f985d317a62dcc17482ad0bc20ca4830887b187644c4525460b82e230c2156c2ad187a1cf42e98bd316e60ba45258bf30bbe1784618817106521f8c4178541097e40fc61745d38ba60ab461e8c3b0c1a30dc30586cd0e7e3e825f9c35d16e5)) (q (ReplayFast.packedGroup 6 0x19b4377866e9b6732446d784491b654a7630694d699c74a74671556181ea19baaafcc871a4a099468f542d8b12161c033942caabb347c69382f71a5126864d08cc6aab701ac03382e4aa8b160c5858b8f17da0d24aa28d529a9f08941148d4e8ff31fe41f74d5587a213c266acd551b360bec66a55598d261a2c37d86610df1555e22f83e4aaab16142c385090801554e6a685911ae155462739532aa9f05640e4554d86d24232aa5c6a70c0217bc87f8715068a0d7c1478adaaa9311d40779074aa8f43fc3d98f4ea55f4abc68f554598ee07a4585528399be4a0c6d154a18192126a2c9d4a10b25550e64f90a1058d5506174835305fd54fe174875caa7b333c2678d86aa77358c6ca8265194154e611a8852aa6f074c69255358d261a7c35086990d1606d40d890b0a9d316142c394e8aa6710949b955318a9e3192a97c5830b1209f4a96c23703ed54ae6af85911bad54a62ff869f0b0617bc2c3868b0846109423a84ef07d14b6608592d8aa4f142424a552585f20bec79f5411a82222b2a91c5f50bfa19aa83cc42920f13a5608f81e91d295076a0e833c933700e401d88d9133625dc48a81e9023e1d0474a552186d20db4449551fa2e60ad2a8ec5330de9546e29986d1098205840ad92ff0a2e3f6c1fc8ffe9283175c2ec807a927f250449f85530c162542826c63d009a011c21c904caa33107c21484948b6f17342db551786d644c4a148302a39f107c8e78509004e0ff2a8ac6c507164262a89c049009a146aa88c38b20453c3634b8f0ca45f1aac8b69429245d543e05780b50c3e022a9acc483238140360269358a0174034805550d9f0238dc0c78ea0aa173e1474e84cf1f19501e1ae811f280d14a617386b1062a14a284ac631212954261ab82490732461e31a86748e5718a41b78255230e1caaa83c86f104e4f4aa82c86b096d540e20e8400aa030d44888c1712221407e2be860d203e1c5238dc71b065146d6354922e8e5f35948a946758e5e19d433c91b48ceb405433a872ea9ff183c35382b4a12b0e4c7698203212a0aaaa7ec23b03ed53ee178825d06851ed612282d30f6945868b081cea9f31ac408f8302a9ef184c87554f587123f02a79c7c5235d53c6044802aa9df1a0c33e8677069a520e1c285d3a752520c2e982b4a947528c517836517d953b625680c4981b36f46065433887250ca463c365118d53ae8919088a9d310841ff4d018afa34025f9c61f17e54e2633493890cd5539e7b385911e71511e07482b7288d4dc60d79370a9cb157c60f54e3813a064aa70c34d070a43ea89ac38b2269537e13880df04d9537604f8e3e9a03184468053ed87162a4a7a8cf5f1cd60a847a84fb587ae18348b293ed056a06340c793d51f6a5362a6dd10910ea205c43b8807097a0f5c9c0857909a5536625e83d709ad48861eb92212281535e7ac89bd05694d163629344a83f1284a0f54d58c3a50f23dcd0150f72453aa69d3dd20cd1fce35a87f2a9a31f1418147f38c761b342ce45c58fe61712a67c73b20f5533624a94cb883e1002832c6d10df5167630c85cf265a3d542ce866920ca1bda99ac08f030d10ae215933497d716fc8a94be38d66186c93d4bdf97be2f8c2a98beaa99310a424b54c78e961c62a62c4c10a6614525f5c60b17d5530e3668738a3d71e043d191eaa9830a049ca54bf84fa497a9bcc0e926f218f406954bd828e05043689208a9771acc39254b9884a00f402380e920e952de7b88e99099e3d9aa5ac15f1fb9444e0a980ff222551d67ac83d724411f26a3a87c8a9670d7453a54b1a8462e3aa57c439095611baa56c01f00de04a2a55c61d27621a84835943ca08b12ac31e9044a21f096488754898bd626f488454778fc61e4c0b88192a29718fc12882db2295514e31f825105b65224149514ba8ee0b1a82ac0fd25d5414e1a69052a027415484e45b9a026497c2dc50538fba1d2c8a59052a41b0b84906543d8e1e514a9efc36127bd4f961a693e4a62f037498b53a381ba4e8a937c0db24dd04ee030813aa8771864a1e51418d5a4502944c61d2875451638591449eb31ab47ac51538c22454a0efc1df251147f602191fca2571aac8955375809a4dd2a54c61d0cd5529e21484b6a86712ac24a505b8c2a416a310c621286552960708da88b9317242d050f3869a43cc38b54a386960d3453a43fb8dae0fea33dc7cf0cf552864de8712a93f0b6c9cb51278696449aa4ec34b068e2832a4dc3c307c94a0630f863f250150f631c943c8ea318f43a852b9829e4ae2a40c1db258945de3cc884e88831c2ca4040b1a2ee02c4220849aa77f09449df549987a213caa48c64b2921451e3259146a92f094431f82db0589525631f82c6a9273ffc2785113a2260492893c171224d524606582c6a91f05c49e943fb87f6146a9a2c2eb072e4d12a46c251058d522e2f985fb0cd5522699482c6a90f1b5c32285b8a90b09541725483a75243ea2f1c4bd0bc5508621c9420a903192c8a2547f82e22af2a3ec11f06a20c02a22c63d2889469e38783410d424e1282dc3570e36416a2f1d1a70bba178c9088712a2e745cc43a538f84923f42906c239271e4832a3dc4bd09763112a3cd209029151de9948290a34f1c0c4308863110221d48d3547590361352a39c09503094ece25593b2a67b022499e54218c7a12aca10850f08dd) (ReplayFast.packedGroup 6 0x55bc1d58d9b061234b4679815920cd0a6e14c8585053a55fc10189c9053655bc1d58d2d1b0a493c1508cb285370a640f786010d420d0c1d5829b1b060c2467681b51a490a6e350860106820d142c28583040631d40f782a305360b4c584905f18f22e3438183151a1a14fc634429d8b0a162414c82171ade359c1d583af068a0cbc2c285890532085c6848c7b03de35a42c1831505a635fc69181b7195a0a7415385c720be2e2c5c78b810a7f14fc80f45c7960e2bf43a0853f203e2c2a1d7c1ef1ad20ecc6b541ef875e07bcab386930d16171c1d781ef0e823fc2427c165063a01c484445c7884a0eee3a086f4875f07bc6f395670b0a0ebc63c83bb00e6106c84484d08a47213c6ef44d18b8e34d21ddd56703de0ebc4e783bb0b0a31e46f392b3210a00f42fb85830bde161c9b983e5088a27044ca84eb08d2134433688551a7a34e42e3852317d211ec7ff49c18b06161c0f783e526e6559c1d789cf07762f1c2c28c7918ee4acc6f385f70c0217bc82c89c10cda117c255829107fe2c2c5c781e9108235342d48d589383199c4e043bb807a160c2c386d3084a0f942fb85ff0bde31f4aa4866c875f559c2fb85ef07760ebc3788668875f160c2c381ef077610941f283af007a559c63ec5f70bde12d483a86f10cd50eee1d78de72ace4acc84281ef007a17dc2c185ef0b0a161c1dd841b1ffe143c1f2847b088a12ac336885509a234f44e084eb08d234e45f4cd1f1a4600cc0218cc7190e054ca5249c1847a17fc34f85ef0d1611d427780ef1fed13462688419082e37aa268d1a11bf50eee26889c1059e16142c18c750626442443d87ed2afa0eea4e0c5850b0631d43538bc5256607bcab385f70d3e18042f785870d1619b4211899526e60f94277845f022e0a44584836321fe2e3443a82e703d25342268c3af03de379cab385830b0e13444e0884f08460f9425a90890b8d27066f3956703de17dc2f784a10cda270403b8ffb0b8d270601e88550b8d26562c185872545213e6f785a91ae9171e69185a91a8913460f784d126e601cc8448d3489a34acc6ac81ef2ace0c4c2fb869f0c02160c2f785870d16134403c823d07ca19b46c4845b08be13bc1488c97022e09945838adb15ba1a9c1af82e722e6552a268d567075e07bc01e869f0b06161c34584d107ca148c22d84b5211d148e2fb85ef0cda215469a44d183de0f7c2a58de2875f07bc6f395670d261a7c2c185850b0e0194024804d139626dc1f283010de2145c82689950aae25d2180cd7d1c1107be9598be9068a559c18985f70b0617bc6b08bc303de045cac08b8b047a0b9c335874118ee1aaca15830083df35743788d5d0b0635845e1858518ea27046f39567210a4b345f48345075e1a7c34584f1187e31b46658d930a4631f466e84d1099a37dc3908c77229e171c43a884f22661e6417381ee8a47133c291919f01ae42246634d939996335c6ea8153233e035c8448d309997104c20c8dd483df364c66581ef1af2133c6664d939aae07bc6b84d619ac256046da4d61875e379caa991771b2616a42c295670bde17dc11e866b1ac231045e28be9068a0c4c5c6874105ce31e49178a729ac316145e295670bde17dc11e866b17d20d14189869f0d16358463c860d0d4e1bc42788b8d022e55da8bbc5f70bde559c11e866b00f216142c386f11b6a100493292aa9bcf16142c492629b6b35743a0869f0d16357437884f1075e54ac2a692af0bfe17bca754d939ba216446ac4d5d97d2559c2f785f70cd654bc33480f7047a47b42c1905902d255d483e4be9aace1a4c3458d930dea0ebc30086a10b0617bc3a08d5d02c24acc18e8219047a08cc7f2828f06824644aa28daf1aa636d4355859117862c1c8098be89b6b36bc6a98d6b082616440f791770b8d35763a08d93075e1a7c2c1868b09e24acc6f38db51aba4b3c6ab8cd705fa52c2967c5911995357663b835f1715332e6ae84cf1995379e2c18c43187e2dd41af92cf1b5d364eab385f70bde1bc46c984290cd1364e0b483af2ace17dc2f785850b12161c34586f10cd219ac393823d01ee084c990931f00ba00ac80689cb1afb35fc2d48de6875f559c70486f1075d35863909578875f0ebcac14ce1aade4ec21d7d5670bee18042f7858500e208e411e82331ac2364c6be8ce11b760a3c1318add16120ebc1018d451b9a2b4cab582c699c3559c1198d7d047a364c11c8d611bb237ec70485f70c021614ac29587253233842678af12ada0994aa18b3aab0f1a7c34584ed0e420deaac2c5f70bde559c11e866d047237ec6ec869f0c021a2c148958509e213b486e801f25a15616ab3958525323382ac2d567046635f411e80710bee18042c284cf2ada2ceca4b82c72ad63512ac1d567063a05946a2558182c20c72abfc9391396080c482557d98f20d94539557b9b761c8470055798d3e1a2c37884ecaaef0b9ca8f55759c12376c2c88d62aae74abc6a2556f82f255baab8c10522f155be0bd901aa3230d148c895449b6b36d46d784cf19a54a76356929caa7b54f46c6556d9882080c5d5556b836e3f5253ecb23071229f280cc6010d4216242c38903164624141bf8b2b20320d0aab4c6ef04821a4c3458cc329ad559e3778241063a05946a4552d8b061624a9655658bfe160c2f785871fb611d41f25563a47e0f92a6bc5f70bde)))) (q (q (q (ReplayFast.packedGroup 6 0x1a8419d8ad321360dea29fc195070e031a1dbc38906fe2a8a1d7c741032a031c1d78305076235fc5a88d94875f1d040f78da685371a4c34586f70df2058c4a04195876e2f1c14d819516460b6c56e952d06c60dec2c183af17850ede14d83b70cc60a6c82f952d15ba160c5e1853f1ac50ede18c80c703de36941d6957b1c110c660f786930d1616fc3a086f6853717dc2c280c70b120df4300819516460b14109807500e254dc0f780c70b0a17dc1be8601032a2c8c1628589042601d403883b125bd065649b8939018e0df430086a123de0e341a1956f1539031e0f786930bee17bc3458195018e0a6c6a486f92ac2250a063c195018e17bc34583450e4e163c5e3429b832a36fc063829b178e031c2f781950d161c9418c823f2a5e24dc49c8583178607bc34986f90bae1b4c4a28ddb0e262e741eb8bab09c60eda389c1ef0d26065434586f9018e24dc2f78725063208fc49c85d7128a1b4c332952f16a6058c1dbd28716bd0c660ca8b088537160c0638bc3059e0c620cac7130cc6031c51186010bde160c5e189c9178e1c4c2df829b068a1c5443b8d650bd607946628291013621ec3f688790f262d7c1db82fb032933160638583178627245e387130b7e0a6c1a2871510ee359456e915316bd2726389905f0b061624a7e80c715ba0a6c3908bc31abe14fe0f48b5e85371c4c06385831786162414d8bc720be2b74a7e8b5f0a7e423214dc5bf0b062f0ca4481e50cc60a6a389c0c70e822f042c180c717862f1c353860d0d2607bc34586fb0a3a1c4c43c887b0e9e1fb451183650bee17bc2bd941f0771163e1b28a228537160c5e186010bde0a6a1d7d08d16bd0a6e1478add2a9a2d7a063c3af018e163c4e4829b03de1a4c2f7868b0dee017411f85d7198a24146618d48998b0b6c1bd4b538bfe17bc9298473263e02b25a8c5850b1208c41094ad399ba012c56943af8b1e031c66a8583053627241d7869303de1a2c33186fb059e0d141dc87eb0e962d4418a8d9b1a4e059c1ce906696a32e3c38a8b8a95a717dc300839d20fe33721d7c2cf068a2d445a98319a06a1c52063c5f70c020ebc063831915a633141d38ce1058e06dc6a48d450dda19849618b8699c316142c48213138201c403a81d31a8933162c780c7075e18042fb8fad03de248466e831915a60cbc0e68d491a8a349c6928d030dda19844e085d7045234f469c8d2301c61054021830919ce44dc66380312226132c9b9929686331a8406389210c0217dc1d78fad1392163c14d8cd519ba33841a186930b7e07bc34586fb0bee17bc33684290d421a642c281cd1a4e34947838d03063233c4299853b028e42cc6738d35255a0c242068d231fa60afc68f8cc5195600cc06d912925ed33c62a48d4099c30cbc0e68d2c99bb1a846704cd58b1e27241ba4ccdaaa21bea662c5f70c0216142c482c7042601c403a81c91a060a9e67381991955031e4e4858f075e031c15381ef039a31f618a8d26818f031c0b589c90b1e1804350834306e9031e30085f7075e3eb44e4858f03de161406382a7058a0b246878fd318f63352153c39d06e9031e30085f7075e3eb40f785850b12031c93282a7058e084c03a8fdd062a3432153cc7b1a1e0afc1534c7b807216242c3808f020a00aa063c3af1392163c2c1858918f6031c03a81f918f931ee0f785f70c02161416482c71fa631ea063c6010bee0ebc7d689c90b1e07bc66280c7199933162c28141198a00ec7e9901b011e0a9a662ccd5198a0cbc99a4ccda37217dc30085830b0a1624009801f019e01c410981f910960b146628379865e0de2063c3af1392163c2fb86010b0a031c63e8fd3058a0dd40e4832f1a0531f64e4858f03de335463dccc518f30cbc1ba4be9a8324fbc4eb4ad38bee180416289c11b9927e635582b4875f0a6c4fc8ad30b062d440f7858903f60ebc58949f993f20a6c2c28589042e163c0f7826116260c546cd8d831ad20eac197821d1a1a2fa46778d27036e32c406d926f0ee20b525f4c1b51a4d27e614d89c916a6160c5a8860d0d4e163c1a28b2b05d643d44fc817116912c260f792b69393163c4e48b08971b06dc0e64b0983de369c0f78b08961706dc0e84b098e42368a4e4c9c90e82373a4e4c9c90bde1a2c93d49c98b1e0a6c39089c9062a2c4c1ce90509393163c82f8370938316142c485c7846a084a2c7c68b0bde0a6c29f8dab25e607bc6cc858f062a2c4c1ce81cd1a51163e2c78cf1074e06d4694458f8b8e07bc6cc86010b0617bc2c28589061235ac1098fd3046a3fbc6a98dbb15b62e2c5c78b690b1e404a2e3c1ef062a36621a9c35306d60d445f6435394ea0d4c517453f8a7e417c74d453fa84652cc5c742a79a1233941848d0c853b349c94d8d22853716142c48299042e0a6c1d28d6f040607bc6cd831517190a6e0f786010d42160c2c2829b053a0d041a282a7040631d4539853f20be0a0463c8b8d0d4e183417383151a1a323c0c4951e8a7f0a7414d86a10c020d04a9782a7040616142c18c7503de2c245c683af862a07a46a842a78b0a162414c821703de35a418a8a0f0b0a162414c8217053a3424350860106820a6c15382811916062466692dd1a450a9e14d82990b0a162410b8d2305474f747fd429d8b0a162414c8217053a35bc1d581b11a450a7614d829903de1614abf82031392) (ReplayFast.packedGroup 6 0x32d407f8b19026a1e0c0e9876f00ea084c9378d708003000c00081891a2234c40f881b1039907c60f7800b1b0e36740f5c3b11b85002e0f785c11b39000e0f78d9d045208946c391b31aad00060018dd303de36740a8800119ea03f40f58c9503e204843bd800b0f3616020f8c1ef1b3a160c2c482fb05f2355c6d7828703f507ae0008cf501fa000c6e981ef1b3a05442fb85ef01c2002c09082fb1aae46cc952866c801703f40208dd303de36740a880310b0a161c3ba877b0efa411c20292cb0812374420084f5026e0c244e08d708003000c6e981ef1b3a054408b8031009207c418c87d70ef61c4c0008cb5007e1d543cc87bf1aae0bec98381211a2203ec00581eb0faa32541328d8705ee0c6a3eac5890b0e00dca7847bf8006374c38981f1000232d40f791b31b0e00fc6ce81510062160c2c48ffd03f635c413087be8003000c6e9871306321dec0f8804903de36740a880310b0616243ea8d870002355c01d92d91a2203fc09082f91ffa4a940fd8daf1ae237641308287161232543b18bec80030c643bd87d51b0e000c6e9871303e201240f78d9d02a200c417d930702423444000800b25b21d5401b8799192a09940f547d5809207bc6ce81512366355c17d93070242344407d8b5325b11c4e0f78d9d01c6361c2e0c7131a610c660018dd30f360c642c0c0e301ba2c546c38cb51ae20eb611882b710a50c6601880031ba607c40f78d9d02a2411c0218d7103de36742c18ffd1aae0bec44a41f1880a105420487d51ba9000e69881ef1b3a1c4c6628d57171a344407f81ef1b3a054453e81210ef61d9c6c38003192a09945f6400380061e742318dd68007361c6628d57171a344407f81ef1b3a054453e81210ef61e6c3bb83190b0a09840f891970b0235c40018a0b075a27046ec43ad83de36740a880310b820eb43aa4cc5971a344407f81ef1b3a054453e81210ef61d9c2c18589236607ec6c3826117da325414383b31b5d2fb604080df014129f65c68d1103de367418c8151022e00c4349869f0d421a642c185850b12161c34582fb05f2355c6d7803b236607e4952801d03f63ff41438d8700f237641308d71192a037c02192e50eca1d648ee8a7d1ba24ac48584b8d83de36742c185891a6203d45c682fb1aae47840fc4b8d83de045c5f68b8d1b3a331417b89fa998b355c64a86010bde361c148826513b12fb66988b8d192a2fb40f78d9d0632054401885830b0a162495281fb1ffa37641308d7123a2010c3aa8a0b0b82282263ec0f52a9d2fb60f78d9d01be1c4c6c34319845a08a418c41ef83de34c25e3c60f244507be84981ee971b4e446eb4b5380d206e40a04b2585724c3a56ec6650cce41624e4d05f0a990c666c386651bb107be6989089164a361c6f38d7116a6370c2fb8601058a2b743cc8b150ec61a4c2ff85ef00e6019c02f80ed01ce448c64a8cb5171a01fc05081891bae34440e6956f0a96272439c849b03de0c646ec4b53822e2d4c033805f01da039ca9a81cc96a705946f38d71164a361c10e8add0f322c540218b5300624fcc0e48d11036a06dc67a8cb5029644a49374b8d8b06162413082652362355a592d08b1a612c566e985830b12038c06e80e11b0e32d464a853f21ee163c6d78d5704c24bb256ecde71ae22b7467a814b164a010c0188b1501ae1d545a980f51a612d4e5a98dd2962b2b7467a814b01fa1dfc5af819716292d7e58c813496a7105496586f31ba92b762fb85ef15ba2d4c4e4866c96a7424c6984add9bb6056c6b8804300621bbc56e8dd90de208846ea81530eaa2d4c3338dd296a7038406e8d31192a32d40d98fd8964b08844e48dd8963313d42c2858709fa140c6ea94cb1ba12c567ea8d309613010c110875493931bbc6ed42f799ae2d446b8858505ee46cc1018d5705f6282a389c71306261a4c345924b0df51c4e3318dda85ef0bdc0aa8d312496375217bc2f70e262c2410f91b30086355c96681d721c11c4e389830919ea040c4e48d309613376c331866725951c4e3898d3095bb29f43318dd894fb1014665840d0fab55546e84713a3661c4c1828dc3061233d43afc0f3257d1c4e66b8151043e355c0eb82fb040a1d7c3ea831a85ef087c06b87131aae075c1d68d8705ee34c43af83af040a33d41828159257a370a1d6c0db076234c465a8b8d1b850bde3cb87d50e26355c028821f1a620eb465a80d9192a0bdc92e801f13920c6c17d925919ad2726184830519ea370c0ac81b502810bde1308281232e0bdc6d743ad9a621e5c3898d5703ae035c30086a1008e0eb4130905f232e160417b8cd71b5e057c63d88cb86ea07240db8342875b011c69887d50e26355c028821f0c021a844658dc3060a0eb418d8daf05f6335c63d834306e1232e0db82b929a51c4e8d98d8701b6037c1d98cb5192a36bc14390a08b1f021c92e453f810e02b21d7c21f0612081210bc38b162907be0f785850b0e0ffc6e8848516320e5c59241ef8b0a162414c82a9042e35c20cacfb92045031e0ca80c703de16142c483af0a7e084c038807503a20e2463e8a8a8a7f031c1be85f70c0214fc1d78a7d059a163c0ca81ef0d420e241db88cb15160d0c18a92d919de0c2c6b4458f8bee1804023804b05990ebe06381950b1e0ebc0f7837f16d22fb41af831506ea36622c7c53f018e0df480c83af0c02)) (q (ReplayFast.packedGroup 6 0x17fc1f685f7016e128424c8c91012e1b4c349869f0a2232d4669ccc31471025e2ff85ef08ea025c63d4c918bfe0fb42fb80b709421264000889b007a17bc79e8c9119a611d463d4cd380020fb42ff85f7016e128424c889b007a3cf464886930d3e1b4c6698d190a2228ec51c81a10aca274406395350e71334e00086d307da1a4c34f851109f228e2648c3ed0d261a7c2c185872aa2040c28b8a39192213ac9b983e9146e28f481b84450a3e065c8e08c9a992337dc27f8cfe98f71a7c2c185870d160fa41f2842509dd06561698194961308d416342cb81da0b2a410c77303910266076943480af000458480571a0602644108d4093431834353902490432f242fb85830b0e1b4c964846916be331c1f2818b00e634a405a8281272d026634985830b0e1a2c64389a12aa23504275929926861bea02bcb090002015c410809916a713ac9b9807325b5026600080b7104231ec5a985ff0c02026401e86930d3e1a8434c868b19220454858942d192b01840e94c91816e00f402481591922208464a85ff132a17dc63d84990da61a4c30086a10b06161c8be81972a6a0d0c39c80c703a601cc1f28fdb088a0ddc1308cd3141646fa669cc9b193215e46d84c9598f61b4c349869f0a21324664a818b0312324264acc81031a334a63dc995182717dc2ff858510252d4e64280d9005e000441089951a2a1b4c68c803f016e00f434985f70bfe1a7c35086990d161264689847f16a6304c28b90b121063392609cd130bfe00044ca85f7093200f40248f3d182604fc0e64c138002265468a86d31a3213e42bc8c0e96a7344c4ca8d150da6346420a86930d3e160c2c2858709d60fa49a18805088a347428b8ce5029e13fc6088b53182520863b991e70bfe160c2f7858707ca11d407a89430d3e4dcc34584ef0bde17fc2c1858707ca0bdc23a47738b06161c03b807500de059c9b9877307c912b630085ff013200f4349869f0d421a642c185ef0b0a16242c3868b009a106c4948f3d07ca11d42568821039604fc7e19551216120860b3813a80af02dc00085f70bfe16145e480571027126c7ff40579612015a3b9c69f0d160f7c277815f264204a202bc001179231ec2c1858719aa55449648d1b0ee611146f18ded0002160c2c383e909960684984876d104237dc27c857900ad1dce34f86930a221dcc6ef8de1192a3e9c98b47739bda0684984877310264c5c6fb4cd580022f240768cd512861a2c34f85830b0e13bc1f484451bee346c0d08de31bda4c5c7d3930899ab0004001c0ed08d2000a64ac0dd234a4c4c0cb815719fd31ee2c18587192a31ec5e484691bd932562c2847b1ffe11fc64a84691bc5331684486fa992b160c2c38c7b87ca01dc96a4bc98b06161c2119556961302dc00085f70bfe16145848c95198a02249a7849b1ffe282c3498cc50faa1a7c2c280010bee17fc05b8089269e126c7ff851b18f600f45e48de30a0633fa5e4c5f70bfe02dc24d869312c6337c6f68cff034e216c5548783036255bc3b787391b922f249d18399018d331600085ff0d3e160c2f785870d163314a94937307ca13bc9c684749997031c349869f0b0a3ffc28d8dbd17cf2f9c6d84cc5816e00042fb85ff0b0a265424d8fff1416305600086d30b0a3ffc34f86930a2232d46618995181e331439f8c15018d164e3538592982b000401e8c148b2718342c94c158b0a304c31686c10b0630444b18741039a3054ab7860d0d4e53845e44cc59be215e46fe4cc3998613e427e8cf6998737842818cfc996b05648ac4c95816e000434985f70bfe1a7c2c28bed093634e47ff84831a6a35043698d3d2586144427c8c0e98f7160c2c3808908d2446499f47d58092042c3ea4bed932a35025c6c6930d1608fc3318cc300c2419a5afc69f0b06161c34584272ac64d0a5a9c5c31b512c666a487210a912c56390854a961300040828b0909d6350417b80978bfe041458484eb016e17dc2c2849b1ffe282c04b4b09a6e601dc0954097aaa21a7c34985851ffe1444082803d0b0617bc2c485871bee378c27c8c1312c6406c04b83e500f2109c70085a9042635ea53ec1ad0395282e24184851bbd270691e817691d704d43c387e70a59225620a852c8faf1a4c34f8049009a145a3dfc30b11d51e6e02391388f330a441bd471388c615322e0c10320351606231879c800300046eb431981e2118c001c0b520be152a000c0030002335c69882f782be42420f7c04718f507ae2c285872a0501f62318546800734c40f58dd30002335c34985f70bfe1a7c2c2858702be07340e9819700e6039c0018cb50936344424183ff00fa374428d8cf50a06303a0f5cdd30002335c2bc8d3103d6375203ecdd30002335c01c85f70bfe012496c81ad196a126c2418aac8007000466b8dd3007205ac0f58dd503de000c40e87690efa0c6467a804902060bdc80d808700fa32d406e934c863304045af42f782be00e402481031e7a07c60d992fc83df000466b814f24ca33d20f5c5ff0bde138c8ff85490a8e007c82f847322463f5a005c76325c9000e6e9800119ae10542968b190006040c67a40038002335c01c85f70bfe16142c384f5163213e467a8dd10092055c20194a120350006698800b1b0e07bc6ce81eb00023254076800b1b0e07bc6ce81510b0a16240e68197036206d40db8d1119ea) (ReplayFast.packedGroup 6 0x554469e83df1a4a038c13992fb24ca339a139c1ef1a061d946a085830b0e13ac96483e9190e1114040827287bf12642c38d3907be03846438583259235021efc5c51a3e0eb469181d701d21264aa88d3d1a8a34e420b82270066011c01e85890b0e0f7c6438087005603ec0818ce7029e47f41848a3f1a4d0f7e69180431a8a34e420b8d1f044e00cc2c1858707be1d5c3d38a3f1a4e226c04d8d231a8a089c2ff85830bde11d4275850f100a13448e18ce6947f08f4ac043dfaaa234f40aa814f1a4e339c11e8ff7147e0f7c4024a3f8b06161c44dc3e90f2f13ac6a044999a8a34e420b8cc70932321c0708b8d0f2e05440a98d27297234f23cbc5c51a3e0eb469181d7008635141138033007a160c2c387550ec61ddc44d8d03266e1e5c8e3489b875a348c07480470b12161c04792d90056339c07d91fd06162c946964797899611141f441219a5a347c1d68d2303ae03ec04380e5198e1a7c30086a119ce045418594c123ee34a419d87750f2e0bf4976812106aa2d5224cc499265117166a280470bfe17bc5f692b31a4e08b444d8a3f198e46cc63d803102a211d40728a411a7a54cc2128d391a4a038c6a28417007a1614299853b125201ec69a822f008a13442e24a418d261a2c28e86fa947f4acc349868b1999226e95986930d161b4c37d40578006015c6a448138b06162413094fd2abd015e000803d0d261a2c409889b147e109c02b4a3f902641624f8c85107c9226e00089951c0921462ff85ef24a120862c48587008e021c410481382ce4244369955118f600f42ff85ef102611d2410c7ef0055204e07681670b12161c6608047010e00ac0e587ef8d3e1a840d981af02291dce07386930d3e161449485150366553a2e1d0750ded015e37c81652ad2017c0e940038002000c02b80010b864b8c9b945c38002170c3b947b78d261a2c66247738b0a11ec7ff8a0a8ec31a4c34f86a10d321a2c02f80ed2161170e00082f7132a03d434f868b128613ba291c47b0aba515a11ac47b0aba36c204bc485192d015e2c2847b1ffe121469a400380ae000404b80031a6a08d42c28fff016e12b62fb85ff093512662348d40846b160c2c38d3508360f94222850f0d3e1a2c4ca8bc9190e47040d3819719ce555489b84ee800700042c185870006108c4ca80f517920f942228235192e1fbc8e04235884616147ff892926e62f2407a8995016e208425681ad0a664aaa001c0b7000217dc2ff8585102602dc2fb85ff0b06126451f85ff0bee02dc24c800100061a7c11a852302b2059c4288cd28a470004213889b0b7e2034ab28cde846b02dc2fb8601047e08d46c48d73058e0a844f840038bee17bc001815f01833fec3364003800602dc6098cd91bca160c2c38c91192e00c406084170bfe17dc05b849901ba00fc2c185ef0b0a111423a93650da6290451f87651bc2170c0a98758818302dc2fb85ff0b0a204c6ef409780ae02dc000803d0d2617dc2ff85ef0d160fb404b876101821dcc24c85232aa2226c37d866d25c62152291c0c10ee637bc20685ff07da17dc05b84990c0216143db8dc5171a2d442918d75059a0aa45984b8d8bee17bc33647b799b617fc2fb80b7093216142c487b710ae148c52047b7806237bc01f80b71b164b841158c9d171a37ac0a987590eca32843db92eb19f203ec0da90e49943160c2c384cb07d237b4222846926ca32625c6c1650bfe160c2f78587084a1b4c5c69532993b37bc11585ff0b0617bc2c38b09084a1b4ca998167171b0f9426584750f6e03b495e8cf896131a4c34586fa8ee71a7c2c185870d16108c4ca80f526e60f9422287732382065c584943509dd2c260af87730b06161c21183e5088a47040cb902694fb056407a8a7c8f6f052c82a47739792265464e40c187da030406c80db0ee62f243328c8c8183160c2c3842707ca11141f680c10eca1db49b28773132a03d45e48665191a1edc06187ef832e20823dbc299054254e464547738b06161c21383e5016e17dc2ff87728183160c2c3842707ca11141f680b70bee17fc060819723821edc3b9c499193211a43b9889b101a08fc11a8b091b160a846ba47b79792198465040c187da02dc3f78b8d018201fc584899501ea2082060c0b707da2e343f785830b0e109c1f2844526861a4c060876b0ec6028c58480f50cc23f543db81d09613160c2c3842707ca17dc2ff860109323264234889b0ee627c4584880c971b109c01e8b8c8fdf109c01e82992a721fbc6ba82a1171a362a3f7c2992a722f2433287ef005e322c1508c8c8fdf337407a82992a7200fc6b38ce11ad208a43f794351af1338607a8fd499bb03d401f82a10cca33747ea8d8299bb087c3f794351b191fbe20593988ec3160c2c38d39084626545e4937307ca321c222802f00fe036405191c10eca1d840cb876901820a643f795391a460a843328d248fdf1de43f784cb007e35142068cdd1a7a554466391d719ce33846938151045a1d62670cde71a8a10341f684d107ea13d491b4cdd881a00fc34f868b0a3a4c542778d272566347c11392fb226e339a04bc3ed00ae02dc2fb85ff0942126404b80011a820fb42c18587147e33742df84271fb6337e2c98a4299bb161452085f70bde13445a8866c812f000404b800381da000c66bc77303a533562348c91a5c60f9204bc00100ae))) (q (q (ReplayFast.packedGroup 6 0x13c0079558809f000c04b80d700a64224027405380020f442ff85ef08de4ca46f680dd1979013e029800301ae00041e8869f0d16013c4a184f0809f000c06b81d30242162404b858321ee014c001803701ae02e42c7936f009e059c03b86a10d161a4c34f86990b0a14548598cc3039a4f74569837119a22ddc501817116c1048604b8051214202e682f854880a70a6c0014051a5c232bc06e8d8a809f32a406e8d14801f000c06b90888007025c06b800107a21a4c2ff869f0c021a842c185ef0b1207440288d03001e34e406e80e3195634940238087075a027499490f70a7e348c08a846f1a3e34a41a092731a7a013c11e92991fee132c0f68d45000610846968d350a2e0c8418584ff1721013e694955d053a2d541ac89fa801f01446818101044e340c04b803701ae00041e885830b12027465582a701b6021469290f70cca347cab98b51001e01340f5841d255606fc83a829d152d003e0008d35077e35140278053006a348c26881d7001e1d1440087a107e202e41034051812e014411a8d3880a3025c028805301ae160c2c4812083a3025c028805301ae160c2c481d1057234e4090c0dd01c632ac692809d03de43dc59281208573025c0e88235a72235020e8c09700020f442c185ef0b121a2c0e88235013a32ac06d8d2521ee1994ab982b920be1e7423186670e490ae668182a70b0606fc566423583a2089e04b801f25a235020e8cd03012e035c000869f0c021a842c185891a7203740718cab1a4a021c1d6809d214243dc29f8d23022a417c68f8d290682074426581ed1a8a000c696830b06422e5a0e8d299053a55745ae409d806e16242c3879a812f025c06f822703a24aac0f582b91b1233b406f8d8d09fe00041df80d9195e349406b86930bee02740f7815f1a16072c0808197036e08d41f4409d81be03646578d2501ae00041e8869f0d1613c4667953d148e062404e8d0b20ee06bc23d90ca857307441138adc83a3089c04b80df01b2038406b800107a21a7c3458d3919f232e46c58deb075a35d415f8d9f061207440af84f119b646cc2678d5b05f62d5a0e8cdeb19f21a4c2fb869f0c021a840e881b7035e145439c82b91b890afe1d68d751bd633e434985f70d3e180435081652ad607446e281af0616145439c82b9868613f45c88385018d089e04b822701c234e406f924b1b15089e06b8943012e037c69286671a91025e1138097192e320c64386930d3e16142c382bf0a2a0ae420f83ff080631fc06d924b1919100e0268c870d2617dc30086a10b12161c0db81af0fde03240658c9306861ce401588ed018d0afe34985f70bfe1a8434c85850b0e1a2c0f584032166326424d903b00f2107c0db88531936324c64584fd0af20c2c5d742b9990e0a6e0af80d703a5089e04b8c97190e035c349869f044e50d428a42278d261a8434c85850d1640dc859409799060004349869f07da0efc1138c8101fa140c28d809705360ae463f81a7090a0fa215cc50300020efc643805100aa035c92790cb08f60fa41f781a91002324c3c382bf026e322c1848fd5191d0a6e04b850300020efc642819d07d22ae42a88ab6812f140c00083bf07da321c34985f7032e0fa404b8c7f036e08d639c8235018d089e641850300020efc64182271932037463f81ef190a040423e819d07d1089e06b82b918fe036c6468665193e31fc01c83ed00021a4c2fb85ff0d3e160c242851b093e30444b18591044e0c4c333829a8573321c0af8001077e0fb464180d70d2617dc34f81ef190a040415c83e90a3608d40e580c7036e1ce215cc1ef033a3212001c23f006e1a4c34f85850b0e0ae400193411fc2058c28a43e980a201541f481348b270efc1f744998f4a04ca1f4c7830ffa0fba1efc40d208d0b2607f92ea844f32249598c8e818301242e04057882a128c8438526800717dc2ff84952085000600082270006015c0738cd680af089c001805700021a4c369868b01ce3312001c0010006089c02b80c10592160c2c38cd50006000411380570592265465c83e9194a17dc2ff858518fe0624654849b182a3ffc23e8cb681830b244ca86d307d2329401e869f0b06161c34592e326e60f94265923f07be32cc0e68197018205640b28ca719620c1c97740c18bee17bc06042c987d20b240e9869f0d1601dc0b384ef26e50fa6aa88b530f6e0b262c1858700e627c202bc2270002160c2c3842726860f9402b84eb10a24b6a139c1012571015e000800300ae089c13986ed084e198c65786ef1962160c2c393430b7e00f42fb869f0c021a2c5af84ef1fb60f7c65982c92a7232b414f83051642164c58f43df839a06d40d895350ec23252139c0570002109c2c1858707ca089c01e85ff0bde039c13983df07d21b4c0b38475104207421f4c001044e09cc34985f70bfe126488e81b703661ce41f444998002015c1138273084e039c023803d0bee17fc03d873f02b20fa63b9849519950f7e0738047084e198c2c1858707ca4d0c2ff86010d4217bc0af81ef09d6412423a90a10476417c465828e84e7198402b422780ae000c0008cab044e198c377800100ae000c6558273198e349c11385bf0dda1d045af881307be4a9468f43df8c02160c2f781e505f60a4456c859315ad09ce2c38583044e1e5c9a1422797da35142e28d1f044e00cc69c84170932) (ReplayFast.packedGroup 6 0x18d4125867f107a00540358011042200e401e8487005a1b0c36084cd12ae26447ac92ff130100b62d083990c6a092c340867f107a00b4a3091b7110a19e4174905d121a222c48c891b086a10c42ca85ad04020bb2217c5a104960e64036870b0c360afc3a083f120be0a741a28635006e00f413a82b90c7a4a243048487085e1a02243c01500d6004410885a1090e0ba48db86c1099a183c4ab4487921a183c48c43f18c7217347cb82b10b6e490c13a8ff5090e11449c443e991a2186c1a285a100220e3c3a0923111be408c44087dd10ba2354447806900ce00e401b81d3215644f21b4c39907d10b3601e88db06d20b3400883f111ce233c47e81e90022233c4738711006e00ec448837b1c510fc61b483f111ba2344369871510de3e7c81688d287e30fc42d187651f6621bc7cf902d1261168e034806700d601b4a9082450c6a0b34382806900ce01ac0368715203e21dc6b285a3013e111c7d588928b471c544378f9f205a21dc3d782cd048a184c13881e9120d0da6166861307e20da42d085a30b920d348d145c98c3e17241a292e704aa0d7c48445c987e2168c2d0863506d20b3430990fb0d861b144968039007a4bfc49545a38d4e1aac3b245a1802223dc2a988fa86d3004485442cd87e2004416686b906d223bc48688d7071e254c2d189550c1a00444778635006e00ec8a8893b04aa0a441af82cf0922249a1b4c037007a4a242d0838f00220da22d0c6b9002200ec01e86330c1a1e5c479897f0b4217242df89812046221482e87db12551e5e01b803d251201a4033806b00da168c4b6855d135918ce01b803d251218cc4878569122918ce3558797221618ca3cbc037007a4a2401c86c30d821e5c97f895f0ad225da3cbc01700da0ff44c886758c7216da1f4c24b230d0da6478856911ed0d5e1ab8674859b0fc400882cd11e6244431a836905a6124449542cd8e5a0b342d180110d560da41f488fd21fe07a443a87c5235e23a21f4c6ab0b460fa4aa3895487d300e401b803d25124bfc1f447659222168c48c4633802200dc01e9461202a23bc319928911e10fc61f886a9002223a41c7806b002a083c01e88db056224c47d189328b9300ec01e85c88d73187430f88d6899b00f446d82b113710fc61f8891506be0c54173922f113d0fc61c586c50d520044034806700d601b42f182e711ce460c44942b780824d4a008c3f100221c1435c857d0d5a0adc84d88d111a61b141c582e711b212f49dc8529110207fc8118744856f1ae415b835b0eca07a41f886ad0afa01a4035831d099a22623b2c1e904c20fc401c803b1d2a1d0474944cd87e200443828039007600f43628315244e3a442668f3a856f0adc48e86b30e82098435c858b07e2132c008806900ce00dc01e806b00da0c74483838b0eca246c81188851aca224c3cb85bf1eb22434944899b122e1544487479787e2132c034806d0dee1bf4368853c8ecb1b3c2e6890a856f1ae430883f10d5a00443968363120e1b141c590fb134218cc48d890f0b9a190c15b89128d7300f435c88db12311ae635c8797002201a4033806b00da1d944ce855313551d9614e87648f2f00f446d879712611e6e7d989bd1f551e5e1b18011071618547d986ab10ea40943e789b92a2a1dce0ff82b08ecb00f446d89ba8d7300f446d86b88eaf1b3c2e686f487e300443ab83f08ec31d042a547578eae00f401c92ff131a26242a980108eaf00442ac8565132d1d1615888de8e6718642d046d386d6223a35cd09b11b9188624889348b8b07a471545a3807600f435e86190b450046008860b0b83269401e803925fe264c2a789b28b6b15f44e3458f8c26531a26ece8b1c46062476f443d833a3912201c34d29390e8e35184f085373b5c8ba8eb28023004414d40138d523cd2008c3a3080601a4033889d117e0724009801112ee05fc0b7843d0a921cec772440380d2019c009801103a6100c1d1817f087a13742a4443d807200dc27f440388060e8e1d187368807100c45185551119100e44f86cd00d2019c01c81d30b1e16d42a4873b073e1ccc21e893d080623022dac039007a13422c7c89f00d2019c0e98039006e004c008806d0a7a50bc0bf84dd0a7f152427fce8d28263b8226ec73b2191134679194011d19100e0b684031c3d0a6e4c184d128221374471829b06de26944a788ad0072004c0088171030a39ec3908e7c89bb260ca08829d137e24840348067007200ec0f481d31cfd13464568983139a24841b5914f10ea1f14358916e899f4a244b9443d802600440c244039dbe133c73c43f192ee154c4bd43e987d225842ac896887d315742b7898c85730ae44cb855d12c90c8635690c6859b248448b855312290afe3a094ba8573154c2b48968856f24842ac8916854f0f5c7d5429d8d72188214dc2510c524b9a113c04b008e181c2fd82cc840f081c2b6857512cd081e45e8569118507b620d949a83d705e417993b083af12340eb80d10b6a10f4048860883af03ac20e848d26060ffa0e8c2b705764a7c2da90b4824300bc01f92b481730e441c18b2a812f1c2c387837480a7137427486a480a3154c513404f84ee4412007c60f2491000e007800319ce025c01b80d70d261a2c84481d3039a250c0af955910421be43318050801f000c67380d71286000c67380d70f6d000e00180d71286)) (q (ReplayFast.packedGroup 6 0x23b61a091f90d420bcc3a84499820206640bb41918b061ad43524007823e0642002c21d23d61db405e8005000e1262474c41d091a4e1a2dec6b30b9a3e5c92185bd1f961bd4214816900791a0e341832490bb1b3c2e68f9710ba242a473c36f208a20dc11f82e501d222ca340c2010a91135640a87c10d62047c340921709a908be117940491c71c2c31c861b0c1123860b88a44818b12c406248df9f764cba42ec23f046226ba1dcc3b912b2217246ec6bb09e10ca604f817128ee0ca246cc6170f5e201c04f8fc890ff1aaca8b4679869a0e1480a88810fba1d2c38b867910fd235e01980350d5e165a060c6ab235d004600880c091ab004483c48d380222b4a468c0112add233e008953491970044ab448c18022250245fc01120191fce00887f28b3b00442ce48ad802252aa3a8c0110ea1228e0088b88913f00449ba489d8022441a44dc0111f852266008913a912f00448cd4893802242b2448c011215d212e008884a911f004485843cd80220f32446c011128921560088854911700448354853802240a221dc0110875130e00884c290a3004480d483f80223f9a410c0111fc100ae008802a80f7004403d48138e1e0602405cfd3058d099671a82651e81201631d94268fdf1a7ca4c80008fc7004434e82f305e209543a847db8d3e1a5434d868d28f11ede008842920c51ece0a681328f5b1ab47da44cf8d5a536a01bc415006d0eb626791d283a30eb40e847a98d463c323d2c61f22951e8630f94528f2f1c3c88745238e5a148a1dbc38b076d1d9621c94ec8e8b1ab4a6c473d8c1e51d2399c60f24411a0635886808b27183c91240cf81fe033a203c4070b25086e10d935e8e4b06bc92746fd82c2058c37e40bb8e0e02ea380c7032255178e35485e28da71874a1046b98c7a4df2340c2e928f918ce358916c8c431aac39e461190163c2a2f2c38b0bc9088611087a88bbf0dfc89345c9802210b411f89448b8706b489b4009834e052c07e850300124b0201bc579006d170679081ab1cb9121e1b284868b6f1b0ca4145a38d624602103c047009a125c10345a18dae16f22cac4c10b2910be2608533085d165602680490a661b4428b4207840e26dc4d4855112e9150616d90a085670acc9bc44cf9fa61734940925e819f062c97840919f6e034c06784b7012218fc9c144cd88f6148ca2b8551158510ae008842a80a7014c8c5448786be0d8c4ec40098ede1ff405f800907dd111e3ce80af050a022a21ac4c10da2328a218c0cb0c960e74874442f8d6e13ba1a7c2a505423d5a164ce671cc20a7c73742718da21adca8e426d869e092417481e90d5e184443b887510de35943d787c51f8a3eac13694df04e255041818329082608a40c4815105910f66008869d20d640f214ec023004e0612146cf2107623c5a137c41107b101b6315825701520a42035c14f026901a63f19061105e21ec2a085df0e31019e146829303ba07e202ec01100f641d411f86f6807b004407b8fcf0b8500ee30c85cf239900e6893906927a500de0a984fd034e14b4497885a805b00440248d80802f1aa486a93c0802b21dc38c4011802e0a7400a891d0e060044473802d124200f446d873f0b9a246402e891b0d4e187430f86590c622434468824505a60d8c137901f088e3d9a00bc29d002a005c00888e7005a248439f805d0c3e556c46882d31ee9005e016801512420044473829d007600f42df801712321cfc02e861f2ab6234416994e6802f00ec01e8732802b0a740168011007a236c00a89cd120226ec39f86af00ba187c4708f4f03d20d6c3d687c5235e24d200ac03d005a00dc00a860b1306005c4ad928912e626cc2a889a4802f00b4035806900ce01b401e88db20fa1aac4d994db1349005601e803925fe1adc46d802d002201a40338015002e01ac036820f063a0ac4200842f086224dc780907c886301ac14e873f0d9a0174485861f0b7e01ac0088015041e00f446d8431107e133444b8930886301ac0088015041e234c44b8744885f01ac0088015041e0ac401e88db053a00b401d890311fa23a447f873f1e66017430f88ce87e31ecc7d743e99ec238bc1348f3885db1c943148370859b092c84a429d8c160a7215fc6af22850a763a0802d053a17044c1429d805a26940168037007a0a744ad84cf005a15444d9429d897a00b44d9829d137e1ab430783d708660afc2df90c70af2488a15fc02d136610cc14e89bf0d66153c4c986d10aa225cc1eb860f097a1ab437a851d09a6206430d863d100e48b215cc1891dd5084617491b6805b0b342d0838f005a091431a82d3042227a4442900305560ae444487ed0e02080215cc1ff05622714101893484230b3436289350d821b1401682610022186c3a09231126500b601682cd040223849f3861f00ba4b9c3318667042209544a5421184020b3448e85a104960e6431a82cd05d20d1c24991b70fc21afc3609003200a2712100c61b0d664bca016c5a10c6a0b341a2802d11c2187c100824b1fa224d2100c5a1068a18d416680370076252c12a8291123a0b3c310402d87d20dbc30d870b068a168403682bf0e820fc40168bdf121208042df8897124908062d087410c3618d47a582cf09222492016c06d0e16186c1f482bf0e820fc414e8345006e00ec01e842f0522548c2df802d25120ae2016c5a10732) (ReplayFast.packedGroup 6 0xda459e47658e1a14cc62645f187361c2c69d8d430a96180c2f889970a92137c2398d4b0e1a17e438784f50ab2153c49b8d6d12b231ac24d8359010e24d469541bd873634ec6a189970e16152426f8d330a96180c2f884731a961c342fc870f0d1226740de84f50ab2153c6b6857312b231ac24a849b0eca0d6404389911a561bb492b8fdf1a8e31942c88d20837b26741cd8d3b1a86265c385854909be34cc2a5844509961c3430185f90e1e06f42a9855120ee34dc2848d6d12b2126c0b8930d1a0906f61cd8d3b132e1c3430185f9037a313428484951a6e11f460f41bd873634ec6a189970e16152426f8d330a961114265870d0c0617e4387855d20ee34dc2848d6d0ae62f5c24d903b037a2cf41cc8d2e933b0e6c69d89970e1a180c2fc8937133a298c527855d0a12125451d499d8e1a0e6c49b8d3b132e180c2fc85530aa22914a938a58926f15642a78a62926b02b44d04925888a4cda470c9371269208642d917b23ad0e6e97188e1133a24944d2839b0e1a1a6c30185f90be21a2433685cd0bb215cc4888495018a24a488d8820934b1a4430185f90d12198c37d8855008e126c6b6492591c21c3430185f9124a24421cdc8e107361c3430185f90af224444d58167134926ae38585491bf12696a8c853c933b0e6c470870d0c0617e42bc89111bfe249624d816701ce074a470c39b0e1626744708e070a96152422284cb09ea15e46ff850909be37a46ee847d20ed23864708ffb0e162494470869b0d22544c1cd86030bf217c434489a5134219b428885cd11823ffc1ff912313561c2c2a285791bf126ae2a59070934b17e42f8866d0d361a4421684210a2126862fc85f10dda19b24cec6910d3614542fc85f1133a1bb4925866c933b1a6c34885151c0e250c30185f10e1615242a584df2245249630185f90936039c0e988e18d361a440ac81670a290fee2aa94e487371a6c348892511c2011c0d9839b133a35b21cdc92511c206bc68b81b3036e371c386860320760e6c1fd837f177605c451143fb873633ec386869b0e1e2e644ac830b060e0fec6bb911f1b410e6e387855313422e4c1cd8b2693430e5c1cc8b1a91c3249430185f90e1e126c4d081ad036a345c6e389a511c2154c5cf839717952386386870f183e23845e749a5924a26840da8dc70e1a1c3c2a8855d17c20dfc5dd49a18d361a4430185f9093635b4a89899d8a36145420f899d0aa215743868bbb0e1e2f842fc85f106fe37cc6e386ed074a19b416e888c933b1c3c385899d0dfe154c5cf86e917952676492870d0e1e307c5e7899d11c2345a4cec70d17461c3c5e781b106fe371a492c70d0d361a4430185f9124a268428a8cfb02ce4bf424d8cbb122a069c4ce49a182b205040858d1725fa1c3430185f9093632ec48a81a1133b133455742f99a06349c66386011a520d0417c818b13fa263482f8402933717bc2ff8472932f15e469f499588fe4c249008406932706f489b499182ba22fa3d4c2f30f5126368ca89fd069227624c4c18b031a384a21ece1b1d05067e14d819f03363912002c2a100090fa61f481a108790fa672381a71d510026204847d0011099e0f1889284cb0fa4133826485730ae471749838aa6293a1eec3dd005526064fa89f70a9e27ca2cec6b50b3925fe35891628fe71cfc3f945bd8d9e16f24bdc6ab205d25de0b280f508550f6635083d886af09241ab46458c8a45124bac6152a112126424902c8a63130429884f091ab011c46a427984f207740fa48eb82021054475497382a60554740496d84ea0a0c15d459b81e2108c99c41df8b36077c35284c1084d16de0b3853c868f0ba41a386ab0b6d0ee61c08347077125a63658a2287270e4c511496597d22a8a4b1c72d12b624ee49d8af892c329442b28a5a92bf2cfc2b28b4292b7256c2a9855915e5256e57e854f15ed253e174894e92b32f6c2a78be092af0624742417381d201ea0b6c16d13aa51fc550416d82da49fc514416d82da05cc52d4573924a15cc5658c550ace318a4aac59b243d254e92681c70382039c03d494f85ce2e5226ac2e9097a05c495384d4929749cc90e494582b652f24a0c1130d4a43f40c247298e5224f685385469277159457a41eda5fe07b421a4937926e154c2ac8b76926f2df42b28b78926b2e1c499cb810a9e2dea498c6ad0d622e2a2b9c9310ae62af2498c56d28b124be2b28569147124b670e8f19031e3a12134c2690b22242a495c6d12989249e2d4926a924b24942b0855b0aaa3132492c9251586153c55d49258ab2154c55b49218da2513437a491d923a51245f2491d96520e641cb8b1c8b970c4c7e5430d8d8a0c322dcc6cf0b9616e248dc55f0ab6305a48cc917155e2b2c2ab8aba922f4a3c2b0855d0ab22aa2488cdbd12210bd6013802905e9245629185530ac22aaa489d31f2642061203cc07900ea14f2488cbe7181a318a15ec2bd1f6e1822487c35d092124361a8821092172bfc3058b070aa62bea484c6a928e113b635284ed07a20002483d2112369240e037831c92030bcc0bc833c91ff12f421983d7228223f442185791012112a47ec3d7218a4502374c38b0d8a0d3417585e58bca4ea443786e88413003410448fb8ab2159463048f7870a40547d89166884f109c1e383e691e703c413c88f181164d72477c02f01be411a475c14f11d5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x318a640cc270fd318f43f4866a979f1d0435986d1068a29ac26a8b8696030dd43a08be30a661b443598537068a2c042a38c77148a307c5e784d516e12c065f187410c361b442a38c83160232042a889a91702298c5a486330b97047c35885cb1a0d320630d863f228a3016228866e96033e5c2a889a918d22bf45dd862f06fe42743f09003160232045a44bd18aa62f423f2c7e517fe513c63247e5980a1f948a74bef97de0f5c61047e98dda1fa44604c77906e1bb46474c05897a31dc60286ad08660f5c30790ee991f1874a324c8d8aa231aa645c0c50be61fa2397c72f139e2302644cc010c260ad443a881709a60f441eb88db18d932162a88bba990715445f04c818c7e2502319c7410c36173c46084b5015618cc851495d809206fa3e4c11f0f922fb24a0d4a90cde12d4460485f87a21e6a397c5cf0bb216fc460907d253a2572319c4790bfa4c1414845ed85ce18ca136c87704da1cba1a7c1c503864ef42838b7712810b66023834e847f025c4d983748047011c074904f219a382c11f89ab00460b64a4383ff06e61ea442f44758bf617b423a847909be152263fc70b0da214dc359811300ba00640c24c7b8da214dc01e4b338342394a597cb33165d0ae615c8e9898eb395475a81991db52e4e29986d10a922e4c3918472982b3a3c7138ee5182a3af2623c8132785305642d9097266d304e68281a31a5d2c8e58d855316452a3e547855d15390fee5fe83fa93a327445228561147930466088a3d0ad6296a608c5550abe28ea5fecbfd14d615b452d4bfd8aaa158453144cd899a233ea2b8915155d1f8e35087e28d3b06dc46744db8d1e1a721e3c4db078d246e2b0891a818b18f406245bd8c3616f25f6c35d22e118960a5862491c716144714be78c7a50ca4ebc23903e900f6214803c8c6f01dca8d40bb8c6e02ea1b5c36b245d274e355951e8f6b0e1c3da489f8e1e227a1fdc9d313ae154c4ea438da8ae24541fd40b9871a02e25ebc70b179314dca5e4b978e321aa4a344b93a792143c263851a8c47188c2418b5091bf38fc7538e751d9e237c42d4b919eca3b0c1838f5c97173ff41484af58e160dbc57a818497131c3c89f4b778e1e0ccc46886a496672ccc2ae855316592cce5a4855116652d865b08b77148a154c51d4b778aa215745314b6194d628f42b48a5a8933021424c4b5f860e0c1475f495b8d6e1bda303c60703c6214a34ec69d0d422732497c96312b62c0a2b7cb5f125e28ec2b78a4e96bf2964531856314892d7662391a92a6231b25add1b925d24ca4850843908812d5e2c385850bfe17dca664b5598022ff42b28bf885b30b6416b807a96a72d4c49bca6b126e29625a9c961126e260a554ce8d15523c6a570cae127892d467218e110312392259fcee1033a3ae2592cb251f352cc637987f0965703740718e6891df10344774b29857a21b2176c2ed06e9005e2198016964f059c8334b25890a39ca58fd20b037d276676e89d91d112c760b18f14960f06449e44aff81c2038c06e8e0e95f70bc40154af5a0be044a4eed3e513ba0d8c5164ae18c5609ec3044add8312062c71a4ad98c560a4a56ac62b04a60a421b0d19506c22b52566cf6b159a036c7394ad78d664552569ce5b1dc6066475d47f18fe23c3a566cacd1ed52ade077805c89d313a44e649358d2e04523cfc28127990d3e074805c85930d3c1648ab71ec5188e7528e3b03123bda2cfd1cb10e605fc4298934834b3ae40d28e5884f3188c2cf879f04f2115a566cecd1efe3d6c7398005829a0012506c34b06ca0d84570446f8bde17fc23743dd890e27ac1ad8a0c879f10ec1ee83ce95773ddc1d88f5e956f0aa47a34aa983163b8217cc6a105f12a5e03280610a7900161848004951b3c2c78d83b31e2529060b191c88a4b10949e343c7884a0f1c29249898506429221ec43d1312386473c423f847e05ca51fcf1b1c4a0634770419b9d723c7c0cd8ee0869f0d3c1644a299fba50741ba42958bde180414a49fb82260cbca39428584ee0a1430449f5811204140c240afa6d602ba4f9c5ed28dd27c674693d91c4927660c48e20939b058c86b49c781124c6a4e2c57d0afe31d24dfc3b7151a0e1454e428985124d82261c5f328110f3e01584c3079d26ee0ae932a937300c401a802f1c2926be93391d5135d24d6047849a8fdf1a2c3f74401860e0c2c7a6429b892e10fc200419f8536067c72381a51d511d963b2893493670cac352476581c61d924d7c5890d49098e131890a935b16a45ad49ab809608c403d4173808e05ca4d2c04b00f526764ce80e101ba38324cece2101b2395a4cbcee51cba066475e4991808e039403d49359e12393473247f19e3a0ecc78b476581b6395a38dc45f23e5106e026841b00f5189607e8136879740fc1fe83cb09e517c60a9814b1d6d0f7e02283de87b70f0c015439b8c3a52ba0dec6250d6a3ef2092c70b0e1e180c386839b1a76265c6a185490a96132c27184df088a3324699840f037a33a40a580fd0be21d942a9855510b61dfc3bb87f1024604941ed853306a61abc6b6857312b2316c81d817105d218345a0824b0e351d962f8839b1a76350c4cb870b0a92138c66481bd19d203f40a584df1a66103c2a5844509961c34301870f0eca158442d877f0eee1fc4091812507b614cc6b6857318962f5c81d836b0c1a) (ReplayFast.packedGroup 6 0xb840e381730092237a011c5330a92149408f85370a6a2c9c266837b0046071c2d0c04927ad163e17983310ea115ee3879385209a0cc444845458e1e2f22294c70f2889149615f8523823e14dc29a924b06f60b840e381730092172a282d24b086f1524798434f8e1e0d3a15fc60b057d0ea645e855111850afe21b811f057e2f8c92585370da214d435987410a66462c27a81810752151c5eb84450aa60b644cb88c300ba2adc06b8c1487530afc21b8181023e492c29b86d10a6a1acc3a08bd707522fa477243a985b224fc551805d033e0b7c1d444378a6a14dc08f8371038e012415f87410d660b8c92586d105b231fc0df42bf823e14dc2998535068a0afc21b8523038e141416ec2dd05be01ea291c55312f114162828bd10aa62bac4ba8b348a0b2bbc5ea8b390c6a4e3c5d444378a6a14dc08f82bf068a0ddc17082db05c6071c45f86750702453c2a9886f11f2267c7cf85a08703154c4d14373838e0dda15fc11f0a6e14d41b982db038e24fc48289cf12460e0431041c785c20b8c03d411f8c16047c29b85330a6a071c15f843686d7158461842bf8a6a14cc29b811f038e0afc5f1854718ee2454a2b42bf8a6a14cc29b811f038e0afc1b58c61157a0e4426a886f1f3e15d48118c191dea317a26ac345229d0dae1a285611582453c4378f9f0a462aac77a82cd957e4fb481142bf8a6a14cc29b811f038e0d142a9856d097a14745648569155a1aa48a78c7710ea2a9440b84d307a20f5c46d8ac4838f0dac1a281c70a3a0afc5618c6b18c6453c43c874f0af6157c2508c1f0c7a31dc9b38545059a2ffa15fc51d097a0afc6398acb0d5215ac6138c7719110afe2aa84bd0a3a2b44354914f10ea205c2698551057d10de2998437186215b455944378a66154c2b08ab086d72ad461e85551869071e30d8741038e10dc1b589b7190110de4d487e9183d0dae0e38be30a8e31dc2aa8aae859b236c63283d7253a3c8c2df943501ce4e8215fc3d1155e236c63b8acf099e2a9a0e3c47b28ae15442af8ac2823f0b3429b8533023e071c15f8be30a8e31dc1b584d518110dae30d87411f2e2f8c2a3836f0e0a15744be82ad18622e9c5768c39128210dc31f87b5166d0afe2998345057e0dac61d82ad18122e9c77a9011230a14a21b5c5330aa630cc6038ba51dea404463b852517e2163c44042bf8a6615744a641d78d562dca0e3c11f0e0a0b3429b85330da20d140e3861b17c61d041b785471f2e3e8463b81d7057e308c5d08c1918422dbc573857f0d8212f43568672857f154c51d8967173e2db457289410d8a0c5431f945f165d075e30d87411f4215742b489991766296c5be8af918ba25045f6863f0f8e075c5a141c7823e0b341a2851d057e071c1b585050d521c5c43a886f102e3e7c2f684d30cfa12f44f48c1920222d0a2f6c3d111b62fbc77a9011173614a61c5902d20462d2a282c705177e309463086c507163bd480884bd18de2d342bf82030a522e121b5c2cd023e0afc1a28505229e21d443787cf1f3e154c1b58ef5202214945db8b230b430e3c8114525871640b48118b4486d70dac5cf82b103fe54545b645058dfe3bd480885531772319c5a3838b2046080c44187cf2a2a2dfa0e3c34518ee071c1b58c231742309431686c107161ee21b5c3450dfe453c4378f9f0aa6306ca888b9e857f047c2ae856914b631845be836b1765047e16685370a661b441a2811f130e30f461a8bab0e0e1414621861b17c61d041b785471f422dd45788c77128230fc1738315181618fc15f8437167634043e345058a662eac1a2855118163bd48088c7718822cec5fa86c9070e080c8ad88750f9e42645ba411f859a14cc3688345023e141430d8be30e820dbc2a38f971f4231dc49889c51852307c5d18ae916e216846154505823e0b3477f850518c6309c5e084bd1dea40446388b4f0afe1b241c382030a522e1a282c11f059a14dc2998535068a14742a4837b0c3e17b431e8c771fda149446d86330dda141433646338c7a322c397866a8bdb30b45228ba316e20dae173831506d51416250938d0fc9047e16685370a661b441a2811f0c362f8c3a0836f0a8e3e5c7d089c5126214146318bc1170e2c0c6388c6d0b431c1c25e86c90ce514162a889a917762bf45c08c6514c6250418a85ed0c7e1f1c5a481d78f5e3d3a08fc51d023e31cc6318a6b17821aa425e87c9170d047e1a281d7190a15446358b8118ca298c08f82e7062a18344e941c78c3a1b4433a86390b423e5c0e385050dca2dda2e5c1c5065e06fa0ebc03b03ca3234354914f0aa221d45dd94f31701071e30e870f0da20ac433a86390b9a16847cb85090a0a19b445686e50d4a12d40eb832b038d0b361ba8be30a662c0416685cb186215a46048c770a8d172e5f185330aba151c63b84d58aa6301a166cb0106ea1d045f185330da21acc29b83450fba0b342a38c77147a30645e684d516dd0b3630d87411f2e2f8c3688547110e15a452d899918be250431f8b43059a18cc2e58b7c859b0d1457c82d3059a2eca4a0c7410c362502443c56917b91f7658083750c361d047cb8be30a660d1428e855d0a8e31dc5e583850aa6306c8118881110e1f743a7857b094219bc31f8b2d1da62e7a5e5c55317952c061ba8be30a662c0461e8c350a8e154463b8c0a96030dd45808be5179e)) (q (ReplayFast.packedGroup 6 0x1b6c37283790dc331dc48843798a9247146a189f112220d3c6a0863d065e0de430f93f08a9b0e94a2d452381122bd49b744f380f224fa25ac54d1e61007646f853b0d6e007425a870b0e82186c4888d490c7a322c33588c10dbe011c58f44b5896a237c4888c77243112d65a988df003a1b6c4888c770a9635041468d4309d10a362a5863d09fe4ca404686210c3e12c46a193d0803b2d4c29c853b11be00743a0820120da0a342ec8911191623041e5c913065e4ef2146c61b04021d04338866b0c7a18fc29181f313760e940e241f39376172a00ec01d096a0bbc14681f307960f3a146c4b5003a0a3225ac01d11be187c37087ef0fe21bcca91829301121adc338948b2502178c25a845f09564e2c447925509e5223e29c853b117a483444747ef8c3e2cc4338952327220a4a370d255003a1b8435b88df0fde187c30288f90dbe1bcc488834f0c7a27ea47cd48b2a46135448846e18a960f2e41b8910803b237c376801d05de0dec1e591bb0dc20f3e9d688f91c650f2e0f989f121424eb4459891083e710b4488401d8db614ec37686b70a72237c4b0896712d61c3c0bc817b003a2734063928b11a1007630f825505264e6c35b8905191e485405583cb003a01ec0f983ce920b178c994890492d749544f887ef0112271c0c284f302264d3c4d049678dda1b842a549618db61bc435b837511be0cbc9de8b7709b20d3a370cc8f1221180e3a88910851b1adc46f8377051a1364798428d865e4ef40bc8b770dc24c2c488828d2022180c327494d98ee4ca2447c07b117e047c447494189c63e4a49fcfc70a7a22fca6449238afe218c9f586c118a91f2635187c8920b188448848dfa71a237a47ccb55013e24ba002c0db0009237e925894301ce188430589108c072e447b2838f1781126e2fc8603093522f634686950ded22761d88f769123318c0b88be4911f263c4b589b691173b540ce8eb08d231a4476b81a91d51221e72881a11da91fa62f88e8a8fcb1a2c34f8d5500011f7600083d113351f2644e834285f73c4c74682fb1df913b634586a10d3e13b23dcc22904563de237fc6ff1e591e7621193c68cbf3edc32f865526f51d3e34a868d0cca1bd2310c74f0c424e822f9c5f30bf619b23a7c63d09364e842e6829a88ef40fc7f98476817302e44df473593e64e5a397c5f50bfa19b237fc5791e511a460ce81a31d65126624c923d262519f618387b28c9f257c5a7463392c229aa310c421092d15c66178c3d0aca30c2223c91718aa2b2c2b88c26834b069478f428581ee111c142910508c9184634486910df517b637186d90d49178e07891c48b431b0c3628bae8af728344ee45759e5615e4793456d896a12cc03d456b80ee46f22a2c22b208d14a69d789108a4b49b45f2452381d6529a103c651040d135630f902a811b4284059879d011a126a216c54b0826428445944138a92152c26f9288879b214c06240a981520f3a1d4c4650cdd06267508ef3031238da1cfcc01013e2c0a1a7c6111e250ab632893ca812303ac04842078cb618220c3cee10342396208fc63d093d02ee78580df1c49017621684290ce1008e08f802300ba02ec390805f2509017602e811f97c602ea02ec0bb0a6a14cc01193730bee17fc2f7868b0a6e1b44390854700ba250205dc0230d3e1b44a8981830046081c0c180230002180435085370a6a13d40cb811f0dda1bc47008da3030e104c11688d10686346c05d81b51a81047e0c18023023e492c6a0411f8bee17bc08f866e8177000401a800319fe010405d405da4a60172103c1cd1a81061e2fb85ef06e619b408fd38d1a8102ee0a6810121a1008e01185330da2061c05d86b3023e2f8c2a3857b0c16515a08fc11f0176061c92586d10d6614dc29a874105b2081a05dc1870046047c16785370a661b4429a834f075230c44be82ad1566071c57683c7187a1cfc39a87f3073e41ec1be8c37166e30242be824501750f1e2b68c308753008c1a783a9118a2664305856d136d0ea608f85350a6e071c3058023069e14cc1a2851d07520f1c55e8c6115f21aa430a8f3718be3bd42ba8c18878f14742998023069e0ea408f81870e1e12f41e386a909aa21d440b84d307a2236ca2b856d158a0f5c35c8aa4878f008c1a7851d0a663d0c1d4c3451596318c639856b160612f43548c2721a621d440b84d307a2236c63683d7180215241cd434f8a46061a16fc6c507160b9c2f141878046047c29b853505be2c9c0c381c706e10b7e08f85370a6a492c1b882e105c6071c0b99321263e01240c281be830f01240238019003623140c383e8857f011c026849680470afc299802317c6151c08f85370da214d43a086b305b2492c30d836f0e1e081c16f94c1239621cc5c48c47079a4e9c63d809508e6193c1e342df857e008c35986d1023e492c29b85350e820b6410385450a662f8c2a3857b07d20ea436882bf00461acc2998be30a8e49c408f924b0a6e14d43a082d9040e151402e82df069e1a8c44883ab06850d3e29b80230e8214d435986d1023e2adc63d82d917c6186c15f85330e1e462c4478fa111162e4a103c70f0b960d3c28389b28047182c292811f0a6e14d40118667040e071c1bd4023823e0afc29280230a66152429b8535164e14a41bd82e1038e05cc2d045298a521e7c23d8533231614dc29a84f506f6) (ReplayFast.packedGroup 6 0x2d3c12c81eb073a53ec30143a9980205ac63184bf22c24f4a187c0070ba202c60498007061e152c6398b0306da30041bd80b1160631cc5c3837b29ee503c43b8b4f0f5e4f7a187c09318aa001c600801d18c612fc2a58c730c3e184c4db8b8729ee21d443789110f9e209c3f193d302d650745e0837d0d960c541738701061e13f46fa439f91a60e74a6a822711590c4e48882bfa8c6239a049c00701260afc2e889110a5222cc5f3863d0a8642849d992890b7224a215fc093000e0c4c15f861b073a234ca1e822703d60964387891111c240442188751059e08341cf8565175e0d64628439f9766317c1acc62d121d0afe30d896316aa193c9ef87ab0d661d047cf885d057e27a2189c0070ba2024e003809306f60d64189832591a607ac1ce94d524b6089c21d431386b2024c003893b0626314c5c28b4d0d860ea434243138c3a24ec387839f04ba2444189832486b3024c003837b2882152c1ac83cf281d0ea618a8bbe8127024c30f800704aa1c3c1d4839f16090ea630f82550e1e234c0f5839d0c7e0b6c98c9073292e3eb41ec843b283a076c0d782910752119423685f30dde0d3a1cfc91111c2193c7f586ab057e460a049c00701260d661ac89488127187c12a870f11a60e7416d9319276a41cca4b809326520f1414888db1ff90d66470864f0d5616848c1432596f2314c30e85291166152485081d72512217c62741d787c2075a189c61d11f624442b288e1116612ac9d78439214211cc2a483d107c21e6c62e42e38c7e3eb41ec41d78d7a4eda01cc0dd27264692009cf8f09fa3b22003c01d002600e40038bd917ca2f4c359874109761b0c3828b630eae2f7c2bf86b1172a253c8908bec800f00e4009801d03ae315461e919d11221acc3a0875718e22e1c35882e906961c244918791000d075e01c8013003a1acc5f187410402151c3ab8345070a075c6178c4518a251ec2b4817127f6303c42390450b7e21641f68be683af1acc3a08757057e08041a28565186251ec1c2870916fa075c209403980721492105c4bf291d00e61a580130d761d048368013003a1d043ab820b18aa2f04600889118c60dfc01c420b802608043a0861b0e160dc4105905f0c7e4a0416d82512632175c337886b096e543ca48825b875a130a105c2bf12be084447041d785d61ac45f68fcd0f8105ce34984ec80271494582835903ae3154009837d041605cc61e420b80260df40eb835917820bac105886f1f8a2244192401383ae31545e0825b002630f212dc1d717820d64105887710de3f147698b4f0c7e096c30c803b11b648540f283d11802236458182db06ea4efa12dcbc1041621d462a86cb05d61c24636857d0d4e0b8c431420b8e2a31b490a915b1801075e0eb820b057e0df41ac839e83af082c1be8359062616840eb825a8627082c00e85a106fa0d6435b82b10b9a1b3c0ff86fb06260f2c209cbaf0aca2eca1e5c2eb0cf60c32105c20b0b420d6493b839f8796096e9a294430ba5082e1ac820b03ae4d1412d420b873e0d6400e820a84b72ebc1a38b588417161431f82b10b9a1b3c35b820b0df60c7493b837500de05940b08dad125a096ca87921526490f2e3558b830c5a19e21cfc3590b4224741cf82e905d62d621cfd1b70ba61aac58841d78d52075a1bcc6cf0d6a486a01cc4bf00710dce13a8f9885df0964a4242e58db63cc2171c4bf18c50b6631f82db273d0afe36186c118a109d627f8721087907ce1b7918882e7247c5e040b1873e4eb47194079a02210c402582dc803b182c5a9801d11be02c40b98a971f8e01e40f9874104022f8c30d854704ea0b9431f8fbf02ba14f43db929084eb1c2c82f8275053b4e1448841f382e601e47e380b1003a237c5f1854703e60b94a31891083e72f8c2a382012982186c3a0870b05b6174482f827504fa0a749c2803b279207cc2148479252107ce7e3853d02ba15320b9c0b1003a237c29d85390e8208045f1861b20da1e7c26f84e311b607cc727891116aa2d7431e82bf125e027c16c86df0cd203dc171817300f50b8e11b85c511c10b66359870b05b22c7a15fc2e1038e05ce0b9895c83e702c45f184d90e8214e429d86b3003a237c48881f30d26031c945803d16ad07ce31e820105c6186c3a0870b057e1a5c36f866901ee26ac177891302e607ca177c063046e0dc40bc83350c0e182215fc2010d662e241b840b1803a237c28e82ef016215242b88911160a51ec1b282bf27c613fc5aa81170c262e5a15fc079057e05740b181c1037e2aa41409192857f01e47e388bf09e62f9c99440b185de007446f853b0a7224440588f310a960de421640b18c7a14e429d86db0cce2d5c15f81c7085a4ebc0588a3f09fe0dcc38784e885df237c177843705de007446f853b0a72244425a841327c62c141b28b551f260b8ca6e892e85c70b8417183cb038d12d69ca80ef238a0de682681c685df147417785490ae22444582947b0d5246d443a881709a60f4446d839b16ba0f5c5aa42ef803a199c29d853912220afc0e382ef272a0dec21693e3079d0a3676b89571c39017641a81be803b237c00e8379051a017429e815d037e2d4c146805d0a7a058c25a84ff129a2442146c633122231dc3a08549122235048c5828c86f3007446f837917c612d6370854686f318cc1bc86e109690de65208fc70de2))) (q (q (ReplayFast.packedGroup 6 0x12436883790a221a3426383cb241e0c748f6930107cd0f2e1e5842686f3143c7d2841b1ffe4c041bc45298d0e1a3428a44f789064692002ceab1c923ba40028ee689a33d8c7378f7d1d9600147ab42fb80f210bc27a82fb0dde3cbc7958e8d1e4a3c144938f2285f7396478284d105f60a8458744e996422c6c58684e9162d0c7609e831c807f01e427a803e895f15d401fc4af0eca3c4c7468f271e163cac72c82290062105401f44ef964a11f42418e70898717c43f4814f1ced00fe01f9352895f25cc25743db898618ac0368ad507b611ca276c893113624d401544d9a206191406844af895e3c4225ad1ed107d12be0a88e8a84fb474c800900e83a309f40e881e28947105425190871129124e8f88897027e061221fc6d11c7247b410644318a6e14d403d442d890e2b7a209d0e3102221a21f8c2a51cbd0f965c38b6f0ad22df210bc385042d0ee6129889281630d74058436180e20852194c4c1292650c2193d26524e61452189c4150eb504ee097812d231604ea133d11f04ce1b72187d1f1030a36dc00d81130dca225a151c34b06c10a6e97f8fff086908362898e390a2a108490740798c1601e2105cf451cc5013e077804f08d9075e2298ae0832b13bc22a84f083130ec40c4419380e2240a033c62b00cd027e27b9416811b1bc4427857480f3001c04f893300f2027c0ca8c5b226221e43c9886f1f8a31341ae808d06ea2f6c0b891110926064c1248b4101362fcc57b408d813e01e40038c0d032a316c89888771aca023405581d70a9214a2046c09f00f2001c606819506ba152c5fd820b06f62bdc04693fe8417027c0ca8079000e303462d913110f61fb49da8b41085a2ec20cac079000e027c1ae8195181a153c635913110ee21d443d8d65102e1fb42d18c3503ae15349da820a83af02ac0eb892e841750547e08bba832b01e4003809f06ba031c1ba8c0d0a9e2564635913110de3f142498b490c96032ca31854b1b720fc430f931905b62fcc8ed88f30c41027e04f88e081630d2c1b28b66813f01e4003835d01620dec0ca854b1e3645fc71985530ab2027a0cac0b100f2001c2ac892f096a2442058c079000e02c438785530ab22444625913110de3e7c30f820d082502c603c80070aa615649368c4b0dd22eb203cc00711c20654058820b018e186c5f183670e82174462c8af7189a1c1c151854317f610cc1f28b41287a30340659011086212bc21f925f00f20a6c01d853b0cca1d3c37e830e85472f8c3a082010626151a135c2d3048a096e364825a844f017c64a40b18416174405887410c3606541138c0d0c7a4e742a7892f169213cc1698e27054638ba12dc63109b1089e0ca820b016217441b3835d018e186c38581eb073a0964a1e822709da3034218875124be53ec01d816b138a096c2a78afd04d61ec40e7425b97fe2b8c5ce8c030e0e12fc3578672816302c4105c1950a7a0ca45bd8b6917022dac1a5820b02e220c4830832704b62c4a194c195077214f41948af717b631340b88bfb08660ba41ae820106ce1d0412d8c59168220943078c570aa2140431e8c168773065429e861b06ce1d0412d83b88a0300ec13e932c8773256438482e9181a18f42a78c6916921b1c318849307721f843ef82cf20ba4cb43358c650b7e16d428085aa8a7b06541008371015e30321acc63f228a0b6c29e419591c2186c385835d0ac6154c2ac8911041a2cf41c783670ba231240ca8962841b262c46981eb04b240442188751059e08345d683591891158e2b185530ab2096c9368b3d121a0d9c3608c4884b718fc30d820106ce1d041b8928105b6096c2eb95050cdd158e0588539015e244229ec61b17c61d04602453986e2080204fcaf3013e2fda1b3c7410c7216f2194c36717f62f6c62682e904920ca225ac5290aa6152462581d7137a44c20ebc08d03ae4a2485e83d11f562d72093c4ab209a18f412a902111a21f7414091a6815f18f421c870b0e82080482f8989106d02ae30e84ab209a18f421c870f0ba20954810800111a21f741e8853911da02ac14080af0a92214463b8c8f0fca049c46042af8c320aba12dd05f0c7a1c2c3a085af2a1e032c22082db04b652321f8cbe118d62bf45ff8249096a14f41f8454d896a21dc3d7854f04d72bf45ff84f30a7a3ebc1358245059e40445a4453d83ca07a401d8c6489e713cc57e4539819248ca059c0b3295a02d2292c4ff065e3c7a1f2c6170afe091431883e4811b18f485088b3011913ce04f8bfe89db1b1c3658bc489d3541ca7b44d984060e1c17383150fa112ee35b86fa882731342098b3c896b3ecca7b8ae2885b0e1c7e04413a05a2eb21f6c35d171d0f9691493de879f38fc7c9818f1d4d0f2e2ea9048878b1a54278415b82b6482a10bc38f042d0ea6a77838500d2219c8038092861f41b41f288dc853b0b6c839949726324ca47e984c283af4a244948be6800f182c00340938d064fe200ec6970df1001e319800701260074058c74106260802049c09318e602c45818615003a031c62a80070e1e2e1c63190eb0ac6309c9c2825d1782187443a8c5518c612fc6398b870e061b2c17385b50a5231b40eb85488163007400382550126031c387829c803b02c43a080931802318c2198707003a001c62a80b1061e2c0c1d486170c36031c4db870f0d661d5c6388bc10f6a) (ReplayFast.packedGroup 6 0x5e40bd8fed0a22227c28a83c908e204f422183f7038d034608a8079000a013c068874101de47149ca82e10502199c2188047009a4134277906f12e103463a080790c160014027813b022a199c2ba80ef238a4e54140827f04ee198ca208f130c222c2474e9525270a0f92027c005009e03cc03c80d1027a074a068c079000a013c9258663012f14a4832404f80f2013c04b80ab827613fa04bc04f000a182c093926515520a043a0837a809f01e4002804f01e649d411392e300f604f42b1404f825a00143318079009e09d404b408b837e144c4b690b4809f00143058079024e012409e804f038603448509329038e0fdc5f3404f800a04b432e86630ca601e4045870f009e02ac17c404f81de013a045c12d000a197433186530c1601e41d282db06e2497417c80970e16022a093cfbf0382049c0df406780ce0c9a096c13b00f1049e06890a12652049c1d2411580f200143318741012d03e635b923e81a3150482140ab8e42025e0c186d1012d013e02793d0812f12ec2a440058e82001201fc12f025a01bc9a34025827627c2002c005012e06c40558375035e00fc19a837b0c3e0a4413e9073035a05ac0128079032e213c16484d10da2008c1588515087e12e4a1284e908022d7c76240ab807e02ac0028097296a06c4012884f15765432055c0b1085a027612a9466812f001401f802500f204ec4f88c79277a0dd4468817b02f20cd41bd861f052209842928333012e3c2c0cb80bb0046027423d8ef50ea23f4c0ea8f05053e087416a87bd0f761e8c3b4820501860c2c72c81b91d7102769de834f10221b7409e8893087e076c158403f800a01e401f81af035a4cf4459884f23be1b4410685150b9a483a01fc079004a001409d803f0e1e1b44217809d0de21bbc37391ed03264dbc8e2861f0156034463c8287277a00ec4688b77098e0f9c15681d70cd903460c9936f04aa47148f6808926460c9420991d3027a0ac471c409d804a001404e8c79069d02760128a8c807f0014044802500f202c49fb813f06ea36e4368830e800b084c07c802500f204ec01f884f0312213c9719275044e009403c813b085e008c368837b0c3e09840cb85130a52145408a86fb0d461a7c263864d0cc217342e79343283a4ec41ff8fed042a06dc23d80050c0e2b341438aff03fa38c45a889b910e208a48d2840f094a1db470b92fb1c7900fe03c8213004604ec01280f906f6095430f84ff050e0274024803f2652021c07288ad0156034201fc02500f204ec6a0802309fe0274024870f03860cac1ce82890c7a3bd4459808b04ce01e409d84ff007e03c4aac93d0807f15d401f428980f204f4012813b09fe10bc27a828923da064c25a8379051619449bb846525250a2e012807902763c2c37394d70a1a0bea144c4ff1a8212bc328827b81e223c204ec70f037e07042898115013a0aec915421381f247e4a07802500f204ec5549275109e083c0c4802500f2182c09d8aa924ea089c36891f9281e0454109938d0dda10c48ef873501ce0f3421686231ea22cba109c5150a521a8c44c413b8da24994495813a800b001477640f986ea02c4012860b00f213d47af8eef01f2084c7c0884f1139084e0cb81b5036e0e947638e6b0532040406d92f70eda1e0409a806b029a3e343788f7681f30dd40588f1a80af112402b4067898204ea012c76100f20094330821304f6019c024813d037206b407c88c080cf0094330827b0fba084c03c80670e42025c1ba83330a9213042f64067804a09ec03c85d90b9a1bb42eb85cf00ce24ac9d98e3884f701e4012864d042611641448721012e0dec1ba827b0dda1f5c468428984260094326861d00f21d042a4846908b24bfc7ee89f500de0a249b74213804a01e410987410a9217342a69265036622cc14d4213804a198432682130fba0d84932828a86c3187403c8275087a13741bd837508aa3fb2145c56300f1084e3a0846900f2152426e86d109820c9a012c02524ea11d4109845b0a79084e30e866d0c7e18e410a402580f211d401283610e82084c22d84b284270a2c10984ed0a910d8630e846308d21cbc336863f0c72109c2348721219e3ff41b09322804b11ac23a861d004a499413a843d0a920dec1ba90bf04aa2e2a012c46b08ea012c03c80250a921b4426085330d6e145c37d823304260a2c97f81610ad9084e647861d08b64da47ff40258e161c7c2a1827524e604b4097802500ea4aaca0186d7042511ae03c861d08c611aa23ac47524ca01e49f08c8f0e820a6c2a4453d85ee14f403c44b38a921b4425945638e82153649585488a7b1d0426ed2ff0a9112ce29992ff0d6e3f9437d447588ea12cc22d807927c2323c36887410a92130429992ff0d6e145c37d90df07fd11d630e866d00f24f8464784dd05163ffc3a0854908ea1b44260851689db130426f86d10a21137603c861d08d719b42348741084f17dc2fc85490da24bfc35b85331e2a058437d43f1853e0fc2144c70f05124db220dc7e509e21a240454289a54a0a221fcc57909b90a2e30e85f308e509ee13d828b0c11045626482f302290c4e2bc83128797144c026889684a70fe406482bb04a613b20fecec11cce3a5c01b8f6e83c7145426486a3012a51cc57a8897066a07f40f14189a5c649d4113813d035a06d40e9880d1c6203cc0c4846a86f3)) (q (ReplayFast.packedGroup 6 0x28cc4ff81e913bd03160e18d4f04463542045c1c51a79013e000840f082237aa016c00107a2338ca9d89e28023076c008802d009e022c07782350319022e6a0808b1c9e004401185f7000a445ca618572811716142c380110046532c027858925a2160400c801f20be022a027c04f005a0042027c005009d02b62fb85ef0cd1013e00886930d3e18042c28587009e008c29a853701de06343ea851b07fe12b497480e52142264416b932304724b4a027c04f0e7e15ca027c0110bee1cc40638b57122d00b69398d408023076c0ea801103de00b458495590d261a7c96184ad29d2144400381571986303c5058caa805b07547f28010804b347c6948c8704d23512008c01103aa35040c480250e42152c3ee95590c0217bc0b092b3041500960ea85f70e62001409d85728023075434985f70bfe1a7c34c801103de49e43ea8065009a544c0958cc3093e05cc4c78097258500460ea802516125564349869f258600b400385110a2a53a400880c9095900b6349869f005a00440ab80870a2212b4a74402da5861a4c2fb85ff0d3e16142c385152682125466191b907d22ae2012cd410632009402781d5256600041e886930d3e160c961802d000e14540088087095a34e4ab98cab09063082016c6010d42078a012cd4103aa058434f86930bfe16142c386ef048207f401292c30a9202b40038511005a108406283fe815b075489b820c809f350434f81d500020f442fb85ef2532013c96880ad29ad083634f86930a2a17dc2ff85850b0e1bbc9a08731092a330c94680c684170dec8718290840b00041e885f70d3e17bc94c837b009e0a04968939683fb118c07892c70855009682f802483c70d040b68d0283bf1a4c34586f5048256020eac1d503b700140e641d583aa35020ebc71320be16020eac7e51a921d042a441d18fca15220e2c1551a4d070e6a78d828383212c1bd41bb9a7a053c67341b980860104675418f8bee17bc337418d9a52340c0c58cc6831334a4643818d1a05061600281c88257006c030812a830739040c78e0c82f755d4a9d890a817302e4790413d8d2e136a096c12d060e0c14756412d9d660c2478141278e461462077cc871a52063c66340218042006400f82570ea102d6329898881533c740778e8e812f118c949408b8a9602a42a440798d0e0f12036c5490fca11b2027c01f21ba106a002c04f109e0012016c92b04e210d4210802c80bb0fc4105400580f20014027805d00da008c29986eb0e5101b60028f3100f2060c02ec079009e01b411e831d0a260134294800500ba025c38586d10dea145432c869f098e45748a4808b011e2bd47d0944703c5022e0e08fbf0116464a04bc05d00f2013c036823d063a144c0268097000a1b4409d81150a2a14fc34d86a3011e15341e5849313e209741bd828303a1017603c804f00da08f418e85130a52025c00284f500ba07147f284c3016a1c2c368811512421bd428a869f098e06240bd82830b960bb49f88547091616c422286ff133a38e423d8f2909463cb2036c079000a013c08a813b0da2025c0368047025a1acc37a8241063a144c28a869f098e062409381bb011e0f2c249819304ba2f8c8a4870b0e46151c15d849d058a516a093c0790da2025c093412d8a7e06e42a68f30822b24ac0e3827080db01e409d86d1012e013c00281c3016a1c2c35986f504820c74289892b0a2a071434f84c709920624197817b05da0614314854700da4fc40ef848b08f102d60028079009e02d409e927d04e210da05ac1c300f204ec04b854d038a31e44f84097812e013c03c8005025a3cc40c980b5238a03e42a440b5a6de1b44359852322a9025e096804f000a01e40c986d1012e428405a805d01f2090437a86b306f6045204bc04f00f204b400281c31e624ca407c862b010e1b448f6819308c611642a486b309b21bd404b81c7827a49f20e1c079009e1b44002805d04821bd413886b3086d062649e89f081f3130407c4127800a01e479880671f31013e0278005024e01e20bdc32f06e105e636886b322ba008c37c41278da21acc74386f900461ca2027c04f00f205e409e8ffb024d0076347801c82f301e4002804f1d0e14147514127800a05e2046c2552209013e00280790da205ec046802306ea013c37c81ad036a0622046c17b00f204ec0028e87011a152409386d11d461be40d681b50d1e0cf2093d1df079d0236058817b000a01e4743808d1ef6049c7b041898d1e50720bdc00500f205e67438436824f06c4093408d800a4aec2a4808c824f0ec47c140d1a722034208ac549155103be0c58ee481a33c74713818f1d1d02ce260841d08461444343853081570f8435e84f0811b3a9c77c818b1f2500fe01f8f6c809f008c751403f9ed239a47b389951dd50096059906d007d0016002804f211601e4002804f047a0c7437885290a26197433186670ca602ac7f281930ac61b443a0842f011a1454a20869b0d3e4fc417780d1004a0dec2e582db057642d2068d395238a09fc140827908ae542c79f8f9125ea3e12055c0790c16001402780d1047a0c7409380aa81a308f418e8562812f011c289851528961a6c34f8252809f01e4002866301a2492c02781ad012d034603c811501a200940118079009e04540688025000a1d0432e86630cce194c63c837506f61b449078b09277a) (ReplayFast.packedGroup 6 0x3c62cd863d01e10bbe6cb82ef057107c674c84050852108c20e8f711ece52dc7b48153077e121427c83ef0ff61ddc0d6c005024500e60f88e6902b207340e980391d3206b4775819701ae03b407a8e2f05723db4241933126b246947b98f67088a151c3b684cb09be1de47b88153238d07c60ac81f08073170c775810302b23dcc8ff87f709d63dc489b8f67032e06cc2088e6903a60bdc0768f6d1c5e120c224857900710c064e080be85f708b41ef42f9821606b488a40f19b2e03c422f821480ef01dc6cb82ef9ee6025e9688581012e000630f800085db2cac27b42e3871a1332170c61b04150b5e1cc8392859302540bf42c783be2d920ddc1bb12950b160248ed885834394a06414983be052215ec2bd0c1630f215ec3c71566001452542bb862a0d7c3558491076a176c91a87ea855b0ab43058bfa855b0ab45fc42b382e23b92156c55317ed0a8e36886b7098206220d0ce41034239e2150c45d089e063214fc69121da02ca14ecbe9145e03945f0429b945e0dfc5114113822605fa14ac2d903fa3edc83941cf869a0da2068c16f27aa20c43ca81cf01a10a461a59436851708d41d540d1a80e2b6a054c0d10151008685b82c104b90006000802084f7000413d40b5800202d20adc00102b50a26000829c850f000432f428580020a12103c001040d0a0e00084d484ff000458e427d80021b7213cc0010b1d08fe000823e84ef00045c4427580024f42138c001165109a6000898884cf000490542638002273212ec0010579094e00082b2847300049a4423580021e5a111c00129a90246000809080a7000402942158002543a109c00129790836000875084170004a1e409580020252102c001240907f6000931883ef00049c241f580021ae20f7c0010911044e000811283c700049ab41df800248220ebc001240d075600091e2821f000408741d1800211b20e2c00109c9070e00084648383000443641bb80023fe20dcc001202d063e0008fec831b0004304418980021a920c1c0010e1e1adc7438945125505ee4f68fb3141d05ce1c789ee82af15dc253412b8c82191c19440f78c7e527a062c0c5125903be30c866c812705c404940678d1e1a5c0338c1c81cb05bc4b240a782e2029a064c00102c2435a063c385142103160d581831ca102ce05981a30356391a059cb331dad02b612c82e2814f0d341d4408ba7c611da036c4290165013e151898c807b187c3f14035889e1e72016c1170879009635688fe802318541ab40038d5a23f2000c001044e000a000c00300224e3400040118022556400040118006424c000c0010006492c0008011004a000c0c786ed0c0217bc2c491df24ea0a4c0fa804e80230004001924b004a000400180110c02160c2f7858923be073493a829303ee031c939803480030094016800116121a2c34986f90cc636dc6d183b31b1d00060128201000600041e885f70bfe180434c85ef0a9611cc96b806c805b00b43778003171a4b8c42a4035804a000c00886010d421a7419d80ee805b1a4c34586f500064b8c4654025800600b49c68024805b009400186930d1600d401686f723be1f7458a8003004600442fb86011286492c93a80e725520b1c01e8980805b00d401286f10256000c92591df005900d601280030bee17bc37685c90cdd009600186930d16009407a8cc5000600944bb9558804b00d4349868b004a1bec8458002804b00d4349868b004a000c8458035806a2e3201ecd8f1af60a8465e40358d161a4cab386f900061a64952803502e64aec00083d108de1a640b98011250600f201ad2750e42070496b81d0800735040019273006900f60008583141228041eb89fe806b00041e8808b007a46cc01a8cd10006352437680110b0655cc504403d811616242c29263047a000c37981690de20044349868b015a03dc01e88bf014d02b600186f30de202b2053c585060222a2045c0350006352437892d2809f18042f7828f00020f442c18db71b1e38046af952b04c500d66a480030e7e008c0088b52805b18042f7829100020f442c1817a8007000caac868b0d26000c37c8b090cc64b0c0018b09254a0314072804f0116004400080350b0629944528759101e34f469c852f07ae12a2012c6630df1000e0168fe5000600b434c81732531000e001802d25660c640538025005a000c959868b0632029c69485ef0e4e0a5430086a10191029e18c816103be1c848718156800700b47f28002804b1bbc01240039a82062401692b3002235243778c87004a013c9598161000200d435085850b1249943908a2906f6055c00181bb10ae098484281b9014d009614a80010b0600920c4cd41005a4acc008800107a2180435085831a921bbcab98189068234a4515834d069229b482f890a83131c84102402d805a3502095c00107a21a4c34f86990b061a2c11c89ae805b0744100905f0fca04ac0eb80110d261624345872113ae1bd4332802c82af18042f792b30f3104ae6a0812b0fca15242a3905f0fba064c9b7412ba9ae00446a486ef02561f9400083d10bfe160c2f7858902ae43dca9684731391055e69486010d420d0400083d10b06263482f95732621029e3aa876300024b940538d1482571f9458c40ef8c0217bc147898c81cb34e40718d2481930d042bd40c7852a00041e885ff0bde11cc2c18db31aa6)))) (q (q (q (ReplayFast.packedGroup 6 0xbbe0028b5285bb151c5f142c78aa60ae2160c2b90aa60af215cca490c1630d41b5800515610ace2fe85f501d607020f9c3ab03e50aa630583fa83ab1b44154404980920752154c6b71d0e0324217401980320aa212bc01904ad050e00c8142855f00644bb427980320f6a113c0190f91083600c8278837f006416e419f803216720bec01907b102a600c934a80f700642e4406580321fca031c0190419018600c880c80bf0064446404d80322152025c01910a5012600c843a805700640154047803201ea00dc0a91e610066113817d0e22018402f801b0032018c032804b02fe244c023904d0a96013415c404782fa017c030806300960ae403289130032006c0bf860b0e22011c02485cb20de15242ca8910809b011c02485cb20dd012e0238049037e012c1f48014809701342d2817d037e182c030805f008e01240318065033e233449c82af009655fc2d482c10c7e2b4c47285cf13861a9c82d895104b20acc7d6419f833e0df402682b902fa06fc305804700921b0431690b9202a22043a59131231e22dc157804b075616a41608ad30b9e242a0cfc1bf00c2018c02f80650c16011c024819f119a154c461404d837e182c02686751396158446441bf8092011c0df42c3800e00520bec17d1362182c1c089ce8567198c4cb404b8096011c02482c282fb006c163801905de05f402f80610392011c02482b30e82265a159c7410572006c163801905de05f402f8061039222ec15988c285df011c02f806100c60b1c03289130092089c0df42c78572001443982c700c2006c15c812900be072400c81f31fae0dca163c06100360ae4094805f039200641008741248a0cbc7eb8f9885873ab472581991da10aae31a82ab07660c32160c25105b618fc7d641f58c1e07d215cc60b1162229c2a988a0855f0134023804918e90aa60888afb02f9098e1a68365142101a61bf82eb069a177c0b8806884af18ac0c68257077102c62018263016228b2131c0b104130d7c1a689fc83eb12f421990f080d343cc33b806883e310342d4820907e5078e89b82630a2906861c88b9883071c2c1514115822a294452d85670145045608a83fb0e8241ec08a8c1100290456305874103060af408a8e86830729ac0c189f717c6296c26585470ad2518c51e41838da21acc3a0820106ce008c53386f50b7e212450e41438e16186c106413987d244dc0d04127858e142c892403d83be141c0a14015802a182c565401593aa231400a812715922af41b280a70ad215945508aad15721c3c12a803d03ee3bd41518aa5158e0af4360862d120e005c1be9100824f0d9c2e88ac715422a1c360862d02da23da00ac12715421cb400a8741019e049c55087410e5a060c53d82e10c7e04e415e8a8714ee2754562874d154a4ecca2b4183950e0d9c5638a77048a0b4c12d8a948273236c01a82ae802b04e45628a7713aa2b2400a82bd22d221dc4038183154a1eb455e4183a766515209cca7713aa2b2400a82bd22d221dc09c863f024e2a8412c836d0e1e18642e788db007606341e881e5006a23642f98aa503ea515200aca77159218544ea836d03c62b140c1801483c7275453b8ac906da049c550871510ee35940f881e3157107c6387853312560a8c08682c117d62a1a0f1c565157904e653b8ac90c2a27541b68a7b02721c620c1c9d511b600ec90a83d103ca2364552413990de3e7c8168a94824f29dc0788ac913aa0d5454a832320c221ec8c640f1863e14e2067c1830ae5005e30980168147001c4ea4077882a47d201bcf0f006e073201fd203234900de01b8f0e8073116c2a3403780723b0c18581971b2e00dc7b8816700ee3bac080803f1cd2011c07388d5036e22fc03d8f6d1eca3da421285031ece4c9c40087870cfa216c0678f72807f01dc77580371ee2059c01c8ec3061600fc27a85031ed2013420f88bf269616dc06b80070a9e155c7b9849909c60ae201fc0b700ee00dc7b88197014610a4212841f007d028e01c8ec300ee3bac08080371ee2059c18581971b2e028c03d938d01ae3db424191a50eda3dcc3c0813510b60534067ce991eba078c8ff40a380ee00e47618eeb0202065c026805f1ed212140518783061e42247ae40a38ede1ff49979309080e38bc7b680f11ecd01de01b8f7100ee3a648dd8f7280ef06bc73480771eda120c59581b11eca00dc7b8816700723b0c185819701fa00247b4804d083e22fc9a58e2f265e1db43c0867d03263d7203bc1b11eca06bc73480371ee2059c01c8ec3061603d421489a500f63d2416182a90f7d00de01c8ec3032e13f40678eeb035e39a4093815f1d32216c01b877f0f063db43b1876f014601dc71740a3832e01fc06c932f08f615ac22280050145049e9718227019e3bac01c8ec309fa053c020830b03e204e40e9880d213e0bdc06b8e2f09963db40178312819f00e476184fd032e0b147b680391d860404035877f0eee03d40b5851d03a6422497182f71eba0bbc74c80cf23ae4c1c7b98f61099652dc79c845b07d615ac31e81270cd50b1627e857911d504e602c81b100723b0c27e814f032e07c41628b9102721e1c3f382f723ca14b2162cfe503e306c47b281af1cd200e476184fd0a3a0c2c74c80fd006e3db407a81f100f626941628f4905860aa447a430f80723b0c0a681970a0604d2185d2751e1d) (ReplayFast.packedGroup 6 0xabc0268f95006e08ac47741319ef6087c1168f5329023e5208ec423254247641f14061883e16dc2848ec909ea059c03088bf1c6a03d40738f8b1cda50fc241932f0eda1e0442d918b1d3d046e20584111f120f0c7c34011943e288c4ed862d002104660bd8a7480bf08dc02f41158786122c2cc91990b660784804818c81cb08c402f40a9884a01ec9628955047600a40ee80a915b247ca01fc485007d034688e903702b24d5488a40a387220e245e040a180de0a7a04dc60b17fa028c50e860b14d60e2c04d86c5014224ac0988a070d560d7c8ab80c992de1c5a050ca1d0c1629ac04d8a5b057a0b7c503409f8d6e1b447438f55019207b204dc11514d1020e0418a6e8127024c3058a588127289404d89e50492024c1b3820114aa0d143168fd11431026e5128093013618f4385838506ce0804057874114aa0d1428082ad0b5e280c360902314a6085410888850c1e1abc9098d652502453400b409394ae024c512409b94721cb423d856e81271ba450c40838006298a012c70b087218f441b82bf04d20dc200bc2db04a251aa007ca8b03d229e2001c003001e005c00280e5000a0604012820106e202bc1714025a94615241ba8eee802f162c001801727662d8200bc0030c3a162c5b084ab17ce143c82580af0a91003e00b870f0006003c12a81f716c1003e0078549002e000c2c586d316c1003e00b800307f61d0410082bf001e291200bc0250006162c9d9801680670d941f640258e1e000c12a81f7002f0014171400f8aa20452005d1af1539000e160811b07ae12f4001815b001628bc002897f053a4ff440a400b82360f5c21984bd01a2056c3578255001620b4415882f1aca205c43c91410066135c17e94ff004a29d2005c0d1023610cc25e8261001e056c9ea816b0016020c00288af1156005c53a85470e55020e12a83d70c1e0aa44bf90f910322b44012c36f0c5242ea005c16f17f9000e007815b000616440058815004a2fd451a8033897a25fa012c00b102a200c00780030b22056c0f3858d00660ba406882610d5e10cc18984bd22ca25fc3a2816909a6112c07082fd083222bc3aa876325ca028404193aa8017002c049815a8017056c007831f05d2000c019858d03ce1644005882727ea009425e84330d5e15f438388af06a629d438e887710ea201c40b844b22ca05a426984170af2038404f9352804b056c17486af0afa1c1c25e875d001e000c005882727ea10cc2c685bf004a1d4c2d38a7312d229643218b60804b056c001800b104e0ba4357857d0e0e12f43ae93f50486092c90980d10c5212f4007859102b616340f286af004a134c40c880722ca026c94a40258d7e16fc28e814280173f144138bf5146a54042f480248007000c2f48119104e002c5fa8a35004b12f4a0d400b8232000c2f485e102b60ba406882610d5e024c413857d0e0e12f41eb80250b26450439993f50eba0c3442184fb1012206c225816901c2002c44a40939f8a209c526800506a20e5404941198006093412785e102b60ba400786af107a1e3c3e081570b2e235c8a083d507a629344c2817106a20c0c17f811d023208b43a194e30e91000e2c58003097a293400281710615000e0ad82e90d5e15f4383818300061d720c1c15b107a055c8a08a4d291e41a4a8041578f820ba45fa8a3506a253e2001c15b1f8a540451a815b1f8a5404413800f0afa1c1c219860f0ea629341eb802522821ccca1c80031086106427d8809089603842408156802f0f5c30784330d5e0d7c15a801710ee21d46b28807102e4504226938102d2079c040841701c24202068c15b0d5e03445268a3513da07a415388450f960d6c9e740d1800a056c0c182c1000a1d340688a7883072a9c2aa8c00801f0c4c007811b980228d40028555154d003e25e815b0d5e15f4383843307ae183c39e8f590642003c41e8843082a15e4413881b27aa1d140b4897f0102046c4da818310461e34296856709f654fc0ba418381c200bc3ff8767094e0284240847d0ea60f04123874682d312f41eb874502a6134a0adcb7502b62dac5c3855116e212f42c5893103ea0c8425085bf099e2e3c30d863d0e8219a20adcb6b16ea2e1c2c5893107ae10cc28e851f16f61b442bc84cf178e2e3c2df81438d660eea00ec2c10402007434b8005048a1cb40c18b52803b050c30d86bb0e16067c113818905e20cac198820d17c6150c39081690bae150c0b485d90e161aec0dd8189003a4bfc278853b04ce254a00ec5430d761c2c26f931d11c6007437a8193109e49f431b815b28b5089e12280050e5a13045a941bf898a0bcc0c4419f97c61c84920414384b20b841ce839f044e53ec0f5814327621a5c31f86bb0e161d041b38be3033e05a40dd85d70b8e4c7482088dd0a7606fa122c00506de091490982590c7e0e740f593b1073e53ec0a18697106627b45078a230e82067c0b4923b14dd0916002836f04d60e844f68a0f14460b4c122825b06ce29ca135c00506de0d9c39b8a73144627b41358a0e85830b0430582b9062729340028ab50aaa0af211ac43904690bbe177857281df173c07741698d6e256c37a816921c6064ca538670861f14940d58e5883173b5c0c58e84861b1ab486184d28097012c220430b86160af4636859318010c2e2aa8ab5154e164c567400b8016207a138c0eb04e1)) (q (ReplayFast.packedGroup 6 0xef43a4847b0ff23e22014c0091f1e009c2bc8f8b007e03ac7c98f1d001a004c76480071d3e03f40a580310082011423d848d1f12011c1f78407077a3e1c211845b006e4a8406f87490c323bc43be802900d5011e004800d00263e3c76480071d3e052c9344045800e3a7c0068ec926e246e47788add033a208201fc0091f1e009c2bc8f8b01d63c7400680131d92001c74f80fd029600c4020819700d61dfc3c187770036411c01b9451035900de2118036803700247c7800d1d92001c74f80fd0296148400d8122806f086408e8165008d009e004800d0026009c01b821926a23c7201bc09b003600247c7800d1d92001c74f814b00620ada013c09b003600247c7800d1d92001c74f814b006201049a98f7b00123e3c0068ec9000e3a7c0a5811d1f0e5144293881d103e1df43bb8625062e47ea00dc0091f1e003476480071d3e03f40a58059082a104420c840b02363e2c7c38f951f12006c1578f7b004e04dc3c287d9006e22d418d4037a3e61c6c22d83ce804f00347648dc1061204547a94009801a3b240038e9f01fa052c01380091de2013478e80370246026456e4037807e3e2c0068ec900123bc40ce804d002a3c740038e9f0eea1dec3be885b0a06155c2ac8f89083e00dc0228a811d5e2a2a026c00d1d920024778819d004e00fc7c580071d3e03f40a58f1d000a048c41092ef0eea1dec28187690efa3e2420f80371ef619f41848f831ea606dc07282ed1cd900260268005000e3a7c0068ec9007e3e2c02680271e3a06bc73680dd00123e2420f81b11f06065c07e814b02464bbc3bd8307006e3dea026cf1d2666009c01f8f8b001a3b240038e9f1cda50fc06e800909063e2478e8f9302ce3f64a1a8e35223a03cc03f932f00c21dac26f87631f0e029420784491fd2099201bc00d1d92001c74f814b0062010402686f3006e3e5407184170a8901160068ec9000e3a7c0a5803100823dec45a805f006e038c114904726b6105c7c380a91f29009e2658026807f4e3478e4029832e00347648dc126e21c94247825d03523e0a003cf1d008a00fc78e800d1d92001c778805701ae03cc07380ed006e39b471a8199005e01b47c7814f082a01ec23d847f1f1240fc7c380290efe1e0c3b1876f0242029416892f6805300fc0038ef100ae035c78e80f3006e039c73680ed1c6a00bc0368f8f082a01ec23d807308fe3e241fe8029001a3b240cc8071020201ac03e92f724de0a641078f5280fb3c7402b80ed1c6a00fc0038ef101ae03cc01b80e71cda00bc0368f8f082a01ec23d847f1f1240fc7c3844900e60ff41de800d1d9206643b687f504de147c161407b801a3b240cc810126261db43c092fb25f208ac10e8f891f2a3f8c7a94057a5b63c72003cf93020a3c7401f91ff1f1e001c78e810523fe00340098f1d02be072c0738e6d213e13ac7c382cb1c6a0034764810523fe3e3c0a784cb00ad00fe78e94b5007d015e06c85790906015a01fc03f1f0e01b47c78411001a3b240a784f51de204040ce806b0f0e1f9c296806d1f1e3c742bc804480db25048c5404585ee3e2a01fcf9309d64aec78e400d801a3c72013c6811f250036006810324b100360068005001a3a7c0ac81c901da2b74098400d801a3e3c0138f8b0af2026a013c03f001a3e3c07a8a7d1de201147c98c7d036604fc3fb8e9f006a054c07f82bd000a048c3bc802700fa38d202dc423052d011617b803f099629f4778800d1f1e370474f806d02a603fc7c980450246026c3bc805a80bb12347c44027832e06cc013405b94fa3bc40ac8dc1204e025c0cb81b31c6a009e0138e6c808b025c56e403fa2fa32d4778800d1f1e06cc73692611f26001c7c580f5006a001474f80ff1f1e054c042819702461dd43c48175063e050a01ac4cb28a200d4211845b096e4cec08f4027810a1db43c5932f0aa205da003c579000d00360ac8081004e003409f9026801b009c21488a305f23bc4040850b0a1213d40ac8141036606d47368f8302d2003474f91ff1f2500367368085032e03d42148f89022e00fc01b82a501b602f4006876d081a1de47ca82af04763dec00293071e8100fe7c4823d00f626ac02f85bb1ef63e547a988b5060a26b2006c0311cda021410c8045017e00fc3b6800d0eb205447bd8241047a08cc7ca805d04423d4a013c2f91de202042848f8909ea3e2c2048027032e06cc09f8e6d01ba4c244ca803f0ed63e1c1de87631f2647fc8ef84df1d3e38d449293e8804f02042848f891f1611f420482f9008a141c28584f51b822d940939137004e043474f80fb0ebe00dc07181451f0e101c40080311b82043c37587b91ef6054402d4145838a2c1a07dcf891f1611f47788f8326fe0cf40d1886501f64ccc24b40fb951e2abc1cb8a9e810305640a29125196a3bc40ab8e350102040c74f8add01f6065c0d981b5120239b406c815a82d311ec24291cf1f11056e04d80930aae153c180415781da05640e9414382ee026c2a7809282630be4778411d9ef608940988f4081bf4ca471a802f091a3e24281848f00823704080819d026a1e0c0a18f7b023a0a1c01b815701be3e0c17d82710cae3e5208ec47b091a3e242818101033a04d43c187fd080e3e1c3c287a7036e032c7c1830702ae19947ca822d081a07c41f783f51ea60ef42d2822f0239055e1d880368287) (ReplayFast.packedGroup 6 0x345384085801a290a040c00d0a9101ae0068ad080bb003453a4057801a31aa029c00d06e9012e60980b3032e075c3489137087a2ff460980b3032e075c3489137087a012c19f8e2d225a191c06a404b8166065c029804b0c920284069404b8e721b5402540538c8e012e049855b013501160cb80a4808300342a54025804a0e740e68f30804b003412c863f0c3a05f41cd834321b63cc49b8907306f50076006837a803301ac006c60b0032003410083710e82001417780cf008a0b8a00cc60b003200344f3809b0aa6006400689ec8033010401280190136007452382b9149a533c2a88a36803b182c02080250032003452c804b145e0074020801900ba2962025c00d01e10106020805700960094006805d003b014c7ce84c10d761b442178277003a020202ec5330e161d0404f40578e5a2d4a025c09b058e00963a0805d0096189c04d86b30e4e0aa400c802500ae154451c405780ba026c2a9805680bb012c31380470d661c9c00c8a4f0da2008c37a8a1b0b7e3d544208a5c80af132c368860b0151012e26582dc8083003429c403f8082277a00cc0190043156404d401f803e008200cc0570a9e026a006c60b05de00fc00c85d1001a0bd402591ed06ce0ffa025c6290e8205e200cc019001a1a5c35185170046080200cc087003100fe00c8045010e24aa00cc2a9001a1a8c34b868f0c521c2c01f8181203a044413b825522be006416480890ca60a4a01fc00d0d1e1a5c351808100ba021402581cd074e024401f404b85e60bc40f9804b05c50216006868f00ba1cec8aa405d801a1a3c34b86a301020174305836f010a0a04171808516b607341d39147017102160e683a701220a32040c70b03c501763908be2806b472c0bf810b07950036305870b05461c2c006800500ba0b7401a8a6305721acc36886b1031212e43a085d106b202040428a27042e1b04a364035800a00d436880a981061d049204035800a0132006c2dd0e160b8c0fb84390e1617f401a86b3001902962af89d08133246c223409785160e9a048c3b7137e0e0c0d0408b85d6080c318900a810f1d04100861b0d661b440118179038e1bd2042c34515ae013a040c36714bd01ae2bd806a80ff06a475e407d87063b5a03dc06f1f5101de0e185e280e7152c0298548808301044f1406d977a2ed42a9860b1785018e3878fb701d6082c021402b8e1e018c12f802a80d70ddc003406785360e2c0634061a42605cc1c38a2280bf0d741b28b8480bb00140234059800a2082020c04100a601644f6809b0a9e2794386873f03a9016602980410ad24ebc4f0404180a64ebc029804117c62982020ca3b0c16298c4f380470d56010450d40578c16298a029c54306f6014c02c848700ad014e2a18059090e011c355805313da046443a87c5242a29bc02dc1e9279d01662a180530c1629d202bc73f000d014e04d855300ae014c3968a2713ce1c3c5a992150a660a8c52e806710be011a02bc543009a2982029c09b0a86014c2a98a6080a70c7c2a180530af601561cb82eb0d8a1792029c09b0aa6286a023ca05008e283c026c5530135011e04d8a05248e153c50140458e821b4410080231eaa2f8c2a380af2765010e069863d038101063629134807f062c78c40398a4a27c201bc00916a100d634d825680630e2c15d402f8c3a02b2014c70f037d009e38782128007000c567401b8d1e0e8a004c009000a075c009c1cd1a85003636881888013002400d8ee0801300240098d43001a4374084810704fa3cc2006c0131e26009c7958155001200344c98eb902022cfc01884fd026a3c9c3c18035005e107401440359326144c20e848d1a860014048402f9e4a05547988e250cce19840178f2f01760bea018ceb9167e0b12014c08b11d1009e00480131a860b9413f401f891e097415981ee8027003400480e702be2c2a006c00924ca007c004801b00263cac013800d1c49009e11995808027004c00d8d43001204f436d8052801b007c006801300363c4c0138eb90202066c78f867d0efa053402080771e4e199c00d834e804f08941148efd297e3c2a006c009001a28fa00fc009000a499400d819b1d72007c0b181611e563c4c096813b09fa2a4200fc00924ca006c75c81011e0a010c0cd8d43000a004c09781290212041c00f80d701d603a47938f0b043a09f4789814d025a04cc45c87830efa4d6c9d28f2b09ce3c8a00fc009020e042400f801b1a8649940028013022e033414c827d1d7204040cd8f05000a3c4c09687b314fe1e143d3821b075e076443f87411535006e006800880270024798800d82be039c0c2400983b613fa003cf1d0036035c6e080071cda037406c80db1f1638d47b08655042a114c14240078036015406b80091f1e003476480071b82009c11c808703ae4ca4778819700263e4c231933f1f1651442bc8272804f006c004800d1d92001c74f8e3501c23e2c00981cd032e06bc7788add1f262084265803928a1006e0048f8f004e006c2bc8f8a803700a401380091f1e003476480071d3e03f40a58013287e01ac78e8f930efe1e1c07a80350eee1f9c00d852a8053009c0048f8f1b8215e47c5803f00521014205805d012100a601f80091f1e009c2bc8f8b01d63e4c78e800d00263b240038e9f029600c40208dc10052132ca28842308b6016c01b80912676))) (q (q (ReplayFast.packedGroup 6 0x199c14080b50ca6023c019859f0216069200bc02b0e7e187c38780170ca202542b980230da200d2019c001008a022c09d830e802f1cfc00b863d05c5005e30f870f012a4e5c37186d90225003e19783330c3e0954387806303ae003c2fd80170086439c03880ef017251aa00bc2db002e525c0778ffc80571c3c01581d717e6013a015c73f0c3e00cc085901d26c600ac171403380024f6c39f800100a21584019803f00b9014602f809a801f0954387828303fa0162001c0510302000a005c0a903563912001c053000602c469580030162004402880011116221c93281d70879000e02881cc8003182c007806900d600fc03e88750f8a000c545800100760794005400380d6003c305807f0ae50006305800f00060002007c60b001d005601f95150f9a1d2c897400f801e015c03580150716154c542803f22d644ba02bc00f002a154c549400f953a01ac54586ab007e0c540428acf0e2a21d43e291af001e079402b8aa30e1e01ac15488c706fa4eec83981d7002d0216545831505ce01ac355803f007648540f28aa705fe50a4860406980d61aac3548a8280cb182c2b9405780ae01ac032837f20a61fac034806b1f822a1202bc065063e01ac01f8a7f05d2015c0488a9d29de0d1c2f38a910d822a6477a80870ad22a4a02bc31f00d600fc39f805680cb01ac35586a7150a2a24042806515150216042806b815a01aa05cd1cb03f102a60d480d4814f02f406340a1832e04e204fc70311062204431874b0bba0ad204ec4e1024d026615180808127118400f408f80820b8c22a92888117026448c406b8c1601aa043c60b119d01a603482a8810b029c154407f802a01f44378f9f122a3bd42a982cc80fb00fc8a7912f150501b639b806c80ef1704047817f021601fc790406d832e40748e581810082204c35b861d0ae60b8c36880bb03be00aa033c08f2065015601f912f107253d2028c0050021013e873809c807f0d7c1b2804680331aac01f40118032026c39f8011009e288c2ae8a14809f01dc028804f04120152027c0190e7e026c03e8011810a01dc00c873f00ce0144036804f002201548d589ec80db021400c873f00da026c0438661024a006439f806d010a021c37686612426094416d863f013608141448041074e52447e98017042a03b42ba4087a426094416d861f04c218fc03380f7191e0104043827b03de202c00b408788f6372c7018d91074e46b41158197197e036c16a87710185021600c873f16a63bd45b0407d948a1544000407780321cfc04d805d00ee17342ae8559010a190c049407780fa027c00c873f00ba01b4909809b00a2021c3168fd1271e090c050805305b6187c02e863f00ee0a3a03ec0bf00a101de7e99497291a0e9c06580a880db019c028824b00da017404f86350d8a40b41758fd1110a220c80187cf01160aac3b9808680db0144036834d1da6418443d88890e2a453c8168a4d14de48548ad8a3480db01441318a23039e01b403b861310de284c8a79215142d006600c860b00fa484c02882d70c3e02e41a6805680db0d3412581cf0c6a18347e8806c8173092c02e809f0c6a1b148168fd1110a220c80187cf20ae022c043407d8c0a18fc00c861f05b2094413d805317e5014604d80510c1628ba03bc24b073218d433f403fa1823ecc8a7803e80b3034c86c8342809318fc30f825105b209ec00b40259446012401286610c7e0954387861f04f6005c03b807d054206f47fe40258c7e0954387804903fa288c03b82a108a20092024c0b914461c3c03b820500b2012203ec70f00ee081416d863f0c3e0174a4b948d073a09c40eb80f717e6005c2df834503ca011c35591af0f8e359482e85eb009250ec537407780ba28d4309807d0f4201dc1a287c5008e21d44fc407d808e187c02e8a350c260b6c31f82550e1e1aac1af807d056a21d43e291af03ca51ac13d80b98b9a03da03ec05d06be1aac0ff870f14e60a24364837d0192426202cc2db14e61b242bf825500ba1c0c423884d10521d2c3e187d300fa298c154839f064a065c1ce816b068a4104484804703fe1aac17383150012218418884bf00b101f642687d3108e1f0c53986c90e1e0174144837d00ee07fc84c804680ef1e843d2834503ca0304023404994e61b24522862f05520b6c31f82550e1e0e740f58289208201241cf81ff1fa62b5403b85ad0b7e03da02bc053000d0026173940a8003298c002857301b2318c02b8ac303b61b4403e855f183e18f40208d43158615d432d84b104ea38942798001006a002406784fe80fb318c0ed80b901020b8c21c863d00f902e606e857480fb1b4456181db01ae1adc2608afd03722f840c0807d01720a4206ccc6300ae076c06c86ff01bb12ac171405783b6015c06e80810a6615ca06ed06f004615ca03ecac317c2060414e807c81b3010479840d78996015c41d836304c2269c06b8041242a31945c08005003a09b40f481cd17c23bec9b181fa81af015c1308005039a007483740d5834e394a069c25901a90116022809a819f065c89b887c819b0fe44ec4073874e088c1d5400d801a01ca063c00d07b9017e006805e817f003420140b1801a02c2019c00d006502f6006842c817700342a640b9801a08fa057c00d283902b60068f42815300344a340a5801a2982050c00d13d5027e0068a20810f) (ReplayFast.packedGroup 5 0xc19c8007001e204c0068015002f023c0398040802b000c0e893ac801b000c1be800100724f5c044807b1fad001e0018813002a00340018015065e001a008c0111e3d005600180770001003600683aa800700140014013861e27c2008c1a91d71002600480a50012182c026805c8013004c004809b0022260a009c021001100460098a1b00121b141c580110e1e00fc00986d1008e1aac018801505ce0b3c0ff82b114be54444bd90b90406027c5188a5d242612e4017819080270134004c60b0012000402380551445002602386ab007e004400b8255002648e40128a2300c20c5400d887510f600643e287ed004646bc00483b503ca045c167803b28d6007404180f90081007691c842f0105006e023803f225d006618a887510f61f143f691af076a0794167939a802f004491c804713da1aac01f801910ea1f1400b8a6f007607949e7401790ea1f1402d4013802248e449b4007814e001a006c61f04a2012416d82d9052a007c1d694948007000c0098017006e003435b8126801b005c00991370056075c0e6800d09fe026c01b9039008602ba006c017002600dc04e8013002e44dc0158037005a009c020801b0156075c0e6801d019a003431580350d6e084c0578029032a052403a87a923aa094c13c401b88b6024c00d80ae803b009c01b802d002600ac0eb81cd002e44dc000809b087a007412a86b700660524146812b0145009e01b80130056075c0e68017226e000436680270082027403c846708b600f406682e3014608d41d5828c807b005c0099137005a00dc0138041013a01e42338687032a1a5c006818f100a02ba013c68723d205740134037802600ac0eb80b7002e44dc0008081006e00f43668bfc807b005c0099137005602dc0eb8081006e026c0e68001007a15d479880431f6e02bc0258331040d00f600b8013010200b40e6803d0d1e049a01ec1890dca3cc2016c0130056075c05b81cd002e44dc34686a30d2a02bc0168081006e026c01e80438aea3cc432d801e805b010c00b402b839a00040598017002644dc015804101020274016800d006a010e26087da806b1adc3158195100a063a016c02b0002073405080b3002e00d40a387db00de00cc196808d005900d60158081039a000405984c1006600040e680b3065a0cdc305910c8067004c0408017013a01040e6913700021adc278923f032a119c22d818d019a18ec04b945c805707340c3800080271c34171802b0956004a015c70d0e1e005c092816d05c6126c0688d04802701040094017802e24ac0324017800207340408b3e8017002c0548eb2801f073439f80010e1e00ac197800f002e)) (q (ReplayFast.packedGroup 2 0x40c080028003005400680070006003c40980010022002c7d4903100de4dbc00980c506660262008c00d0006000400b801100da020200bc0670005005600680030002041489b917900150036006913700060cbc003800f0002005405393da802b000cab8800d80060cbc409800d03ae005c4f8400d900a) (ReplayFast.packedGroup 0 0x240ed80050c16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29034 : (runProg 6 (evenMask 217) (s29034,get4 s29034 0) p29034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  intro h16 h32 h46 h47 h64 h78 h90 h91 h96 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29034 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,(R (R Z4789 u78 78) u90 90),Z924,Z924⟩,⟨Z1815,(R Z5692 u112 112),Z1815,Z1815⟩,⟨(R u117 Z2748 117),(R Z6694 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3882,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1116,(R Z4941 u90 90),Z1116,Z1116⟩,⟨(R u47 Z1985 47),Z5958,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u57 Z2927 57),(R Z7071 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4246,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1311,(R Z5176 u112 112),Z1311,Z1311⟩,⟨(R u47 Z2200 47),(R Z6232 u64 64),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3105,(R Z7412 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4570,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1555 32),(R (R Z5396 u90 90) u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6448 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3425,(R Z7737 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R (R Z4811 u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),(R Z5732 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2784 117),(R Z6787 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z249,(R (R Z4020 u78 78) u109 109),Z249,Z249⟩,⟨Z1135,(R Z4972 u112 112),Z1135,Z1135⟩,⟨Z2030,(R Z6026 u64 64),Z2030,Z2030⟩,⟨(R u121 Z2943 121),(R Z7141 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z461,(R Z4310 u90 90),Z461,Z461⟩,⟨Z1450,(R Z5220 u91 91),Z1450,Z1450⟩,⟨Z2253,(R Z6296 u16 16),Z2253,Z2253⟩,⟨Z3200,(R (R Z7460 u16 16) u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u47 Z720 47),(R Z4642 u109 109),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1595,(R (R Z5457 u91 91) u112 112),Z1595,Z1595⟩,⟨Z2609,Z6512,Z2609,Z2609⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3780,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4854 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1913 117),Z5782,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2843 117),(R Z6886 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z304,(R Z4090 u109 109),Z304,Z304⟩,⟨Z1175,(R Z5034 u109 109),Z1175,Z1175⟩,⟨(R u121 Z2112 121),(R Z6098 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3010 57),(R Z7234 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4396 u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1498,Z5284,Z1498,Z1498⟩,⟨(R Z2320 u46 46),(R (R Z6334 u16 16) u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7530 u64 64),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R Z754 u111 111),Z4691,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1680,(R (R Z5493 u91 91) u112 112),Z1680,Z1680⟩,⟨Z2669,(R Z6568 u64 64),Z2669,Z2669⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3835,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1076,(R (R Z4881 u78 78) u109 109),Z1076,Z1076⟩,⟨Z1964,(R (R Z5821 u109 109) u112 112),Z1964,Z1964⟩,⟨(R u120 Z2902 120),(R Z6967 u46 46),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u4 Z347 4),Z4182,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1221 120),Z5113,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2174,Z6162,Z2174,Z2174⟩,⟨(R u124 Z3088 124),(R (R Z7303 u16 16) u46 46),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4518,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1514 32),(R Z5331 u90 90),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u47 Z2411 47),Z6394,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3372,(R Z7651 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),(R Z4757 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,(R Z5565 u109 109),Z1755,Z1755⟩,⟨(R u53 Z2725 53),Z6634,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,(R (R Z4793 u78 78) u90 90),Z941,Z941⟩,⟨(R u4 Z1825 4),(R Z5710 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2752 117),(R Z6710 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3886,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1121,(R Z4946 u90 90),Z1121,Z1121⟩,⟨Z2007,Z5974,Z2007,Z2007⟩,⟨(R u121 Z2931 121),(R Z7076 u16 16),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4258 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,Z5186,Z1349,Z1349⟩,⟨Z2224,Z6242,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7428 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z657,(R Z4590 u109 109),Z657,Z657⟩,⟨(R u32 Z1559 32),(R Z5406 u90 90),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6466,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3441,(R Z7753 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R (R Z4819 u78 78) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),Z5742,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2788 117),Z6796,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z264,(R Z4032 u78 78),Z264,Z264⟩,⟨Z1146,Z5003,Z1146,Z1146⟩,⟨(R Z2056 u56 56),Z6038,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2952 57),(R Z7173 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4328 u91 91),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1472,(R Z5228 u112 112),Z1472,Z1472⟩,⟨(R Z2265 u60 60),(R Z6310 u16 16),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3207,(R (R Z7478 u16 16) u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u47 Z724 47),(R Z4648 u109 109),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R Z1603 u96 96),(R Z5471 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2623,(R Z6532 u64 64),Z2623,Z2623⟩,Z3506⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3787,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4860 u78 78) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,(R Z5791 u109 109),Z1937,Z1937⟩,⟨(R u117 Z2847 117),(R Z6928 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z322,Z4104,Z322,Z322⟩,⟨Z1179,(R Z5040 u112 112),Z1179,Z1179⟩,⟨(R u121 Z2125 121),(R Z6112 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3014 57),(R Z7256 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4404,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1502 32),(R Z5291 u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R Z6346 u16 16) u64 64),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3327,(R Z7577 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4706,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1698 65),Z5533,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2693 120),(R Z6586 u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3569⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3861,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1093,(R (R Z4887 u78 78) u112 112),Z1093,Z1093⟩,⟨Z1968,(R Z5831 u109 109),Z1968,Z1968⟩,⟨(R u120 Z2906 120),(R Z6981 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4194 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),Z5147,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2178,(R Z6176 u16 16),Z2178,Z2178⟩,⟨(R u124 Z3092 124),(R Z7339 u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4526 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1518,(R Z5339 u90 90),Z1518,Z1518⟩,⟨(R u47 Z2415 47),Z6406,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3382,(R Z7672 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z882,(R (R Z4761 u78 78) u112 112),Z882,Z882⟩,⟨Z1763,Z5576,Z1763,Z1763⟩,⟨(R u53 Z2735 53),(R Z6652 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,(R (R Z4799 u78 78) u91 91),Z966,Z966⟩,⟨(R u4 Z1833 4),Z5719,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2760 53),(R Z6727 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3982 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1125,(R Z4957 u91 91),Z1125,Z1125⟩,⟨Z2016,Z5990,Z2016,Z2016⟩,⟨(R u121 Z2935 121),Z7084,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4274 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1365,(R (R Z5201 u90 90) u112 112),Z1365,Z1365⟩,⟨(R Z2236 u111 111),Z6262,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3158,(R Z7439 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4602,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u32 Z1563 32),(R Z5422 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2576,(R Z6480 u46 46),Z2576,Z2576⟩,⟨Z3454,(R Z7764 u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3741,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4841 u78 78) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1877 53),(R (R Z5761 u109 109) u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2819 53),(R Z6835 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z277,(R Z4048 u78 78),Z277,Z277⟩,⟨Z1156,(R Z5013 u109 109),Z1156,Z1156⟩,⟨(R u120 Z2066 120),Z6058,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2956 57),(R Z7192 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z493,(R Z4346 u91 91),Z493,Z493⟩,⟨Z1478,Z5263,Z1478,Z1478⟩,⟨Z2270,(R Z6318 u16 16),Z2270,Z2270⟩,⟨(R Z3258 u111 111),(R (R (R Z7485 u16 16) u46 46) u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z734,(R Z4668 u112 112),Z734,Z734⟩,⟨(R u32 Z1611 32),(R Z5480 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2645,Z6544,Z2645,Z2645⟩,Z3533⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3799,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),(R (R Z4869 u78 78) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1952,(R Z5797 u112 112),Z1952,Z1952⟩,⟨(R u120 Z2893 120),(R Z6936 u16 16),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z330,(R Z4126 u90 90),Z330,Z330⟩,⟨Z1183,Z5056,Z1183,Z1183⟩,⟨Z2156,Z6126,Z2156,Z2156⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7294 u16 16),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4420,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1506,Z5302,Z1506,Z1506⟩,⟨(R u47 Z2403 47),Z6358,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3339,(R Z7593 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4740 u78 78),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1712,(R Z5543 u109 109),Z1712,Z1712⟩,⟨(R u120 Z2705 120),Z6602,(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3874,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1101,(R Z4896 u78 78),Z1101,Z1101⟩,⟨Z1972,(R Z5846 u112 112),Z1972,Z1972⟩,⟨(R u120 Z2910 120),(R Z7018 u46 46),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u68 Z373 68),Z4210,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),Z5156,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2186,Z6194,Z2186,Z2186⟩,⟨(R u124 Z3097 124),(R Z7361 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z609,Z4548,Z609,Z609⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5372 u90 90),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u47 Z2419 47),Z6418,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3388,(R Z7681 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z890,(R Z4773 u78 78),Z890,Z890⟩,⟨Z1788,(R Z5664 u109 109),Z1788,Z1788⟩,⟨(R u117 Z2739 117),(R Z6670 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R Z4804 u78 78) u91 91),Z970,Z970⟩,⟨(R u4 Z1838 4),(R (R Z5725 u109 109) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6764 u16 16),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z225,(R (R Z3990 u78 78) u91 91),Z225,Z225⟩,⟨Z1129,(R Z4961 u91 91),Z1129,Z1129⟩,⟨Z2026,Z6006,Z2026,Z2026⟩,⟨(R u121 Z2939 121),(R Z7117 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z446,(R Z4290 u90 90),Z446,Z446⟩,⟨(R u32 Z1400 32),(R Z5211 u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2240 u111 111),Z6274,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7444 u16 16),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z716,(R (R Z4624 u109 109) u112 112),Z716,Z716⟩,⟨Z1568,(R Z5430 u91 91),Z1568,Z1568⟩,⟨Z2598,Z6494,Z2598,Z2598⟩,⟨Z3489,(R Z7796 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3762,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4850 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),(R Z5769 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6859 u46 46),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z291,(R Z4061 u91 91),Z291,Z291⟩,⟨Z1163,(R Z5022 u112 112),Z1163,Z1163⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨(R u121 Z2977 121),(R (R Z7198 u16 16) u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z518,(R Z4368 u91 91),Z518,Z518⟩,⟨Z1487,Z5275,Z1487,Z1487⟩,⟨(R u124 Z2282 124),(R Z6326 u16 16),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3263 u111 111),(R Z7511 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z742,Z4674,Z742,Z742⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z5486 u91 91) u109 109),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2661,(R Z6556 u46 46),Z2661,Z2661⟩,Z3543⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3809,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),(R Z4875 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1959,Z5810,Z1959,Z1959⟩,⟨(R u120 Z2898 120),(R (R Z6942 u16 16) u46 46),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4158 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1211,(R Z5086 u90 90),Z1211,Z1211⟩,⟨Z2163,Z6142,Z2163,Z2163⟩,⟨(R u124 Z3083 124),(R Z7299 u16 16),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4506,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1510,(R (R (R Z5320 u90 90) u91 91) u112 112),Z1510,Z1510⟩,⟨(R u47 Z2407 47),Z6374,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3353,(R Z7611 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4752 u78 78) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1734,(R Z5552 u112 112),Z1734,Z1734⟩,⟨(R u124 (R u120 Z2710 120) 124),Z6622,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3878,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1108,Z4920,Z1108,Z1108⟩,⟨Z1976,Z5868,Z1976,Z1976⟩,⟨(R u57 Z2918 57),(R Z7053 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z384,(R Z4224 u109 109),Z384,Z384⟩,⟨Z1300,(R (R Z5165 u109 109) u112 112),Z1300,Z1300⟩,⟨(R u47 Z2194 47),Z6210,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u124 Z3101 124),(R (R Z7394 u46 46) u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z637,(R Z4560 u109 109),Z637,Z637⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R Z5383 u90 90) u112 112),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u47 Z2459 47),Z6430,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3415,Z7695,Z3415,Z3415⟩⟩,⟨⟨(R Z914 u90 90),(R Z4783 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1802,(R Z5673 u112 112),Z1802,Z1802⟩,⟨(R u117 Z2743 117),(R Z6676 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3671,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z935,(R (R Z4790 u78 78) u90 90),Z935,Z935⟩,⟨Z1817,Z5697,Z1817,Z1817⟩,⟨(R u117 Z2749 117),(R Z6696 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3883,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1117,(R Z4942 u90 90),Z1117,Z1117⟩,⟨(R u47 Z1986 47),Z5962,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2928 57),(R Z7072 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4250,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1313,(R Z5177 u112 112),Z1313,Z1313⟩,⟨(R u47 Z2207 47),(R Z6234 u16 16),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7414 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4586,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1556 32),(R (R Z5398 u90 90) u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6450,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,(R Z7740 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R (R Z4812 u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),(R Z5733 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2785 117),(R Z6788 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z250,(R (R Z4022 u78 78) u112 112),Z250,Z250⟩,⟨Z1136,Z4978,Z1136,Z1136⟩,⟨Z2052,(R Z6028 u64 64),Z2052,Z2052⟩,⟨(R u121 Z2944 121),(R Z7148 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z462,(R Z4312 u90 90),Z462,Z462⟩,⟨Z1469,(R Z5221 u91 91),Z1469,Z1469⟩,⟨Z2255,(R Z6298 u16 16),Z2255,Z2255⟩,⟨Z3204,(R (R Z7464 u16 16) u46 46),Z3204,Z3204⟩⟩,⟨⟨(R u47 Z721 47),(R Z4644 u109 109),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1599,(R Z5463 u91 91),Z1599,Z1599⟩,⟨Z2611,(R Z6518 u46 46),Z2611,Z2611⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3782,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R Z4857 u78 78),Z1023,Z1023⟩,⟨(R Z1919 u109 109),Z5788,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2844 117),(R Z6897 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z306,(R Z4092 u109 109),Z306,Z306⟩,⟨Z1176,(R Z5035 u109 109),Z1176,Z1176⟩,⟨(R u121 Z2117 121),(R Z6100 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3011 57),(R Z7237 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z541,Z4398,Z541,Z541⟩,⟨Z1499,(R (R Z5285 u109 109) u112 112),Z1499,Z1499⟩,⟨Z2391,(R (R Z6336 u16 16) u46 46),Z2391,Z2391⟩,⟨Z3317,(R Z7538 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z755 u111 111),Z4692,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u65 Z1689 65),(R Z5498 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,Z6570,Z2670,Z2670⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3837,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1087,(R (R Z4882 u78 78) u109 109),Z1087,Z1087⟩,⟨Z1965,(R (R Z5822 u109 109) u112 112),Z1965,Z1965⟩,⟨(R u120 Z2903 120),Z6972,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u4 Z353 4),Z4186,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1224 120),Z5137,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2175,(R Z6166 u64 64),Z2175,Z2175⟩,⟨(R u124 Z3089 124),(R Z7305 u16 16),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4520,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1515 32),(R (R Z5333 u90 90) u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u47 Z2412 47),(R Z6398 u64 64),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3373,(R Z7656 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z859,(R Z4758 u78 78),Z859,Z859⟩,⟨Z1760,(R Z5567 u112 112),Z1760,Z1760⟩,⟨(R u53 Z2726 53),(R Z6638 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z950,(R (R Z4794 u78 78) u90 90),Z950,Z950⟩,⟨(R u4 Z1827 4),Z5716,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,(R Z6712 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z207 65),(R Z3911 u90 90),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1122,(R Z4951 u90 90),Z1122,Z1122⟩,⟨Z2009,Z5978,Z2009,Z2009⟩,⟨(R u121 Z2932 121),(R Z7077 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4260 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z5192,Z1358,Z1358⟩,⟨Z2225,Z6246,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7430 u16 16) u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z658,(R Z4592 u109 109),Z658,Z658⟩,⟨(R u32 Z1560 32),(R Z5407 u90 90),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2560,Z6470,Z2560,Z2560⟩,⟨Z3445,(R Z7758 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z4820 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),Z5746,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2789 117),(R Z6805 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z270,(R Z4045 u78 78),Z270,Z270⟩,⟨Z1151,(R Z5004 u109 109),Z1151,Z1151⟩,⟨(R u120 Z2059 120),(R Z6042 u16 16),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2953 57),(R Z7184 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4330 u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1474,Z5234,Z1474,Z1474⟩,⟨(R Z2266 u60 60),(R Z6312 u16 16),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3209,(R (R Z7479 u16 16) u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u47 Z725 47),(R Z4650 u112 112),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5472 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2634,Z6534,Z2634,Z2634⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3789,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4861 u78 78) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1945 u46 46),(R Z5794 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2848 117),(R Z6933 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z327,Z4118,Z327,Z327⟩,⟨Z1180,(R Z5041 u112 112),Z1180,Z1180⟩,⟨Z2136,Z6114,Z2136,Z2136⟩,⟨(R u57 Z3015 57),(R Z7261 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4414,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1503 32),(R Z5293 u112 112),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R Z6348 u16 16) u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3331,Z7580,Z3331,Z3331⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4708,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u65 Z1700 65),(R Z5534 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2694 124),(R Z6588 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3866,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1097,(R (R Z4888 u78 78) u112 112),Z1097,Z1097⟩,⟨Z1969,(R Z5837 u109 109),Z1969,Z1969⟩,⟨(R u120 Z2907 120),(R Z6997 u46 46),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4196 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),(R Z5149 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,Z6182,Z2180,Z2180⟩,⟨(R u124 Z3094 124),(R Z7342 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z599,(R Z4528 u112 112),Z599,Z599⟩,⟨Z1519,(R Z5362 u90 90),Z1519,Z1519⟩,⟨(R u47 Z2416 47),Z6410,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3384,(R Z7674 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z885,(R Z4766 u78 78),Z885,Z885⟩,⟨Z1764,Z5580,Z1764,Z1764⟩,⟨(R u53 Z2736 53),Z6654,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u91 91),(R (R Z4801 u78 78) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1834 4),Z5720,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),(R Z6733 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z3986 u78 78) u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1126,(R (R Z4958 u91 91) u109 109),Z1126,Z1126⟩,⟨Z2022,Z5994,Z2022,Z2022⟩,⟨(R u121 Z2936 121),Z7085,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4278 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1394,(R Z5207 u90 90),Z1394,Z1394⟩,⟨(R Z2237 u111 111),Z6266,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7440 u16 16) u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z4618,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1564,(R (R Z5423 u91 91) u109 109),Z1564,Z1564⟩,⟨Z2581,Z6486,Z2581,Z2581⟩,⟨Z3456,(R (R Z7765 u46 46) u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3750,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4843 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),(R Z5766 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2820 53),(R Z6844 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4050,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1158,(R Z5014 u112 112),Z1158,Z1158⟩,⟨(R u120 Z2068 120),Z6066,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7193 u16 16),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z514,(R Z4350 u91 91),Z514,Z514⟩,⟨Z1479,Z5267,Z1479,Z1479⟩,⟨(R u124 Z2271 124),(R Z6320 u16 16),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3259,Z7490,Z3259,Z3259⟩⟩,⟨⟨Z736,(R Z4670 u112 112),Z736,Z736⟩,⟨(R u32 Z1617 32),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2649,Z6546,Z2649,Z2649⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3801,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),(R Z4870 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,(R Z5800 u112 112),Z1954,Z1954⟩,⟨(R u120 Z2894 120),(R Z6937 u16 16),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z332,(R Z4130 u91 91),Z332,Z332⟩,⟨(R u32 Z1184 32),Z5072,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2157 u46 46),Z6130,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3036 121),(R Z7296 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4474,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1507,Z5312,Z1507,Z1507⟩,⟨(R u47 Z2404 47),Z6362,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3341,(R Z7596 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4743 u78 78) u109 109),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1718,(R Z5544 u112 112),Z1718,Z1718⟩,⟨(R u124 Z2706 124),Z6606,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3579⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3875,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1102,(R Z4897 u78 78),Z1102,Z1102⟩,⟨Z1973,(R Z5852 u112 112),Z1973,Z1973⟩,⟨(R u120 Z2911 120),(R Z7023 u46 46),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4214,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R Z5157 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,Z6198,Z2187,Z2187⟩,⟨(R u124 Z3098 124),(R Z7366 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z615,Z4550,Z615,Z615⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5375 u90 90) u112 112),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u47 Z2420 47),Z6422,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3390,(R (R Z7684 u46 46) u64 64),Z3390,Z3390⟩⟩,⟨⟨Z891,(R Z4775 u78 78),Z891,Z891⟩,⟨Z1789,(R Z5665 u112 112),Z1789,Z1789⟩,⟨(R u117 Z2740 117),(R Z6672 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R Z5727 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6783 u16 16),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z228,(R Z4008 u78 78),Z228,Z228⟩,⟨Z1130,(R Z4964 u91 91),Z1130,Z1130⟩,⟨(R Z2027 u111 111),Z6010,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2940 121),(R Z7124 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z450,(R Z4294 u90 90),Z450,Z450⟩,⟨(R Z1418 u60 60),(R (R Z5214 u91 91) u109 109),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2241 u111 111),(R Z6278 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3183 u46 46),(R (R Z7449 u16 16) u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z717,(R Z4626 u109 109),Z717,Z717⟩,⟨Z1571,(R (R Z5447 u91 91) u112 112),Z1571,Z1571⟩,⟨Z2602,Z6498,Z2602,Z2602⟩,⟨Z3493,(R Z7819 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4851 u78 78) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),(R Z5772 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6870 u46 46),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z301,Z4068,Z301,Z301⟩,⟨Z1165,Z5028,Z1165,Z1165⟩,⟨(R u57 Z2086 57),Z6080,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2978 121),(R Z7200 u16 16),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z523,Z4374,Z523,Z523⟩,⟨Z1495,Z5276,Z1495,Z1495⟩,⟨(R u124 Z2284 124),(R Z6328 u16 16),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3291 124),Z7514,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z745,Z4686,Z745,Z745⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z5487 u91 91) u109 109),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2663,Z6562,Z2663,Z2663⟩,Z3545⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3823,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1961,Z5816,Z1961,Z1961⟩,⟨(R u120 Z2899 120),(R Z6944 u16 16),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4162 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1212 120),(R Z5087 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2164,Z6146,Z2164,Z2164⟩,⟨(R u124 Z3084 124),(R Z7300 u16 16),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4510,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1511 32),(R (R Z5322 u90 90) u91 91),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u47 Z2408 47),Z6378,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3355,(R Z7619 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4753 u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1738,Z5558,Z1738,Z1738⟩,⟨(R u53 Z2721 53),(R Z6626 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3879,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1110,(R Z4930 u112 112),Z1110,Z1110⟩,⟨Z1977,Z5903,Z1977,Z1977⟩,⟨(R u57 Z2920 57),(R Z7064 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z387,(R Z4226 u112 112),Z387,Z387⟩,⟨Z1302,(R Z5166 u109 109),Z1302,Z1302⟩,⟨(R u47 Z2195 47),Z6212,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u124 Z3102 124),(R Z7401 u16 16),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z639,(R Z4562 u112 112),Z639,Z639⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5389 u90 90),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6434 u46 46),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3417,(R Z7696 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z4784 u78 78) u90 90) u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1808,Z5679,Z1808,Z1808⟩,⟨(R u117 Z2744 117),Z6682,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3674,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,(R (R (R Z4791 u78 78) u90 90) u109 109),Z938,Z938⟩,⟨Z1818,Z5707,Z1818,Z1818⟩,⟨(R u117 Z2750 117),(R (R Z6698 u46 46) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3884,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1118,(R (R Z4944 u90 90) u109 109),Z1118,Z1118⟩,⟨(R u47 Z1995 47),Z5966,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2929 57),(R Z7073 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4252,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1346,Z5181,Z1346,Z1346⟩,⟨Z2217,(R Z6236 u16 16),Z2217,Z2217⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7419 u16 16) u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4587,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1557 32),(R (R Z5401 u90 90) u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6458,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3428,(R Z7744 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R Z4817 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),(R Z5736 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2786 117),(R (R Z6789 u16 16) u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z251,(R (R Z4023 u78 78) u112 112),Z251,Z251⟩,⟨Z1137,(R Z4995 u112 112),Z1137,Z1137⟩,⟨(R Z2053 u56 56),Z6030,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2945 121),(R Z7159 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z464,(R Z4314 u91 91),Z464,Z464⟩,⟨Z1470,Z5224,Z1470,Z1470⟩,⟨(R Z2263 u60 60),(R Z6302 u16 16),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3205,(R (R Z7470 u16 16) u46 46),Z3205,Z3205⟩⟩,⟨⟨Z722,(R Z4646 u109 109),Z722,Z722⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5465 u91 91) u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2613,Z6526,Z2613,Z2613⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3783,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4858 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,(R (R Z5789 u109 109) u112 112),Z1924,Z1924⟩,⟨(R u117 Z2845 117),(R Z6902 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z316,(R Z4096 u112 112),Z316,Z316⟩,⟨Z1177,(R Z5036 u112 112),Z1177,Z1177⟩,⟨(R u121 Z2119 121),Z6106,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3012 57),(R Z7244 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4400,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1500,(R Z5287 u109 109),Z1500,Z1500⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z6342 u16 16),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3319,Z7568,Z3319,Z3319⟩⟩,⟨⟨(R Z756 u111 111),Z4702,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u65 Z1692 65),(R Z5502 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2691 u56 56) u60 60),Z6578,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3841,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1088,(R (R Z4883 u78 78) u112 112),Z1088,Z1088⟩,⟨Z1966,(R Z5827 u109 109),Z1966,Z1966⟩,⟨(R u120 Z2904 120),Z6976,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z361 68),Z4188,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1229 u96 96),(R Z5140 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2176,Z6170,Z2176,Z2176⟩,⟨(R u124 Z3090 124),(R (R Z7306 u16 16) u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4522 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1516 32),(R Z5334 u90 90),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u47 Z2413 47),(R Z6400 u64 64),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3375,(R Z7659 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z864,(R Z4759 u78 78),Z864,Z864⟩,⟨Z1761,(R Z5571 u112 112),Z1761,Z1761⟩,⟨(R u53 Z2729 53),Z6646,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z956,(R (R Z4797 u78 78) u90 90),Z956,Z956⟩,⟨(R u4 Z1828 4),(R Z5717 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2758 53),(R Z6716 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3974 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1123,(R Z4952 u91 91),Z1123,Z1123⟩,⟨Z2010,Z5982,Z2010,Z2010⟩,⟨(R u121 Z2933 121),(R (R Z7078 u16 16) u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4266 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1363,(R (R Z5193 u90 90) u91 91),Z1363,Z1363⟩,⟨Z2230,Z6250,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7432 u16 16),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z660,(R Z4594 u112 112),Z660,Z660⟩,⟨(R u32 Z1561 32),(R Z5411 u90 90),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2573,Z6474,Z2573,Z2573⟩,⟨Z3446,(R Z7759 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3738,Z35,Z35⟩,⟨(R u4 Z990 4),(R Z4824 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z5752,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2817 53),(R Z6825 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4046 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1153,(R Z5005 u112 112),Z1153,Z1153⟩,⟨Z2060,Z6050,Z2060,Z2060⟩,⟨(R u57 Z2954 57),(R Z7189 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4334 u91 91),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1475,(R Z5260 u109 109),Z1475,Z1475⟩,⟨(R Z2267 u60 60),(R Z6314 u16 16),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3211,(R (R Z7482 u16 16) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z732,(R Z4652 u112 112),Z732,Z732⟩,⟨(R u32 Z1607 32),(R (R Z5473 u91 91) u109 109),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2635,Z6536,Z2635,Z2635⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3792,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4867 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1949 u46 46),(R Z5795 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2890 120),(R Z6934 u16 16),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z328,Z4120,Z328,Z328⟩,⟨Z1181,Z5045,Z1181,Z1181⟩,⟨Z2145,Z6118,Z2145,Z2145⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7279 u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4416,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1504 32),(R Z5296 u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2400 u78 78) u112 112),Z6350,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3333,(R Z7584 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z4730,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1703 65),(R Z5535 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6594,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3868,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1098,(R Z4892 u78 78),Z1098,Z1098⟩,⟨Z1970,(R Z5842 u112 112),Z1970,Z1970⟩,⟨(R u120 Z2908 120),(R Z7000 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u68 Z371 68),Z4198,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1253 57),(R Z5150 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2183,Z6186,Z2183,Z2183⟩,⟨(R u124 Z3095 124),(R Z7349 u46 46),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z602,Z4530,Z602,Z602⟩,⟨Z1520,(R (R Z5365 u90 90) u109 109),Z1520,Z1520⟩,⟨(R u47 Z2417 47),Z6412,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3385,(R Z7677 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z887,(R Z4767 u78 78),Z887,Z887⟩,⟨Z1765,Z5586,Z1765,Z1765⟩,⟨(R u117 Z2737 117),(R Z6658 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u91 91),(R (R Z4802 u78 78) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1836 4),Z5723,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),Z6740,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z3987 u78 78) u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1127,(R (R Z4959 u91 91) u112 112),Z1127,Z1127⟩,⟨(R Z2024 u111 111),Z5998,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2937 121),(R Z7094 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z436,(R (R Z4282 u90 90) u109 109),Z436,Z436⟩,⟨(R u32 Z1395 32),(R Z5208 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2238 u111 111),Z6270,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3180 u64 64),(R Z7442 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4620,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1565,(R (R Z5424 u91 91) u112 112),Z1565,Z1565⟩,⟨Z2582,(R Z6490 u64 64),Z2582,Z2582⟩,⟨Z3458,(R Z7768 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3756,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4848 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1881 53),(R Z5767 u109 109),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2821 53),(R Z6847 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4054,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1160,Z5020,Z1160,Z1160⟩,⟨(R u120 Z2072 120),Z6070,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7195 u16 16),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z515,(R Z4362 u91 91),Z515,Z515⟩,⟨Z1481,(R Z5269 u109 109),Z1481,Z1481⟩,⟨(R u124 Z2276 124),(R Z6322 u16 16),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3260 u111 111),Z7492,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z737,(R Z4671 u112 112),Z737,Z737⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5482 u91 91) u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2658,Z6550,Z2658,Z2658⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3803,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),(R Z4871 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1955,(R Z5801 u112 112),Z1955,Z1955⟩,⟨(R u120 Z2895 120),(R Z6939 u16 16),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z333,Z4134,Z333,Z333⟩,⟨(R Z1205 u56 56),(R Z5074 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2159 u46 46),Z6134,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3037 121),(R Z7297 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4490,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1508,(R (R Z5313 u90 90) u91 91),Z1508,Z1508⟩,⟨(R u47 Z2405 47),Z6366,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3351,Z7597,Z3351,Z3351⟩⟩,⟨⟨Z811,(R (R Z4744 u78 78) u112 112),Z811,Z811⟩,⟨Z1724,Z5549,Z1724,Z1724⟩,⟨(R u124 Z2707 124),Z6610,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3581⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3876,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1104,(R Z4903 u78 78),Z1104,Z1104⟩,⟨Z1974,Z5856,Z1974,Z1974⟩,⟨(R u57 Z2914 57),(R (R Z7033 u46 46) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4220,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5158 u112 112),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2189,Z6202,Z2189,Z2189⟩,⟨(R u124 Z3099 124),(R Z7373 u46 46),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z620,Z4552,Z620,Z620⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5381 u90 90),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u47 Z2421 47),Z6426,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3412,(R Z7687 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4776 u78 78) u109 109),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1790,Z5671,Z1790,Z1790⟩,⟨(R u117 Z2741 117),(R Z6673 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3725,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),(R Z5730 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6784 u16 16),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z243,(R Z4010 u78 78),Z243,Z243⟩,⟨Z1132,(R Z4965 u91 91),Z1132,Z1132⟩,⟨(R Z2028 u111 111),(R Z6014 u46 46),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2941 121),(R Z7133 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z452,(R Z4306 u90 90),Z452,Z452⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R Z5215 u91 91) u112 112),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2242,Z6286,Z2242,Z2242⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7452 u16 16) u64 64),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4628 u109 109),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1593,(R Z5453 u91 91),Z1593,Z1593⟩,⟨Z2607,Z6502,Z2607,Z2607⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3775,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4852 u78 78) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),(R Z5773 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6874 u46 46),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z302,Z4080,Z302,Z302⟩,⟨Z1169,(R (R Z5029 u109 109) u112 112),Z1169,Z1169⟩,⟨(R u57 Z2089 57),(R Z6086 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2980 121),(R (R Z7201 u16 16) u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z526,(R Z4390 u109 109),Z526,Z526⟩,⟨Z1496,(R Z5277 u109 109),Z1496,Z1496⟩,⟨(R Z2290 u112 112),(R Z6330 u16 16),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R u120 Z3292 120),Z7515,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z748,Z4688,Z748,Z748⟩,⟨Z1659,(R (R Z5488 u91 91) u112 112),Z1659,Z1659⟩,⟨Z2665,Z6564,Z2665,Z2665⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3830,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1067 117),(R (R Z4877 u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1962,(R (R Z5817 u109 109) u112 112),Z1962,Z1962⟩,⟨(R u120 Z2900 120),(R (R Z6945 u16 16) u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z341 4),Z4166,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u120 Z1215 120),(R Z5101 u91 91),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2166,Z6150,Z2166,Z2166⟩,⟨(R u124 Z3085 124),(R Z7301 u16 16),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4512,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1512 32),(R (R Z5325 u90 90) u91 91),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u47 Z2409 47),Z6382,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3357,(R Z7642 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z843 65),(R Z4754 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R (R Z5559 u109 109) u112 112),Z1743,Z1743⟩,⟨(R u53 Z2722 53),(R Z6628 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3591⟩⟩,⟨⟨⟨Z175,Z3880,Z175,Z175⟩,⟨Z1113,Z4936,Z1113,Z1113⟩,⟨(R u47 Z1982 47),Z5935,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2921 57),(R Z7067 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4230,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1305,(R Z5171 u109 109),Z1305,Z1305⟩,⟨(R u47 Z2196 47),Z6214,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u124 Z3103 124),(R (R Z7407 u16 16) u46 46),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4564 u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1553,(R (R (R Z5390 u90 90) u109 109) u112 112),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6442,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,(R Z7701 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R Z916 u90 90),(R (R Z4785 u78 78) u90 90),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1813,(R (R Z5680 u109 109) u112 112),Z1813,Z1813⟩,⟨(R u117 Z2745 117),(R Z6686 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,(R (R (R Z4792 u78 78) u90 90) u112 112),Z940,Z940⟩,⟨(R u4 Z1822 4),(R Z5709 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),(R (R Z6700 u46 46) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3885,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1119,(R (R Z4945 u90 90) u112 112),Z1119,Z1119⟩,⟨Z2004,(R Z5970 u16 16),Z2004,Z2004⟩,⟨(R u121 Z2930 121),(R Z7074 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4254 u90 90) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1347,Z5182,Z1347,Z1347⟩,⟨Z2219,Z6238,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7423 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4588,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1558 32),(R (R Z5402 u90 90) u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6462,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3430,(R Z7747 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R (R Z4818 u78 78) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),(R Z5737 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2787 117),(R (R Z6792 u16 16) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z254,(R (R Z4024 u78 78) u112 112),Z254,Z254⟩,⟨Z1139,Z5001,Z1139,Z1139⟩,⟨(R Z2055 u56 56),Z6034,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2951 57),(R (R Z7169 u46 46) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z470,(R Z4322 u91 91),Z470,Z470⟩,⟨Z1471,(R Z5227 u109 109),Z1471,Z1471⟩,⟨Z2264,(R Z6306 u16 16),Z2264,Z2264⟩,⟨Z3206,(R (R Z7475 u16 16) u46 46),Z3206,Z3206⟩⟩,⟨⟨(R u47 Z723 47),(R Z4647 u109 109),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5466 u91 91) u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2618,(R Z6530 u64 64),Z2618,Z2618⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3786,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4859 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1931,(R Z5790 u109 109),Z1931,Z1931⟩,⟨(R u117 Z2846 117),(R Z6917 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z317,Z4102,Z317,Z317⟩,⟨Z1178,(R Z5037 u112 112),Z1178,Z1178⟩,⟨(R u121 Z2123 121),(R Z6110 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),(R Z7253 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4402,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1501 32),(R Z5290 u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z6344 u16 16),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3323,(R Z7574 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R Z757 u111 111),Z4704,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1694 65),(R Z5508 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2692 u56 56) u60 60),Z6580,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3854,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1090,(R (R Z4884 u78 78) u112 112),Z1090,Z1090⟩,⟨Z1967,(R Z5830 u109 109),Z1967,Z1967⟩,⟨(R u120 Z2905 120),(R Z6978 u46 46),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4190 u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),(R Z5141 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2177,(R Z6174 u16 16),Z2177,Z2177⟩,⟨(R u124 Z3091 124),(R Z7328 u46 46),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4524 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1517,(R Z5338 u90 90),Z1517,Z1517⟩,⟨(R u47 Z2414 47),Z6402,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3376,(R Z7666 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z879,(R (R Z4760 u78 78) u109 109),Z879,Z879⟩,⟨Z1762,Z5575,Z1762,Z1762⟩,⟨(R u53 Z2732 53),(R Z6650 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u91 91),(R (R Z4798 u78 78) u90 90),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1831 4),(R Z5718 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),Z6719,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3978 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1124,(R Z4955 u91 91),Z1124,Z1124⟩,⟨Z2013,Z5986,Z2013,Z2013⟩,⟨(R u121 Z2934 121),(R (R Z7081 u16 16) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4270 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1364,(R Z5198 u90 90),Z1364,Z1364⟩,⟨Z2235,Z6258,Z2235,Z2235⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7433 u16 16) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z669,(R Z4596 u112 112),Z669,Z669⟩,⟨(R u32 Z1562 32),(R Z5417 u90 90),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2575,(R Z6478 u46 46),Z2575,Z2575⟩,⟨Z3451,(R Z7762 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3739,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R Z4825 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R Z5754 u112 112),Z1871,Z1871⟩,⟨(R u53 Z2818 53),(R Z6828 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4047 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1154,Z5011,Z1154,Z1154⟩,⟨(R u120 Z2062 120),Z6054,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2955 57),(R Z7191 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4340 u91 91) u109 109),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1476,(R Z5261 u112 112),Z1476,Z1476⟩,⟨(R Z2268 u60 60),(R Z6316 u16 16),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3233 u64 64),(R (R Z7484 u16 16) u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z733,(R Z4666 u112 112),Z733,Z733⟩,⟨(R u32 Z1608 32),(R (R Z5474 u91 91) u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2639,Z6538,Z2639,Z2639⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3794,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1043 53),(R (R Z4868 u78 78) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1951,(R Z5796 u112 112),Z1951,Z1951⟩,⟨(R u120 Z2892 120),(R Z6935 u16 16),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z329,Z4122,Z329,Z329⟩,⟨Z1182,Z5046,Z1182,Z1182⟩,⟨Z2151,Z6122,Z2151,Z2151⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7289 u46 46) u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4418,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1505,(R Z5297 u112 112),Z1505,Z1505⟩,⟨(R u47 Z2402 47),Z6354,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3337,Z7586,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z4732,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1706,Z5541,Z1706,Z1706⟩,⟨(R u124 (R u120 Z2703 120) 124),(R Z6598 u64 64),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3873,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1100,(R Z4893 u78 78),Z1100,Z1100⟩,⟨Z1971,(R Z5845 u112 112),Z1971,Z1971⟩,⟨(R u120 Z2909 120),(R Z7005 u46 46),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u68 Z372 68),Z4206,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1254 57),Z5155,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2185,Z6190,Z2185,Z2185⟩,⟨(R u124 Z3096 124),(R Z7358 u46 46),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z603,Z4532,Z603,Z603⟩,⟨Z1535,(R (R Z5366 u90 90) u112 112),Z1535,Z1535⟩,⟨(R u47 Z2418 47),Z6414,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3386,(R Z7678 u46 46),Z3386,Z3386⟩⟩,⟨⟨Z888,(R (R Z4769 u78 78) u91 91),Z888,Z888⟩,⟨Z1787,(R Z5656 u112 112),Z1787,Z1787⟩,⟨(R u117 Z2738 117),Z6666,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u91 91),(R (R Z4803 u78 78) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1837 4),Z5724,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),(R Z6760 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z3988 u78 78) u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1128,(R Z4960 u91 91),Z1128,Z1128⟩,⟨(R Z2025 u111 111),Z6002,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2938 121),(R Z7114 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z440,(R (R Z4286 u90 90) u112 112),Z440,Z440⟩,⟨Z1396,(R Z5210 u91 91),Z1396,Z1396⟩,⟨Z2239,Z6272,Z2239,Z2239⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7443 u16 16) u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z705,(R (R Z4622 u109 109) u112 112),Z705,Z705⟩,⟨Z1566,(R Z5429 u91 91),Z1566,Z1566⟩,⟨Z2585,(R Z6492 u64 64),Z2585,Z2585⟩,⟨Z3488,(R Z7775 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3759,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4849 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),(R Z5768 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2822 53),(R Z6852 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z281,(R Z4060 u90 90),Z281,Z281⟩,⟨Z1161,(R Z5021 u109 109),Z1161,Z1161⟩,⟨(R Z2078 u112 112),Z6074,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z7197 u16 16),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨Z517,(R Z4366 u91 91),Z517,Z517⟩,⟨Z1484,(R Z5270 u112 112),Z1484,Z1484⟩,⟨(R u124 Z2278 124),(R Z6324 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3261 u111 111),(R Z7500 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z739,(R Z4672 u112 112),Z739,Z739⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R Z5483 u91 91) u109 109),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2660,(R Z6554 u46 46),Z2660,Z2660⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3806,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),(R Z4874 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1957,Z5806,Z1957,Z1957⟩,⟨(R u120 Z2897 120),(R Z6940 u16 16),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z334,Z4142,Z334,Z334⟩,⟨Z1209,(R Z5082 u90 90),Z1209,Z1209⟩,⟨(R Z2161 u46 46),Z6138,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3039 121),(R Z7298 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4494,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1509,(R (R Z5317 u90 90) u91 91),Z1509,Z1509⟩,⟨(R u47 Z2406 47),Z6370,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3352,(R Z7601 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),(R Z4750 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,(R Z5551 u109 109),Z1729,Z1729⟩,⟨(R u124 (R u120 Z2709 120) 124),(R Z6614 u46 46),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3877,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1105,(R Z4914 u112 112),Z1105,Z1105⟩,⟨Z1975,Z5862,Z1975,Z1975⟩,⟨(R u57 Z2917 57),(R Z7038 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4222 u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1299,Z5164,Z1299,Z1299⟩,⟨(R u47 Z2190 47),Z6206,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u124 Z3100 124),(R Z7384 u46 46),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z621,(R Z4558 u109 109),Z621,Z621⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5382 u90 90) u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u47 Z2426 47),Z6428,(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3413,(R Z7693 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z913,(R (R Z4777 u78 78) u112 112),Z913,Z913⟩,⟨Z1796,(R Z5672 u109 109),Z1796,Z1796⟩,⟨(R u117 Z2742 117),(R Z6674 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3726,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R (R Z4808 u78 78) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),(R Z5731 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6785 u16 16),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z248,(R (R Z4018 u78 78) u109 109),Z248,Z248⟩,⟨Z1134,Z4968,Z1134,Z1134⟩,⟨(R Z2029 u111 111),Z6022,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2942 121),(R Z7136 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z459,(R Z4308 u90 90),Z459,Z459⟩,⟨Z1447,(R Z5216 u91 91),Z1447,Z1447⟩,⟨Z2243,(R Z6294 u16 16),Z2243,Z2243⟩,⟨Z3196,(R (R Z7457 u16 16) u46 46),Z3196,Z3196⟩⟩,⟨⟨Z719,(R Z4632 u109 109),Z719,Z719⟩,⟨Z1594,(R (R Z5456 u91 91) u109 109),Z1594,Z1594⟩,⟨Z2608,Z6510,Z2608,Z2608⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3778,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4853 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1909 117),Z5778,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z6880 u46 46) u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z303,Z4082,Z303,Z303⟩,⟨Z1172,(R Z5031 u109 109),Z1172,Z1172⟩,⟨(R u57 Z2095 57),(R Z6088 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2999,(R Z7223 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z532,(R Z4392 u109 109),Z532,Z532⟩,⟨Z1497,(R Z5278 u112 112),Z1497,Z1497⟩,⟨(R u47 Z2310 47),(R Z6332 u16 16),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7527 u46 46),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R Z753 u111 111),Z4690,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u1 Z1663 1),(R (R Z5492 u91 91) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,(R Z6566 u64 64),Z2666,Z2666⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3833,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R (R Z4878 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,(R (R Z5818 u109 109) u112 112),Z1963,Z1963⟩,⟨(R u120 Z2901 120),Z6961,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z346 4),Z4170,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 Z1218 120),Z5109,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2173,(R Z6154 u46 46),Z2173,Z2173⟩,⟨(R u124 Z3086 124),(R Z7302 u16 16),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4514,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1513 32),(R (R Z5326 u90 90) u91 91),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u47 Z2410 47),(R Z6386 u46 46),(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3359,(R Z7648 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),(R Z4756 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1749,(R Z5561 u109 109),Z1749,Z1749⟩,⟨(R u53 Z2724 53),Z6630,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3881,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1114,(R (R Z4937 u90 90) u91 91),Z1114,Z1114⟩,⟨Z1984,Z5954,Z1984,Z1984⟩,⟨(R u57 Z2922 57),(R Z7068 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4234,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1310,(R Z5172 u112 112),Z1310,Z1310⟩,⟨Z2198,(R Z6218 u46 46),Z2198,Z2198⟩,⟨(R u124 Z3104 124),(R (R Z7410 u16 16) u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4566,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1554 32),(R (R Z5395 u90 90) u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6446 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,(R Z7719 u46 46),Z3424,Z3424⟩⟩,⟨⟨Z917,(R (R Z4787 u78 78) u90 90),Z917,Z917⟩,⟨Z1814,(R Z5686 u109 109),Z1814,Z1814⟩,⟨(R u117 Z2747 117),(R Z6688 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29034 ok29034)
