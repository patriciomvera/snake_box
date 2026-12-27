import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s33036 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195163) (lf 7969849224932702535736) (lf 90117)) (node (lf 15503515811) (lf 125351037140997) (lf 15503515811) (lf 15503515811)) (node (lf 97322144410151951708749891) (lf 1008908578629353530) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709890961617) (lf 5903633720499123699724) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1646745) (lf 3490133) (lf 1646745) (lf 1646745)) (node (lf 103915460010125) (lf 11677859886) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679563) (lf 1144039658134208596) (lf 1679563) (lf 1679563)) (node (lf 136904835915945) (lf 7305658328797149446158) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11879456909) (lf 3441023) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 136354475212896) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192721) (lf 1022438071222370318) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 7969840197942238478356) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214813709) (lf 1035922481221517356) (lf 2214813709) (lf 2214813709)) (node (lf 94905178124558541550600218) (lf 9298086850338686091310) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882073) (lf 1022418282294476848) (lf 66526426882073) (lf 66526426882073)) (node (lf 136904768684216) (lf 101165807632416) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1138823) (lf 3375405) (lf 120958896275516) (lf 1138823)) (node (lf 12416524455) (lf 1135024762768031830) (lf 12416524455) (lf 12416524455)) (node (lf 918844288368394372) (lf 112157702914124) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859747) (lf 7010483400919983849484) (lf 1859747) (lf 1859747))) (node (node (lf 11476885643) (lf 3408225) (lf 11476885643) (lf 11476885643)) (node (lf 91276186993368266130636814) (lf 112162668904506) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939107644646129676) (lf 1117010363386036310) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 614443) (lf 7674728318260832927758) (lf 614443) (lf 614443))) (node (node (lf 14161207443) (lf 13825064965) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995749) (lf 139654620758136) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008921229187940496) (lf 1022438071625023508) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 679987) (lf 127553281785876) (lf 679987) (lf 679987))) (node (node (lf 6241296397) (lf 1035923580733145134) (lf 6241296397) (lf 6241296397)) (node (lf 4094124085) (lf 9371981913024715604014) (lf 4094124085) (lf 4094124085)) (node (lf 1117015867454570648) (lf 1022425979681292348) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 139104060407996) (lf 120957017227296) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1351813) (lf 3473723) (lf 8560226106682844512324) (lf 1351813)) (node (lf 11611234467) (lf 1117019160351539302) (lf 11611234467) (lf 11611234467)) (node (lf 7896134315035445444742) (lf 9298194953222417596492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074083391570215076) (lf 7010609501709550452748) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918828891648401540) (lf 3506539) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715651750) (lf 126457528238156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 9372063007504822370404) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194637) (lf 7010456383720266088468) (lf 7584194637) (lf 7584194637))) (node (node (lf 118207768879251) (lf 15435874309) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416606359) (lf 918828889500385324) (lf 12416606359) (lf 12416606359)) (node (lf 48933972254741) (lf 1022413882771505178) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566517) (lf 10067099670) (lf 8389566517) (lf 8389566517))) (node (node (lf 123156108083344) (lf 1135006071070359604) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021037) (lf 8486511179185817124916) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725987057741) (lf 124808529166416) (lf 68725987057741) (lf 68725987057741)) (node (lf 3326211) (lf 101166210285606) (lf 3326211) (lf 3326211)))) (node (node (node (lf 335889) (lf 3293511) (lf 120960238452816) (lf 335889)) (node (lf 90671650296583557193433100) (lf 123156845821996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13490512069) (lf 9371954909019137376334) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243941) (lf 9396011020) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 97318524526761) (lf 15301640276) (lf 97318524526761) (lf 97318524526761)) (node (lf 1071971074416656582) (lf 1022425976460066828) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7584211047) (lf 8117306064141126238228) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805780631) (lf 17046683655) (lf 10805780631) (lf 10805780631)) (node (lf 8120639541) (lf 1135001672419770412) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151126) (lf 1022425977802244128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 114359544709146) (lf 7986798679) (lf 7986798679))) (node (node (lf 99517413499043) (lf 1026932874152804428) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228358201) (lf 8265060181606887161914) (lf 4228358201) (lf 4228358201)) (node (lf 1576312652513853518) (lf 7674485122781442850828) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3211535) (lf 8560145030894435418160) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 155655) (lf 3522845) (lf 118759604551736) (lf 155655)) (node (lf 2751782949) (lf 8926396500) (lf 2751782949) (lf 2751782949)) (node (lf 13624729795) (lf 1026922977138868282) (lf 13624729795) (lf 13624729795)) (node (lf 123709823844560) (lf 6936669403027247153164) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1006739467) (lf 3178841) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 102266661453876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197963) (lf 136347495825492) (lf 13893197963) (lf 13893197963)) (node (lf 1117020816129425576) (lf 7305703364793423233038) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14027202705) (lf 11543814188) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 15301738596) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461164236816) (lf 1022401787740766228) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510795824) (lf 104463537258516) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 4093861909) (lf 1144008871808172037) (lf 4093861909) (lf 4093861909)) (node (lf 103916399583387) (lf 95665028497454) (lf 103916399583387) (lf 103916399583387)) (node (lf 103971162662587912732344344) (lf 1022431476434206768) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072701) (lf 8117414157129253093408) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3522861) (lf 108864402407486) (lf 1597579)) (node (lf 15637749925) (lf 1135030260326170720) (lf 15637749925) (lf 15637749925)) (node (lf 1026932878649892996) (lf 963882477960216652) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304280612) (lf 87970325725196) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5167489035) (lf 3375461) (lf 5167489035) (lf 5167489035)) (node (lf 91277957943850287122137102) (lf 123157785346106) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510062301381) (lf 1026943867859796064) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941707) (lf 114358739402766) (lf 1941707) (lf 1941707))) (node (node (lf 1220629) (lf 688133) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 783720898799976492) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933395) (lf 1022405086409916438) (lf 5704933395) (lf 5704933395)) (node (lf 2007219) (lf 6789122477532624715798) (lf 2007219) (lf 2007219))) (node (node (lf 10478164998020239933452) (lf 1135002772535476270) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 8389107771) (lf 837768494254080052) (lf 8389107771) (lf 8389107771)) (node (lf 14832787659) (lf 15235252284) (lf 14832787659) (lf 14832787659)) (node (lf 14093884496544902529118) (lf 6936768495413189017636) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 188423) (lf 3408193) (lf 990899676470018116) (lf 188423)) (node (lf 12550791339) (lf 1144040757645852679) (lf 12550791339) (lf 12550791339)) (node (lf 8486466157489704943750) (lf 1144026463994773580) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 103363488743436) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9961593089371192508422) (lf 3441009) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8781505959233624260750) (lf 139651667968076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232238784583) (lf 9372063008604333998182) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693613) (lf 693635712783958036) (lf 7315693613) (lf 7315693613))) (node (node (lf 1253401) (lf 917509) (lf 1253401) (lf 1253401)) (node (lf 12819259559) (lf 8265105209906579554348) (lf 12819259559) (lf 12819259559)) (node (lf 102762974726248130400632852) (lf 1022431474957811738) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980582645) (lf 7010483408616565243930) (lf 16980582645) (lf 16980582645))) (node (node (lf 3422871587) (lf 963872583764852794) (lf 3422871587) (lf 3422871587)) (node (lf 138551150198956) (lf 8486529193584326639668) (lf 138551150198956) (lf 138551150198956)) (node (lf 6241820749) (lf 124809066037336) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 114360350015526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187975) (lf 3440973) (lf 120960775323736) (lf 1187975)) (node (lf 90673421238059478307602444) (lf 136350985551916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399365) (lf 9371981930616901648462) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243913) (lf 6493920524759159963662) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5435957263) (lf 3187075) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 16912449620) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071971074416623758) (lf 124803965763596) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523735143) (lf 6936768486617095995412) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393365) (lf 810742499852582956) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289616048152) (lf 8264952088618760306734) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441748119) (lf 124805307940896) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164280) (lf 10335535130) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125905692598437) (lf 1117004866700378188) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228325409) (lf 9371873833230728282170) (lf 4228325409) (lf 4228325409)) (node (lf 53332690051153) (lf 6051198665889813790732) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326223) (lf 107763951239216) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 104466221613116) (lf 286739)) (node (lf 3288670245) (lf 139646433132549) (lf 3288670245) (lf 3288670245)) (node (lf 55531042021443) (lf 8412643151291691417676) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709555343520) (lf 7674539165976971395084) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 2885902347) (lf 3293529) (lf 2885902347) (lf 2885902347)) (node (lf 8707709976289488437388) (lf 117659824472116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921869) (lf 9298167937122211463254) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117020815994978472) (lf 8560081961807954444302) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1812127763) (lf 12080021509) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286613) (lf 15435956326) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573321) (lf 792714904921833492) (lf 123709085573321) (lf 123709085573321)) (node (lf 958563) (lf 107762072190996) (lf 958563) (lf 958563))) (node (node (lf 6241624091) (lf 927837185984806917) (lf 6241624091) (lf 6241624091)) (node (lf 846779546229620890) (lf 9150548926545760272430) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136904298930391) (lf 15235153968) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020088513050138345532) (lf 7305793446681575456800) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 12751454270) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 125351842578437) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98530627489893313900199942) (lf 1008918474234003532) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705812644037) (lf 91268860657676) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 81000834017446539126980612) (lf 3506533) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 136351925076026) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 9371981940512506298464) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958059) (lf 127552879132686) (lf 1958059) (lf 1958059))) (node (node (lf 810731505810817156) (lf 14362386518) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 9297942734051098345516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728707) (lf 1022431474689376278) (lf 1728707) (lf 1728707)) (node (lf 134155586912434) (lf 101165136543766) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 270353) (lf 98961684070407) (lf 270353) (lf 270353)) (node (lf 499757) (lf 8265069185507607035956) (lf 499757) (lf 499757)) (node (lf 14765670554) (lf 15235317828) (lf 14765670554) (lf 14765670554)) (node (lf 115457101795695841518534718) (lf 103365099356196) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1237127) (lf 3547567) (lf 114362497499206) (lf 1237127)) (node (lf 1417261) (lf 1135043454465704056) (lf 1417261) (lf 1417261)) (node (lf 5973286983) (lf 8412679181188222074958) (lf 5973286983) (lf 5973286983)) (node (lf 131407277777063) (lf 107761535320076) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 113809185431691) (lf 3539313) (lf 113809185431691) (lf 113809185431691)) (node (lf 62125695688745) (lf 125358150811726) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929465414) (lf 1022399588180606988) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484325) (lf 6936696429023057936404) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893719) (lf 16643981317) (lf 5972893719) (lf 5972893719)) (node (lf 104465954128038) (lf 1008900882047959084) (lf 104465954128038) (lf 104465954128038)) (node (lf 1761367) (lf 1044959918455324698) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 87971265249306) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476983971) (lf 102263507779642) (lf 11476983971) (lf 11476983971)) (node (lf 4228341807) (lf 1035926877858742324) (lf 4228341807) (lf 4228341807)) (node (lf 16980386013) (lf 124809334472796) (lf 16980386013) (lf 16980386013)) (node (lf 3227913) (lf 101166881374256) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187973) (lf 3178833) (lf 127558113624156) (lf 1187973)) (node (lf 103915460059301) (lf 102266258800686) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638077641) (lf 1026938369496236116) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 82472901722126) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288604689) (lf 3416479) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 126458199326806) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 1022399588314824718) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449731119) (lf 96766955749396) (lf 7449731119) (lf 7449731119))) (node (node (lf 14564139161) (lf 927836090164428844) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 837765195719196718) (lf 16711622825) (lf 16711622825)) (node (lf 118761685926038) (lf 1022424878559035428) (lf 118761685926038) (lf 118761685926038)) (node (lf 136905641238745) (lf 91270202834976) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8412526037914533249156) (lf 1008919575289135182) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094042145) (lf 1144016568389894202) (lf 4094042145) (lf 4094042145)) (node (lf 53332689952801) (lf 7010429357724455305228) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277077) (lf 8117504237917893689392) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 108864268189756) (lf 1138821)) (node (lf 7046832169) (lf 117655261069317) (lf 7046832169) (lf 7046832169)) (node (lf 97926681079912863791333380) (lf 9298086866831360507980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811075) (lf 84671790792716) (lf 811075) (lf 811075))) (node (node (lf 13624254603) (lf 3277151) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994343) (lf 12080513076) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132458639373) (lf 9371972927815693402198) (lf 51132458639373) (lf 51132458639373)) (node (lf 909411) (lf 103363622961166) (lf 909411) (lf 909411))) (node (node (lf 12013707411) (lf 12483354682) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 16643981424) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8265082710607389065360) (lf 1022425976996937748) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974931) (lf 990873288190951444) (lf 974931) (lf 974931))) (node (node (lf 4093911053) (lf 95666437783598) (lf 4093911053) (lf 4093911053)) (node (lf 4094124077) (lf 8486511175887282241582) (lf 4094124077) (lf 4094124077)) (node (lf 136904298930377) (lf 1022438074040942648) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104127525053) (lf 8560181050895361425440) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 303109) (lf 3309881) (lf 8560181070686570725444) (lf 303109)) (node (lf 3959808043) (lf 1135032459349426276) (lf 3959808043) (lf 3959808043)) (node (lf 118211393151171) (lf 1026932872743518284) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229124) (lf 8117360102938608271372) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 774698310208405636) (lf 3457383) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403519221903) (lf 13690896460) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 9298194966416557129828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1071986468854513834) (lf 82473304375316) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 98966248267908) (lf 15033475168) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002857884217955877012) (lf 9297969755648862617644) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995625029) (lf 15234940950) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131093) (lf 8560172038198548529174) (lf 8121131093) (lf 8121131093))) (node (node (lf 123156108083344) (lf 1035926879268028468) (lf 123156108083344) (lf 123156108083344)) (node (lf 68723570810925) (lf 1135006070466052148) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810525) (lf 124807858077766) (lf 1810525) (lf 1810525)) (node (lf 17114710206) (lf 127554355527716) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 204805) (lf 3162439) (lf 127556637229126) (lf 204805)) (node (lf 33538393350181) (lf 112161729380396) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028805) (lf 9371909873022863589454) (lf 7047028805) (lf 7047028805)) (node (lf 1071984270166999206) (lf 8117540246923703418892) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 927820697673220230) (lf 3539315) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7583703085) (lf 138552290541646) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967751) (lf 1022408384273760268) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484269) (lf 8117288049742616723476) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825475609) (lf 16912449543) (lf 3825475609) (lf 3825475609)) (node (lf 104465551376534) (lf 9371972904725949218860) (lf 104465551376534) (lf 104465551376534)) (node (lf 48934106488855) (lf 1022413883174158368) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 101165404979226) (lf 8121147495) (lf 8121147495))) (node (node (lf 55528894308389) (lf 112159112200268) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 1144013269855240244) (lf 12819325103) (lf 12819325103)) (node (lf 53332690001999) (lf 15571116136) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178765) (lf 7674701315354766327856) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253521) (lf 3342673) (lf 1253521) (lf 1253521)) (node (lf 130304007577765) (lf 117659421818926) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214667) (lf 1035953265466703956) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642281) (lf 7674566188674247294990) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10805715087) (lf 3539325) (lf 10805715087) (lf 10805715087)) (node (lf 3959840787) (lf 139652339056726) (lf 3959840787) (lf 3959840787)) (node (lf 62127843418185) (lf 1022425976594284558) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718415) (lf 101165002326036) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550627475) (lf 963864887183458348) (lf 12550627475) (lf 12550627475)) (node (lf 1116994424494424216) (lf 9298077843139431333934) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1777753) (lf 1022425978204897318) (lf 1777753) (lf 1777753)) (node (lf 136905574121688) (lf 8117360113933724549152) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 88859811084653856798556166) (lf 1144027563506122759) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441185969645944864) (lf 9150548933142830039098) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 12986944728738600517712) (lf 8117234002149041668108) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277079) (lf 120958090969136) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3277083) (lf 104465953177656) (lf 155653)) (node (lf 15503581351) (lf 125353251864660) (lf 15503581351) (lf 15503581351)) (node (lf 13356277955) (lf 9298167921729048674362) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 82472767504396) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1646761) (lf 3539285) (lf 1646761) (lf 1646761)) (node (lf 130304812884133) (lf 136351119769646) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 126451354222676) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 7674593210272011567118) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14026940557) (lf 3473791) (lf 14026940557) (lf 14026940557)) (node (lf 1532083) (lf 138553498501216) (lf 1532083) (lf 1532083)) (node (lf 101553310987325458780586000) (lf 124804099981326) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992464) (lf 8117414150532183326740) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 4093911067) (lf 94565516541957) (lf 4093911067) (lf 4093911067)) (node (lf 105016045559987) (lf 9371873826633658515502) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526963769429) (lf 1022420481317765168) (lf 66526963769429) (lf 66526963769429)) (node (lf 1024123) (lf 7010609512704666730528) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1204359) (lf 3391789) (lf 12617236540) (lf 1204359)) (node (lf 15637749927) (lf 1144031961552699399) (lf 15637749927) (lf 15637749927)) (node (lf 8412634141899923931268) (lf 1117004865827668044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 7674566187574735667212) (lf 1876069) (lf 1876069))) (node (node (lf 13624369291) (lf 3473761) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 113262180548666) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 1135024762163953750) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133264657432618) (lf 882783598598979598) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013756563) (lf 13825515598) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447589) (lf 139654889193596) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 124804502634516) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 5903651740395191353366) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6241624085) (lf 95666438012974) (lf 6241624085) (lf 6241624085)) (node (lf 68723570860085) (lf 1135002771931398190) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117012018962432152) (lf 1022431477239513148) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1139544861982818492) (lf 10738188320) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1613957) (lf 3522875) (lf 114362363281476) (lf 1613957)) (node (lf 12550774955) (lf 1135033558861054054) (lf 12550774955) (lf 12550774955)) (node (lf 8486430125394151096454) (lf 9371981929517390020684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 7231970430594467725324) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 13691125836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1695823) (lf 9372081021903331885156) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 7674539170375017906196) (lf 7584194605) (lf 7584194605))) (node (node (lf 14429659287) (lf 15436128358) (lf 14429659287) (lf 14429659287)) (node (lf 12819308711) (lf 94565516869676) (lf 12819308711) (lf 12819308711)) (node (lf 51132995510293) (lf 1022418280818081818) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564565) (lf 127553416003606) (lf 7852564565) (lf 7852564565))) (node (node (lf 2617548835) (lf 918836587491065914) (lf 2617548835) (lf 2617548835)) (node (lf 139100905971885) (lf 1008905280094470196) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321741) (lf 1044959922079203408) (lf 6510321741) (lf 6510321741)) (node (lf 3416479) (lf 103365233573926) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598033) (lf 3342663) (lf 13959413840) (lf 598033)) (node (lf 90673421238059478307651620) (lf 125355869110316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399367) (lf 9150611994532729618510) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755045) (lf 127552744914956) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140973581) (lf 3449251) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526737) (lf 15435874388) (lf 97318524526737) (lf 97318524526737)) (node (lf 936862535504150670) (lf 1022431474018287628) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523751535) (lf 90169885884436) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416393367) (lf 17046757502) (lf 12416393367) (lf 12416393367)) (node (lf 66524279119897) (lf 1144008871808729132) (lf 66524279119897) (lf 66524279119897)) (node (lf 103367511405016791359471638) (lf 1022431475360464928) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2039929) (lf 118757591285786) (lf 2039929) (lf 2039929))) (node (node (lf 125905692565667) (lf 1035940073407561804) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228358193) (lf 918836586081779770) (lf 4228358193) (lf 4228358193)) (node (lf 12913288357932668993614) (lf 78074720927756) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3244303) (lf 104465416306736) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 120958627840056) (lf 155659)) (node (lf 3288670247) (lf 136348368306260) (lf 3288670247) (lf 3288670247)) (node (lf 14161600707) (lf 1135009369001164858) (lf 14161600707) (lf 14161600707)) (node (lf 1013430876934635680) (lf 7010456379322219577356) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1812045835) (lf 3211609) (lf 1812045835) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 112162266251316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663171) (lf 139646433362004) (lf 1663171) (lf 1663171)) (node (lf 1049465172316979368) (lf 7674638246268285353998) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7674638256168252850316) (lf 11543830572) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824083) (lf 136354743648356) (lf 12550824083) (lf 12550824083)) (node (lf 114912858317001) (lf 1022405086275698708) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488242360368) (lf 7674728321559367811092) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6241345557) (lf 810743599364210734) (lf 6241345557) (lf 6241345557)) (node (lf 105015911211163) (lf 1144009971320127534) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048137830297584074776) (lf 1022435874480783408) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14020088513050675347548) (lf 103364830920736) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1335443) (lf 3359023) (lf 114361960628286) (lf 1335443)) (node (lf 12416589993) (lf 1144037459110920199) (lf 12416589993) (lf 12416589993)) (node (lf 1630279) (lf 9298122895628379537484) (lf 1630279) (lf 1630279)) (node (lf 107598382910851810972958756) (lf 7674584201973245181964) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 3020038157) (lf 3391845) (lf 3020038157) (lf 3020038157)) (node (lf 105015240155307) (lf 125356808634426) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912724033677) (lf 9298185957018279116896) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941675) (lf 118756785979406) (lf 1941675) (lf 1941675))) (node (node (lf 5704458261) (lf 1089620) (lf 5704458261) (lf 5704458261)) (node (lf 134702591025301) (lf 7895990184446622285868) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761491) (lf 1022413882503069718) (lf 1761491) (lf 1761491)) (node (lf 1859795) (lf 7305631311597431685142) (lf 1859795) (lf 1859795))) (node (node (lf 10478164998019837231116) (lf 837768495663366196) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 4094074925) (lf 9297996781644673400884) (lf 4094074925) (lf 4094074925)) (node (lf 14832787611) (lf 936853182742134846) (lf 14832787611) (lf 14832787611)) (node (lf 14093884496544902529086) (lf 8560081973902582349860) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 319495) (lf 3440961) (lf 120959433146436) (lf 319495)) (node (lf 11745452171) (lf 1144040758250029158) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 963883575726997582) (lf 1646665) (lf 1646665)) (node (lf 108203214755541699262988326) (lf 104463000387596) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81605370723237347941498886) (lf 3457393) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1450033) (lf 13825114190) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 1135043453861691504) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 84672327663636) (lf 8389501005) (lf 8389501005))) (node (node (lf 1677910037) (lf 1089648) (lf 1677910037) (lf 1677910037)) (node (lf 12819259543) (lf 9298122878036193493036) (lf 12819259543) (lf 12819259543)) (node (lf 102762974708232082422267924) (lf 1022435873004388378) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712114405) (lf 7674566195271317061658) (lf 16712114405) (lf 16712114405))) (node (node (lf 11208532131) (lf 1026922976333217797) (lf 11208532131) (lf 11208532131)) (node (lf 1135011022429913260) (lf 1026919678603984948) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8389369941) (lf 1044959922616074328) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 11140841510) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253511) (lf 3457357) (lf 14496284760) (lf 1253511)) (node (lf 97318390292645) (lf 138550008840236) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 1117005965339525198) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243881) (lf 7231790287708884205582) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2214731789) (lf 3219847) (lf 2214731789) (lf 2214731789)) (node (lf 97318457409680) (lf 17046683732) (lf 97318457409680) (lf 97318457409680)) (node (lf 1071970524325265550) (lf 1044959917515800588) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927759) (lf 7674638249566820237332) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877013) (lf 837764097616855084) (lf 14563877013) (lf 14563877013)) (node (lf 12416622761) (lf 810743597954924590) (lf 12416622761) (lf 12416622761)) (node (lf 119311441649815) (lf 1044959918857977888) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 127553684439066) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 125906229502117) (lf 1135019265209892940) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228259873) (lf 963872580610719802) (lf 4228259873) (lf 4228259873)) (node (lf 53332690051105) (lf 6493920523659648335884) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178773) (lf 7674737344151785357360) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 7674728343549600366652) (lf 548883)) (node (lf 3825541157) (lf 139646433132551) (lf 3825541157) (lf 3825541157)) (node (lf 55531042054213) (lf 8486430127586663841868) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013430876934635680) (lf 7969687071156861091852) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 9597722763) (lf 3342681) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 123157382692916) (lf 1433647) (lf 1433647)) (node (lf 51132727140421) (lf 9371954913417183887446) (lf 51132727140421) (lf 51132727140421)) (node (lf 909421) (lf 96766553096206) (lf 909421) (lf 909421))) (node (node (lf 5570256915) (lf 12080685108) (lf 5570256915) (lf 5570256915)) (node (lf 31339638464533) (lf 136354877866086) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085573265) (lf 1022413882368851988) (lf 123709085573265) (lf 123709085573265)) (node (lf 958547) (lf 108861583835156) (lf 958547) (lf 958547))) (node (node (lf 2214764557) (lf 927837189676056622) (lf 2214764557) (lf 2214764557)) (node (lf 855786745484361882) (lf 9298122879135705120814) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709622509721) (lf 1022420481854636088) (lf 123709622509721) (lf 123709622509721)) (node (lf 114852565098911132447113276) (lf 8560172043696106668064) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1089541) (lf 3424565) (lf 127556100358206) (lf 1089541)) (node (lf 1400875) (lf 125353251962980) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 9298167931624653324364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705812644005) (lf 6936768482219049484300) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 112709673787531) (lf 3359079) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403519221927) (lf 138550948364346) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793800333) (lf 1135030259722092640) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859787) (lf 5903633724897170210836) (lf 1859787) (lf 1859787))) (node (node (lf 83572884127876) (lf 14362001415) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002857885867424759972) (lf 9371729710346070769708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728659) (lf 1022435872735952918) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 7674692293861860409366) (lf 2007157) (lf 2007157))) (node (node (lf 794657) (lf 1008905281503756340) (lf 794657) (lf 794657)) (node (lf 8389107757) (lf 1026919677798547508) (lf 8389107757) (lf 8389107757)) (node (lf 14765605018) (lf 1022431477910601798) (lf 14765605018) (lf 14765605018)) (node (lf 2089198) (lf 7674728330355460833316) (lf 2089198) (lf 2089198)))) (node (node (node (lf 1368199) (lf 3359043) (lf 118760544075846) (lf 1368199)) (node (lf 26941055131685) (lf 95669054717996) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047028807) (lf 8486466157483194499150) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 108861046964236) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113811198713999) (lf 3359091) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703087) (lf 126457662455886) (lf 7583703087) (lf 7583703087)) (node (lf 100949364581849158054887438) (lf 1022401787203895308) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906676941) (lf 7010483405318030360596) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797333) (lf 16644087928) (lf 2214797333) (lf 2214797333)) (node (lf 104465954128022) (lf 9298167914032467279916) (lf 104465954128022) (lf 104465954128022)) (node (lf 48934106587207) (lf 15234973722) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443547829) (lf 91269800181786) (lf 16443547829) (lf 16443547829))) (node (node (lf 8338730055520019054755) (lf 1116994971095728186) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341883) (lf 9150620987438333214772) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 1044959922884509788) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 7010609521500759752752) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253509) (lf 3211601) (lf 15570108510) (lf 1253509)) (node (lf 103915460059277) (lf 112161863598126) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638143177) (lf 1035945568885194836) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227529) (lf 5903651735997144842254) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5436088337) (lf 3441021) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 14362214486) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192783) (lf 1022401787338113038) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 6936804515414115024916) (lf 17114718439) (lf 17114718439))) (node (node (lf 7969822190145161576596) (lf 94563637493765) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 7600977388355065577518) (lf 16711622809) (lf 16711622809)) (node (lf 972895731106496662) (lf 936838889090973732) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905641238713) (lf 6936768493214165762080) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8412526040113757855876) (lf 113258624057422) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 3825606689) (lf 8265105217603160948794) (lf 3825606689) (lf 3825606689)) (node (lf 53332555800609) (lf 7231790286609372577804) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162391) (lf 936845485825196080) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 936852082894962748) (lf 1204357)) (node (lf 7046897705) (lf 1117010364258517078) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115943860034904068) (lf 9371873843126332932172) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1876195) (lf 6493974566855176880140) (lf 1876195) (lf 1876195))) (node (node (lf 10403045515) (lf 3318163) (lf 10403045515) (lf 10403045515)) (node (lf 26941189316623) (lf 136351522422836) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 9150621006130030886998) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909387) (lf 8117423154432903200782) (lf 909387) (lf 909387))) (node (node (lf 14161191059) (lf 13690830853) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 16912449648) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 941365585509941392) (lf 936830092997951508) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974899) (lf 8560280123490093989908) (lf 974899) (lf 974899))) (node (node (lf 6241394701) (lf 95666572001326) (lf 6241394701) (lf 6241394701)) (node (lf 499771) (lf 1008901981559586862) (lf 499771) (lf 499771)) (node (lf 136904298930329) (lf 12348842040) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104597410012) (lf 108862389141536) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 565253) (lf 3359035) (lf 108864805060676) (lf 565253)) (node (lf 3154468875) (lf 1144039658604183652) (lf 3154468875) (lf 3154468875)) (node (lf 127007486173379) (lf 9150611993433217990732) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074085041039229092) (lf 96766418878476) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 918813498284261508) (lf 3309929) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105872015) (lf 117661435084876) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707800064226900869260) (lf 9371981942711529554020) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 5903651739295679725588) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 15033171975) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 837764094328520748) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 1022405086678351898) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131061) (lf 114359276273686) (lf 8121131061) (lf 8121131061))) (node (node (lf 15033704600) (lf 98964972896308) (lf 15033704600) (lf 15033704600)) (node (lf 8389107765) (lf 1144013269855010868) (lf 8389107765) (lf 8389107765)) (node (lf 53332555767885) (lf 15235334214) (lf 53332555767885) (lf 53332555767885)) (node (lf 3162371) (lf 8117360117232259432486) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335877) (lf 3211591) (lf 8560262142076933308496) (lf 335877)) (node (lf 26941055082509) (lf 113261241024556) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973352521) (lf 8412724217184495861838) (lf 5973352521) (lf 5973352521)) (node (lf 1044962122311188646) (lf 118756651761676) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583703081) (lf 139651802185806) (lf 7583703081) (lf 7583703081)) (node (lf 114912858267791) (lf 1022413881831981068) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906480301) (lf 87970862596116) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972959257) (lf 16912539772) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 1035922479812231212) (lf 1515577) (lf 1515577)) (node (lf 52232641470535) (lf 1022418281220735008) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147479) (lf 8117414153830718210074) (lf 8121147479) (lf 8121147479))) (node (node (lf 55528894341157) (lf 963882476215304197) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 7600977394952135344186) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701911) (lf 5682236762817187397644) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195149) (lf 7969849220534656024624) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384593) (lf 3375445) (lf 1384593) (lf 1384593)) (node (lf 103915728511117) (lf 123156980039726) (lf 103915728511117) (lf 103915728511117)) (node (lf 12175202411205714526218) (lf 125351842578516) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 108807751488355205353373736) (lf 87970459942926) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11879456911) (lf 3359103) (lf 11879456911) (lf 11879456911)) (node (lf 1482931) (lf 125359358771296) (lf 1482931) (lf 1482931)) (node (lf 62128917192781) (lf 936826794463068174) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718383) (lf 7010609506107596963860) (lf 17114718383) (lf 17114718383))) (node (node (lf 12550627467) (lf 1008900883457245228) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 927837186387722286) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 936839988602601510) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905574121656) (lf 96767761055776) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10847144904496058220550) (lf 117653516222469) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1441184869865881632) (lf 9298122885732774887482) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 12986944728738600517664) (lf 666609716973174796) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293463) (lf 11811930160) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 286725) (lf 3473693) (lf 107764488110136) (lf 286725)) (node (lf 8486285992611741450374) (lf 126452763508820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624713411) (lf 9371954898024021098554) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 5903651734897633214476) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7379454317793767374980) (lf 3359063) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812884109) (lf 138550143057966) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893198019) (lf 1117019159478976596) (lf 13893198019) (lf 13893198019)) (node (lf 136904835899561) (lf 8117315068041846112270) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879587985) (lf 3539327) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 139653010145376) (lf 1466531) (lf 1466531)) (node (lf 101553901283135817486237712) (lf 15234875406) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992432) (lf 8560136008302017871892) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6241394715) (lf 94566926385196) (lf 6241394715) (lf 6241394715)) (node (lf 105016045559963) (lf 1008901980485746734) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426865737) (lf 1022424879364341808) (lf 66526426865737) (lf 66526426865737)) (node (lf 1040507) (lf 7231970441589584003104) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1204363) (lf 3440941) (lf 127555966140476) (lf 1204363)) (node (lf 11879653541) (lf 1026943869403299936) (lf 11879653541) (lf 11879653541)) (node (lf 1026930679425286276) (lf 8265105227498765598796) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731139018789) (lf 7969714092754625363980) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957880799342247591950) (lf 12482936890) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 112713566560397) (lf 1144031961552912470) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 107761669537806) (lf 1958125) (lf 1958125))) (node (node (lf 14161240211) (lf 13825064967) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 6641611587432091074604) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 1044959918052671508) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 7305604289999667413014) (lf 2007267) (lf 2007267))) (node (node (lf 6241624077) (lf 95666572230702) (lf 6241624077) (lf 6241624077)) (node (lf 4094124077) (lf 1144009971320356910) (lf 4094124077) (lf 4094124077)) (node (lf 9150593986187843141784) (lf 1022435875286089788) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2089087) (lf 127554087092256) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3350935) (lf 8560262135479863541828) (lf 1105927)) (node (lf 11611234443) (lf 1135033558995271782) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 1117004865827897420) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273252903) (lf 7969840193544191967244) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 43433863553039) (lf 3375473) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651726) (lf 136353133035596) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232238784587) (lf 1135033558256975974) (lf 52232238784587) (lf 52232238784587)) (node (lf 8389501029) (lf 7969687075554907602964) (lf 8389501029) (lf 8389501029))) (node (node (lf 14429642899) (lf 15435874311) (lf 14429642899) (lf 14429642899)) (node (lf 12819308695) (lf 1116987273641623596) (lf 12819308695) (lf 12819308695)) (node (lf 102762974726248130400632900) (lf 1022420479841370138) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564533) (lf 6493974574551758274586) (lf 7852564533) (lf 7852564533))) (node (node (lf 2885984291) (lf 927843786745823290) (lf 2885984291) (lf 2885984291)) (node (lf 103916332548268) (lf 9298167918430513791028) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389402717) (lf 15235416144) (lf 8389402717) (lf 8389402717)) (node (lf 3449251) (lf 8117423167627042734118) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598057) (lf 3195211) (lf 127557308317776) (lf 598057)) (node (lf 90673421238059478307651596) (lf 126455380754476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270279) (lf 9371972923417646891086) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498665) (lf 5903624714399380570126) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2214731791) (lf 3473785) (lf 2214731791) (lf 2214731791)) (node (lf 797232803100295312) (lf 917588) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8781587041621250719886) (lf 1022435872064864268) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211023) (lf 6936723450620822208532) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877015) (lf 783720902088310828) (lf 14563877015) (lf 14563877015)) (node (lf 8120639529) (lf 9372062976718496792620) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038389123694614) (lf 1022435873407041568) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66527500640313) (lf 990876586725834778) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 125906229436579) (lf 112157702848517) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228358177) (lf 9298077849736501100602) (lf 4228358177) (lf 4228358177)) (node (lf 1843297) (lf 5682263784414951669772) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 7674728336952530599984) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286731) (lf 3195173) (lf 12348801080) (lf 286731)) (node (lf 3825541159) (lf 136347495596039) (lf 3825541159) (lf 3825541159)) (node (lf 8338874188302428700867) (lf 9372080998813587701818) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709823844512) (lf 7231817308207136849932) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 2885787659) (lf 3227993) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488486540) (lf 113261777895476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663115) (lf 8412724221582542372950) (lf 1663115) (lf 1663115)) (node (lf 9150634525732254580904) (lf 8117360104038119899150) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1204243) (lf 11678031918) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 138553766936676) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 1022407285298987028) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312604388730732592) (lf 8117450179329202356244) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 4093861901) (lf 837765197128482862) (lf 4093861901) (lf 4093861901)) (node (lf 855787295844221098) (lf 8265105211006091182126) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 103972048137830297449857048) (lf 1022438073504071728) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 14020088513050675347516) (lf 7969849211738563002400) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597587) (lf 3457327) (lf 118760007204926) (lf 1597587)) (node (lf 15637815465) (lf 1035953267547095140) (lf 15637815465) (lf 15637815465)) (node (lf 47834058006599) (lf 8412724216084984234060) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076771388835266596) (lf 90169349013516) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5167521805) (lf 3424613) (lf 5167521805) (lf 5167521805)) (node (lf 97318524510351) (lf 126456320278586) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306960662733) (lf 9371972933313251541088) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958115) (lf 120955809267726) (lf 1958115) (lf 1958115))) (node (node (lf 5704687637) (lf 1106004) (lf 5704687637) (lf 5704687637)) (node (lf 103915996881045) (lf 8264925065921484406828) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134467) (lf 1022420479572934678) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 87970996813846) (lf 1859763) (lf 1859763))) (node (node (lf 1318945) (lf 918833288956182580) (lf 1318945) (lf 1318945)) (node (lf 499765) (lf 8265060178308352278580) (lf 499765) (lf 499765)) (node (lf 14832722075) (lf 1022431477373730878) (lf 14832722075) (lf 14832722075)) (node (lf 14093884496544902398014) (lf 96768029491236) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 581639) (lf 3473729) (lf 13154107460) (lf 581639)) (node (lf 12550758563) (lf 138546787516421) (lf 12550758563) (lf 12550758563)) (node (lf 4899528773) (lf 1008919572671791182) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563297027211302) (lf 8117450174931155845132) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9961593105863934074886) (lf 3482023) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3288719405) (lf 117661569302606) (lf 3288719405) (lf 3288719405)) (node (lf 52232238784527) (lf 1022395190134030348) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389500973) (lf 6493974571253223391252) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214797335) (lf 917511) (lf 2214797335) (lf 2214797335)) (node (lf 12013854871) (lf 9371909854331165917228) (lf 12013854871) (lf 12013854871)) (node (lf 102762974726246480931749908) (lf 1022438072027676698) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712114357) (lf 7969714100451206758426) (lf 16712114357) (lf 16712114357))) (node (node (lf 11476967587) (lf 1026922978548154426) (lf 11476967587) (lf 11476967587)) (node (lf 138551150149804) (lf 9150611980239078457396) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389369933) (lf 14496325720) (lf 8389369933) (lf 8389369933)) (node (lf 3178761) (lf 6936804530807277813808) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384583) (lf 3490125) (lf 127557845188696) (lf 1384583)) (node (lf 103915728511147) (lf 139649520484396) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638012101) (lf 1135020364117442638) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755017) (lf 81373390077966) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288473613) (lf 3375485) (lf 3288473613) (lf 3288473613)) (node (lf 97318457376912) (lf 123159664394326) (lf 97318457376912) (lf 97318457376912)) (node (lf 1712209) (lf 15234859020) (lf 1712209) (lf 1712209)) (node (lf 8523735119) (lf 8117360107336654782484) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416458905) (lf 918828887084204037) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 837765193840148526) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 15235022880) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643491687329514818043960) (lf 90170691190816) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6641602578041397330052) (lf 113255335444485) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094107697) (lf 1008908577555513402) (lf 4094107697) (lf 4094107697)) (node (lf 53332690018385) (lf 6789068428839538032652) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195157) (lf 891809489551409200) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548899) (lf 3211559) (lf 107764756545596) (lf 548899)) (node (lf 7046766629) (lf 1008923973335646294) (lf 7046766629) (lf 7046766629)) (node (lf 55531042086981) (lf 927853680941187148) (lf 55531042086981) (lf 55531042086981)) (node (lf 827491) (lf 8117261023746805940236) (lf 827491) (lf 827491))) (node (node (lf 10403029131) (lf 3162463) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349415) (lf 125356405981236) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 8486529212276024311894) (lf 44535388872717) (lf 44535388872717)) (node (lf 893027) (lf 101164599672846) (lf 893027) (lf 893027))) (node (node (lf 10134659219) (lf 12080701492) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 138553901154406) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085556881) (lf 1022418280415428628) (lf 123709085556881) (lf 123709085556881)) (node (lf 958515) (lf 114359142055956) (lf 958515) (lf 958515))) (node (node (lf 4093911061) (lf 927837185984806919) (lf 4093911061) (lf 4093911061)) (node (lf 1548349) (lf 9371909855430677545006) (lf 1548349) (lf 1548349)) (node (lf 136903762043081) (lf 936849884207251512) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020088509751603462204) (lf 107762877497376) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 106501) (lf 3473717) (lf 7674737355146901635140) (lf 106501)) (node (lf 3154485291) (lf 1117018060839911524) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 9371954907919625748556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 7231916387398939181068) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552835723) (lf 3408231) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015240155279) (lf 139650460008506) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306960629901) (lf 1144037459111051360) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859755) (lf 6789077440436839301140) (lf 1859755) (lf 1859755))) (node (node (lf 810731505810817156) (lf 14362402902) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 8264952087519248678956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369477) (lf 1022438071759241238) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389599349) (lf 103364159832086) (lf 8389599349) (lf 8389599349))) (node (node (lf 6509830161) (lf 1026919680013271092) (lf 6509830161) (lf 6509830161)) (node (lf 1024061) (lf 98963563380788) (lf 1024061) (lf 1024061)) (node (lf 120960373571738) (lf 1022435875957178438) (lf 120960373571738) (lf 120960373571738)) (node (lf 17114710206) (lf 107763145932836) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 1630343) (lf 3195205) (lf 120959567364166) (lf 1630343)) (node (lf 33538124898341) (lf 98967589650476) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436416069) (lf 9150548944137946316878) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 936825694615896076) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113811198697611) (lf 3424627) (lf 113811198697611) (lf 113811198697611)) (node (lf 62125695688721) (lf 13825343566) (lf 62125695688721) (lf 62125695688721)) (node (lf 100949364644900102929465358) (lf 1022405085738827788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 7674566191972782178324) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410069) (lf 16912449541) (lf 3825410069) (lf 3825410069)) (node (lf 101167016493206) (lf 9371954890327439704108) (lf 101167016493206) (lf 101167016493206)) (node (lf 52232775721031) (lf 1022407286104293408) (lf 52232775721031) (lf 52232775721031)) (node (lf 1135043461982748852) (lf 8117360110635189665818) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1351717) (lf 1135009369605242938) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 1116991671688364084) (lf 8523341871) (lf 8523341871)) (node (lf 139103322218701) (lf 15235514460) (lf 139103322218701) (lf 139103322218701)) (node (lf 3293449) (lf 7969840213335401267248) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384581) (lf 3244369) (lf 1384581) (lf 1384581)) (node (lf 103915728511141) (lf 113261375242286) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 1117010363385823316) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 84671925010446) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436219409) (lf 3473789) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 136353804124246) (lf 3557187603) (lf 3557187603)) (node (lf 62127843434513) (lf 1022405085873045518) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 7969822183543728963604) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 94566926155820) (lf 1269787) (lf 1269787)) (node (lf 136901614280873) (lf 918829987132964910) (lf 136901614280873) (lf 136901614280873)) (node (lf 118761685827734) (lf 1022438072698765348) (lf 118761685827734) (lf 118761685827734)) (node (lf 136905641107641) (lf 7674638256163890004000) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1368103) (lf 1117005966212005966) (lf 1368103) (lf 1368103)) (node (lf 1441185969646010416) (lf 8412679170193105797178) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 53332555735073) (lf 7674512144379207122956) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211543) (lf 114361021104176) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 114361826410556) (lf 1335429)) (node (lf 11342766245) (lf 1117010364392734806) (lf 11342766245) (lf 11342766245)) (node (lf 125907840311491) (lf 963882476215369804) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 6789122472035066576908) (lf 1892579) (lf 1892579))) (node (node (lf 11476787339) (lf 3342687) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994319) (lf 138550545711156) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827885064449117683724) (lf 9298194958719975735382) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909355) (lf 104463134605326) (lf 909355) (lf 909355))) (node (node (lf 10403111059) (lf 13691297868) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447603) (lf 17046683760) (lf 103916265447603) (lf 103916265447603)) (node (lf 1008921229322190992) (lf 1022431474555158548) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 811091) (lf 120956211920916) (lf 811091) (lf 811091))) (node (node (lf 6241624097) (lf 963865986695086126) (lf 6241624097) (lf 6241624097)) (node (lf 8389107771) (lf 9298167915131978907694) (lf 8389107771) (lf 8389107771)) (node (lf 1117015867454570696) (lf 15235219512) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104597409980) (lf 114359947362336) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 1155205) (lf 3391803) (lf 7969930296323065118788) (lf 1155205)) (node (lf 90067113590792198824411146) (lf 1144039658738401380) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127008023044291) (lf 1035940071998275660) (lf 127008023044291) (lf 127008023044291)) (node (lf 8707908163813707907236) (lf 6936804511016068513804) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7527046280383705464964) (lf 3359083) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 123158993305676) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 1135032458745348196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194661) (lf 6493947549655459119124) (lf 7584194661) (lf 7584194661))) (node (node (lf 1252013892092182534) (lf 15033491552) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819308723) (lf 8264979109117012951084) (lf 12819308723) (lf 12819308723)) (node (lf 51133264076869) (lf 1022407285701640218) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566565) (lf 118757322850326) (lf 8389566565) (lf 8389566565))) (node (node (lf 15033704592) (lf 1116991672560844852) (lf 15033704592) (lf 15033704592)) (node (lf 103916399665325) (lf 8265105214304626065460) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725987057749) (lf 1022435876628267088) (lf 68725987057749) (lf 68725987057749)) (node (lf 3195139) (lf 8560081975002093977638) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598021) (lf 3227975) (lf 118761215164496) (lf 598021)) (node (lf 33538393350157) (lf 11543412780) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047094345) (lf 1008919573745631310) (lf 7047094345) (lf 7047094345)) (node (lf 1071983720075411622) (lf 990868890144440332) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 927837190414786694) (lf 3375481) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 7583703057) (lf 14362001492) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967695) (lf 1022418279878557708) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135037413527748780) (lf 6936714443421567451156) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5973155865) (lf 17046683653) (lf 5973155865) (lf 5973155865)) (node (lf 3825639465) (lf 9150620983040286703660) (lf 3825639465) (lf 3825639465)) (node (lf 52232641372183) (lf 1022420480244023328) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 103364428267546) (lf 8523800679) (lf 8523800679))) (node (node (lf 88253503491431971867082756) (lf 1008918475777507404) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325167) (lf 918836584202731578) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701903) (lf 5903597691702104670220) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244301) (lf 8117423173124600873008) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646737) (lf 3424597) (lf 1646737) (lf 1646737)) (node (lf 130304812916909) (lf 125356003328046) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893214411) (lf 1117018059967332436) (lf 13893214411) (lf 13893214411)) (node (lf 136904835916005) (lf 90169483231246) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14026940559) (lf 3383707) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 126458870415456) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418129) (lf 1022431474152505358) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040714415) (lf 7231970434992514236436) (lf 16040714415) (lf 16040714415))) (node (node (lf 102264984453258) (lf 1026915279751708677) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550665770) (lf 8265069182209072152622) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882133) (lf 1022435873809694758) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905573990584) (lf 6936804522011184791584) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10847144907794660253702) (lf 123154228576340) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1597507) (lf 8412724206189379584058) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600452128) (lf 81373255860236) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326231) (lf 127555160834096) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 548869) (lf 3490077) (lf 114361557975096) (lf 548869)) (node (lf 1384489) (lf 7516880901) (lf 1384489) (lf 1384489)) (node (lf 14161584323) (lf 8486529196882861523002) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 6493947545257412608012) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1138699) (lf 3424599) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 139649654702126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695947) (lf 1144040757645852756) (lf 1695947) (lf 1695947)) (node (lf 1117020816129425608) (lf 91268994875406) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14027071633) (lf 1089543) (lf 14027071633) (lf 14027071633)) (node (lf 1466515) (lf 126459138850916) (lf 1466515) (lf 1466515)) (node (lf 101553901350691461298454544) (lf 1022399588717477908) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 111225344864161882050265136) (lf 103364025614356) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1812111373) (lf 1135001673023848492) (lf 1812111373) (lf 1812111373)) (node (lf 103916399648923) (lf 1026916379263664174) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426865689) (lf 1022425978875985968) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007675) (lf 7969840204539308245024) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335435) (lf 3457325) (lf 107764890763326) (lf 1335435)) (node (lf 12416524453) (lf 1035951068658057312) (lf 12416524453) (lf 12416524453)) (node (lf 1026932878448541828) (lf 8486466156383682871372) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280644) (lf 8117288045344570212364) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 117660227125306) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793849485) (lf 8486529217773582450784) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941731) (lf 108861181181966) (lf 1941731) (lf 1941731))) (node (node (lf 7748434236364146507923) (lf 13825531982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859493557) (lf 7600842279266732589100) (lf 134702859493557) (lf 134702859493557)) (node (lf 5704933443) (lf 15234924564) (lf 5704933443) (lf 5704933443)) (node (lf 2007251) (lf 84672461881366) (lf 2007251) (lf 2007251))) (node (node (lf 10478164998020239933460) (lf 1116988374025961518) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 68723570860077) (lf 8264979113515059462196) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117015867454455960) (lf 1022438074309378108) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 69826438225983) (lf 91270471270436) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 122887) (lf 3375425) (lf 118760409858116) (lf 122887)) (node (lf 11745452195) (lf 1144040758115811430) (lf 11745452195) (lf 11745452195)) (node (lf 8486466157489772093574) (lf 1135019264605814860) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 8117414146134136815628) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9961448974183116652550) (lf 3408241) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715618958) (lf 138552156323916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523139599) (lf 9298276032309361573990) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315693645) (lf 8117261028144852451348) (lf 7315693645) (lf 7315693645))) (node (node (lf 963853893275631750) (lf 15436144742) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416508055) (lf 1144008871808499756) (lf 12416508055) (lf 12416508055)) (node (lf 102762089264516544363790356) (lf 1022425977399590938) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 6936696432321592819738) (lf 7852433461) (lf 7852433461))) (node (node (lf 3422855203) (lf 102263507550266) (lf 3422855203) (lf 3422855203)) (node (lf 138551150198964) (lf 9371954894725486215220) (lf 138551150198964) (lf 138551150198964)) (node (lf 68725718556749) (lf 1022438076188426328) (lf 68725718556749) (lf 68725718556749)) (node (lf 3514795) (lf 104464745218086) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014184452) (lf 3375437) (lf 990910671586295896) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 11543642156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012103) (lf 9150621001731984375886) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642343) (lf 6051198666989325418510) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473615) (lf 3506553) (lf 3288473615) (lf 3288473615)) (node (lf 97318457409704) (lf 16643981396) (lf 97318457409704) (lf 97318457409704)) (node (lf 1071971074416656526) (lf 1022438071088152588) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584210991) (lf 91269397528596) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780629) (lf 783720902222528556) (lf 10805780629) (lf 10805780629)) (node (lf 8120639513) (lf 810743596075876398) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 1022438072430329888) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466164312) (lf 120956614574106) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99517413531813) (lf 112159112429644) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228325425) (lf 8265069188806141919290) (lf 4228325425) (lf 4228325425)) (node (lf 53332690051161) (lf 5903624713299868942348) (lf 53332690051161) (lf 53332690051161)) (node (lf 3293455) (lf 8117450194722365145136) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548875) (lf 3227941) (lf 127555697705016) (lf 548875)) (node (lf 7046766631) (lf 138547391594580) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 8265069198701746569292) (lf 1613893) (lf 1613893)) (node (lf 123709823778976) (lf 7305604284502109274124) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 1812062219) (lf 3277145) (lf 1812062219) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 12080283700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1008923971792142422) (lf 1679437) (lf 1679437)) (node (lf 1117020816129196200) (lf 792711606051405838) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1543675923) (lf 11678048302) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 139653278580836) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858316945) (lf 1022408384810631188) (lf 114912858316945) (lf 114912858316945)) (node (lf 974965) (lf 882786897133862932) (lf 974965) (lf 974965))) (node (node (lf 6241345549) (lf 918829990421299246) (lf 6241345549) (lf 6241345549)) (node (lf 855787295844221082) (lf 8486466139891008454702) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709622509769) (lf 124806381682736) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020088513050675216444) (lf 104464342564896) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1597603) (lf 3309873) (lf 120959030493246) (lf 1597603)) (node (lf 15637881001) (lf 1035953267681312868) (lf 15637881001) (lf 15637881001)) (node (lf 56630687948871) (lf 8486511192379956658252) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132901) (lf 6936723446222775697420) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5167751181) (lf 3457381) (lf 5167751181) (lf 5167751181)) (node (lf 105015240155303) (lf 12483166266) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510062301325) (lf 1035951067114553440) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958091) (lf 9530228750) (lf 1958091) (lf 1958091))) (node (node (lf 83418980840614172431630340) (lf 14362001413) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 9150368781461153497132) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 1022425977131155478) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 96767089967126) (lf 1728691) (lf 1728691))) (node (node (lf 270361) (lf 98964972666932) (lf 270361) (lf 270361)) (node (lf 8389107765) (lf 918833287546896436) (lf 8389107765) (lf 8389107765)) (node (lf 14765670602) (lf 15235268670) (lf 14765670602) (lf 14765670602)) (node (lf 14093884496544365527102) (lf 101166076067876) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1171591) (lf 3522881) (lf 127556503011396) (lf 1171591)) (node (lf 12550758539) (lf 138547391594608) (lf 12550758539) (lf 12550758539)) (node (lf 5436416071) (lf 8265105228598277226574) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777095) (lf 882782499087351820) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 96216999387275) (lf 3506545) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695688749) (lf 123159127523406) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232104501263) (lf 1022398488668962828) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315497005) (lf 6789122476433113088020) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825410071) (lf 1106032) (lf 3825410071) (lf 3825410071)) (node (lf 12819161239) (lf 8412724198492798189612) (lf 12819161239) (lf 12819161239)) (node (lf 102762974726248130400518164) (lf 124804905287706) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980549861) (lf 8117288053041151606810) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013838499) (lf 1035930177802911802) (lf 12013838499) (lf 12013838499)) (node (lf 1564735) (lf 9371972909123995729972) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 15235481688) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 7969822198936891752496) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646727) (lf 3457359) (lf 14764720220) (lf 1646727)) (node (lf 97318390292621) (lf 98967723868206) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564335817) (lf 1008923970718318676) (lf 14564335817) (lf 14564335817)) (node (lf 66527500754985) (lf 7305586271203111387150) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5435957261) (lf 3391869) (lf 5435957261) (lf 5435957261)) (node (lf 97318323159184) (lf 125358687682646) (lf 97318323159184) (lf 97318323159184)) (node (lf 53331750412365) (lf 1022398488803180558) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735087) (lf 8560081965106489327636) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563942553) (lf 918828890909671468) (lf 14563942553) (lf 14563942553)) (node (lf 16711622837) (lf 8264979110216524578862) (lf 16711622837) (lf 16711622837)) (node (lf 118761685926086) (lf 1022413883442593828) (lf 118761685926086) (lf 118761685926086)) (node (lf 13872496542763149099064) (lf 6936723457217891975200) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8412490009117514285188) (lf 963883575726948357) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094107681) (lf 102262098264122) (lf 4094107681) (lf 4094107681)) (node (lf 53332690018337) (lf 6936642381429482881036) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227925) (lf 108863462883376) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 7674737350748855124028) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 1035945571099918422) (lf 3825606697) (lf 3825606697)) (node (lf 97926090784102505085681668) (lf 9150512914241415659596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843875) (lf 693631314737446924) (lf 843875) (lf 843875))) (node (node (lf 11476770955) (lf 3244383) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349391) (lf 126455917625396) (lf 26941189349391) (lf 26941189349391)) (node (lf 51132727140365) (lf 9298185951520720978006) (lf 51132727140365) (lf 51132727140365)) (node (lf 892971) (lf 7674692289463813898254) (lf 892971) (lf 892971))) (node (node (lf 10403094675) (lf 12483338298) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 139653412798566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008921229322191048) (lf 1022420479438716948) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 974947) (lf 118757188632596) (lf 974947) (lf 974947))) (node (node (lf 6241394709) (lf 927837189810274350) (lf 6241394709) (lf 6241394709)) (node (lf 4094124085) (lf 8412724199592309817390) (lf 4094124085) (lf 4094124085)) (node (lf 136903762043033) (lf 1022435875017654328) (lf 136903762043033) (lf 136903762043033)) (node (lf 139104664395965) (lf 7674737335355692335136) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 172037) (lf 3522869) (lf 891820484667686980) (lf 172037)) (node (lf 3959791659) (lf 1117018059967332359) (lf 3959791659) (lf 3959791659)) (node (lf 98531217821735768226848774) (lf 8486529206778466173004) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134705543946405) (lf 7674638245168773726220) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 112711552868493) (lf 3424615) (lf 112711552868493) (lf 112711552868493)) (node (lf 131404458762415) (lf 113263388508236) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132676) (lf 9372081019704308629600) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1663147) (lf 7305586274501646270484) (lf 1663147) (lf 1663147))) (node (node (lf 98966046916740) (lf 15033171973) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002839869819446395028) (lf 810742498443296812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369429) (lf 124804636852246) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131109) (lf 7674728322658879438870) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805772432) (lf 1026919677798285319) (lf 10805772432) (lf 10805772432)) (node (lf 4094074925) (lf 1116991671688134708) (lf 4094074925) (lf 4094074925)) (node (lf 14094516378) (lf 1022438074980466758) (lf 14094516378) (lf 14094516378)) (node (lf 2089150) (lf 108862657576996) (lf 2089150) (lf 2089150)))) (node (node (node (lf 139271) (lf 3227973) (lf 13288325190) (lf 139271)) (node (lf 24741897609229) (lf 102266124582956) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973286981) (lf 9298122896727891165262) (lf 5973286981) (lf 5973286981)) (node (lf 1071984270166999238) (lf 114358605185036) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 783705509597364358) (lf 3506547) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3288702993) (lf 136353267253326) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300559) (lf 1022407284762116108) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484301) (lf 7969714097152671875092) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972893717) (lf 16912523388) (lf 5972893717) (lf 5972893717)) (node (lf 104465954029718) (lf 1026915280557473836) (lf 104465954029718) (lf 104465954029718)) (node (lf 52232775720983) (lf 1022408385615937568) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523817079) (lf 96767358402586) (lf 8523817079) (lf 8523817079))) (node (node (lf 55528894275619) (lf 112155823800325) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823216705583) (lf 1135006070466281524) (lf 69823216705583) (lf 69823216705583)) (node (lf 138553499295948) (lf 1859678) (lf 138553499295948) (lf 138553499295948)) (node (lf 3326217) (lf 103365904662576) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646725) (lf 3260753) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 11677630510) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302231115) (lf 1135024762163740756) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642313) (lf 6493974567954688507918) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731956877) (lf 3506557) (lf 9731956877) (lf 9731956877)) (node (lf 3959840803) (lf 138552827412566) (lf 3959840803) (lf 3959840803)) (node (lf 53331750395977) (lf 1022413881966198798) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 8560117993903508357140) (lf 16040911023) (lf 16040911023))) (node (node (lf 1270046982567772170) (lf 963864884028997637) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 136901614280857) (lf 8265060175009817395246) (lf 136901614280857) (lf 136901614280857)) (node (lf 118211594469526) (lf 15235055652) (lf 118211594469526) (lf 118211594469526)) (node (lf 136904835801273) (lf 7969786161343779700768) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10846892702916925472774) (lf 1135020364721520718) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1441185969646010400) (lf 963872582355566650) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 53332287299617) (lf 7969660049559096819724) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227927) (lf 118759067680816) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 118759872987196) (lf 1597573)) (node (lf 11879653543) (lf 1135024762163740677) (lf 11879653543) (lf 11879653543)) (node (lf 125907840344261) (lf 1008918473160163404) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859779) (lf 6936696424625011425292) (lf 1859779) (lf 1859779))) (node (node (lf 13624270987) (lf 3375457) (lf 13624270987) (lf 13624270987)) (node (lf 34637770711055) (lf 139650057355316) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 9371981935014948159574) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811051) (lf 7305793436785970806798) (lf 811051) (lf 811051))) (node (node (lf 12013723795) (lf 13691314252) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 138555109113976) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229322158224) (lf 1022435872601735188) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 811059) (lf 9932881940) (lf 811059) (lf 811059))) (node (node (lf 4093812749) (lf 1026916381478387758) (lf 4093812749) (lf 4093812749)) (node (lf 33539064504365) (lf 9371954891426951331886) (lf 33539064504365) (lf 33539064504365)) (node (lf 1008925627905540248) (lf 1022424880169648188) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 139104597278908) (lf 118757993938976) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 1220741) (lf 3440955) (lf 936856480941473860) (lf 1220741)) (node (lf 11745468587) (lf 126452763590758) (lf 11745468587) (lf 11745468587)) (node (lf 127008023109831) (lf 9150621000632472748108) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003056068993060733092) (lf 101164465455116) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 918828891447050372) (lf 3457387) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7010555477762724118670) (lf 125358016593996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 9298276031209849946212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389533805) (lf 6936669407425293664276) (lf 8389533805) (lf 8389533805))) (node (node (lf 10256777027746147745798) (lf 15301910628) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416606375) (lf 8265060173910305767468) (lf 12416606375) (lf 12416606375)) (node (lf 51133264076821) (lf 1022408385213284378) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566549) (lf 120956346138646) (lf 8389566549) (lf 8389566549))) (node (node (lf 123156108083344) (lf 1116991671687872519) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021045) (lf 8412724202890844700724) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321749) (lf 1022438075651555408) (lf 6510321749) (lf 6510321749)) (node (lf 3260675) (lf 96768163708966) (lf 3260675) (lf 3260675)))) (node (node (node (lf 204817) (lf 3260743) (lf 990906273539784784) (lf 204817)) (node (lf 33538124849165) (lf 117659287601196) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047159881) (lf 9150593980134220103758) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 120955675049996) (lf 1908841) (lf 1908841))) (node (node (lf 927837190347636870) (lf 3408249) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 91882494582086001678942224) (lf 15033172052) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 113813078204559) (lf 1022420478901846028) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 7231862348601457147924) (lf 1957999) (lf 1957999))) (node (node (lf 10268893333) (lf 17046741118) (lf 10268893333) (lf 10268893333)) (node (lf 3825639449) (lf 9371981911925203976236) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151174) (lf 1022424878290599968) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 8117450182627737239578) (lf 8523800663) (lf 8523800663))) (node (node (lf 88255274378863047984037892) (lf 1026932871938015237) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650796044462) (lf 7896125300132025040954) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825364418639) (lf 6493893502061884063756) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162383) (lf 855780692532379696) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384601) (lf 3473749) (lf 1384601) (lf 1384601)) (node (lf 130304007577741) (lf 126455514972206) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980291) (lf 1135032458745249876) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915977) (lf 6936723447322287325198) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805715085) (lf 3408255) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 15033303136) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192777) (lf 1022435872199081998) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144045712428351662) (lf 7674692292762348781588) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 2214813717) (lf 1026915281966759980) (lf 2214813717) (lf 2214813717)) (node (lf 94905178124558541550665754) (lf 9150512897748741242926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769431) (lf 15235072038) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121530463204868280) (lf 7969822190140798730272) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11745419427) (lf 123154362794068) (lf 11745419427) (lf 11745419427)) (node (lf 4765294659) (lf 8486511182484352008250) (lf 4765294659) (lf 4765294659)) (node (lf 12986944727638820388896) (lf 5682272791614206427148) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162395) (lf 103366441533496) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p33036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10bc6dc51e1807e01043a690aea3bf3d1476681871c3547768df89128f1f1e0c3c7508f8472423a8edcedb030e38a28ecc26d0d71475e76d8e29030e3d428eac03f007a01047b68ee3032638b2878c78d107743c441d486f919a21ba8e9c3d507a626328e8cebf1da206046f751cfa39a387c0c38f46a39b05fc0c98e08a39723e48e4c7c907e944ce3c191330f19471e2b38730a38b07d416051c383b61d1430a86c9059a08d41d5862904c622b44718824a37f1d348df51b7859a46da8e0c3c7051d46fe01f804105f60dbc19b51bd80e201d417251bb8d620a2a76ec03f008204b41e68edca37317e442351b7846a0a8a8dac1b31f4546ce1818350915f233445747df808e23a43ef80c8a3631ba432347d191b61f4403351af8a0e460e8c18066a317019c8c581dca35b22b447188f2a357058c04251a9855e08128d3c8890fe723a43f951a58b3602128ccc16d23311fb647587ec8b1b115c2c651a3821e04fa8d0c44509d5467e028805306b12ce61d683b11671235647188d50e45223646d888ca33b23a43ef519b90e61f6e47587daa33304140425197879e0d428cac3a7074625a28c9c46f0ef146460838084a31f05c43bd518d80ce077c8c5c80d0f9d46262c687d380ce1f4c4475187864a0f1a8c1d1830fa14616446918391b621d2407c8db101d460607e8084a10342041fa517f82e202128bec14f02ba15828bdc52b081611028bcc35906a204740b18146a2ef1be43dc5175820e06fc040851ea1eb1bcc3da488791c6221a47dc1090109210e42888429173233445c46a38d4643d4420483b91f620ec3d5c7850f561c6c1be51738bf223b28b8c70505960b028b7c1090a4245b604182eea2d7445435c5169837635b28b3c8f1114145963ae86e90f51458e07d80d8a2c31acc39585b4a2bf10bc323515d8cc21c128adc22b06f1456605784150941455e16683f8a2ab11f425b507b88da021283bd077072241ec184830b22491ffe47487fea2a71f4c03350778d6e093412790769073226c41c51518ca61a328a7c6e30f5122fe45f86a2a29b17443cf914b8e4e16ba8a4c42f20ad451e3c1875f0f5944863978309061644842db51458a6200c23e1c7c311dd450e2788708a283447c35c50b182f61234858913e8f5f1e143d7513f849e05ec1c8513d80fa02040dc48a5887e06f2415c1bb1f451f1e3e388a48b4315ec2b0459d8b3a02042d042eba1e220aa173c2eb00f60b9a89dc3db0f7144e63659134a26f12242428030a26b1e143c59133a1fe44c63c2875d0dd21eaa326c6170c9944be30e86f5087e1972896c47d21b92ede39f8bb6a2571b2c3cac73f0f2944a6111821d0c7522f630e862104091f2e3e588bd0d45449e3c986a311da23f445e5125891a4482891c0a302f244862458030a23f120c23f8030a23b0f0436c8288a2370b6438251198cc2192288bc8b71201445630f86210061444e3af85df0f51444647a886b919a21aa24fc6c309e211dc057849ea21f1c14886c8ef11e2231a885d07f118943ee36190fb0e0a20ac47e88c4a1bb1b6c86e51098dc6441e3c287aaa20b186c3a786d10c75440e7c78f090326392a880c61b0daa437287fd0f111f543de3c290f6916f238c45b50fd84720a8a87dc235059e0a8a87cc10105d943de11a83d5059a1ec487782a2a1eb233445f44d58d2e1a84384829709a91ea63c287a8a1e708e416982a2a1e323f4476482d919a20b2877c82d119a240a3e9c8c30fa543b6183873102420d4a875c40308850ace02986510566081219dc041043a072c0f8433186621ca419d50e9820a070205cc03d04f602e208dc52b0b61046608d81190e61439e17e838ca1cb0bec1a950e3807e1d3409c4f9788a2116c7cb50e1807e05a40424f99839607ba7c9c055081211f42204f919f223e642268f929f23114c22c8f90a1bf118423184b6a1bb090c35c50db88fa1ae286cc05304420212098c1170261435e00680010426077286ac11702d204c2869c23f0db6120435c50d182da06da867c05508ce0212866cfa50e023e72865c27b05dd432614090c0a18f430405d86db051143161c2817ca18703fc0db50c1807a02e2406c8eb101942fe0b681be90b323a442c50bd83b60edc13350bb8da21d3c3ce50b988e2021234ac6950f2623b43e5883b11a60df434f87228d2b1a5434b872306fa2354471883e8f8b045409b42678b9210543a180af0c2a18b445687c5104a21a413386a1094142de03c859e918321b435187c7118142d6292857b0abd42ce37e84ea8bf323f441d451da14617e228bc51700fa1472858c72f0b6d41d683a85b6a0fb0b3483e42678d9e099a857c2fd067118e630d8638a15b1fdc46d87e2a15712042da50a98dae12043d190a78e4e16d2427c90507f21f263e4884ea14b0c0c39850a3a0fe227a850c7910d2e0df284fc41d00614276295909b890e16ba84cc52b212f121c2db50958e821b341dc878ca1270c0c1c6509191fe20f6478883c84cf02bc133508f85e60df2846c303211709241c650898afe1d6c843c73b06c21daa842c40308c21d2c2125083859a1bbc1ea83f50f564206423907f91fa23ea83ec1b307620fe283dc5b50e5e0e4283cc3b1015e06a283bc5b520eb14c42998030837b187437b82030cb906ee0dd807903791a2603c807f05dd1a1e34380830d11) (ReplayFast.packedGroup 6 0x22842fd5291880e1082947c6f30f654a3636683b30f194a2e87f87a8a513214443a48a19142227c3e1907f0f161a4c3d4528783763e3a942c65f0856195a941c12d034d4a0632f927f8af21d9a93ed0ff0f1949ee09683bb0a9a1e4c93cc88111ed49de07e82c4a4eb100c22052738f1a45cc1bf527190d621fa937c5d5246d49b632e865704461a42935c5411e3d49a61dd8792a4cf15f42af52658da21d3c3cd526388ca119c3bc5261910a237292fc47320a549767cf8f9b0ab23cb292dc35b066549663689238a4af026c06b52558e9246c4239877ca4a71f0c46f512788ee449a928c1710b4d493e117868aa49b1cdc3318768a49707ac34552498f9e206c0fb524782d204d206fc09b01bd491633191798d8e45e2921c1eb0665490620a904aa47f1d3419a523d827e48ee3f987c0a4731d3c31c519980fe165c3c091990ef948de36b879aa46b026c8b1523381360362918c6a90f3548be08e817ca45b143423e84e0a4571bec3d952298c4e489e2a28881116117062e092258d961e2a911c6d70ba61e6a90ec239243948862be906aa43f121c2e885aea43b0ea43c9921ba2e60e0290cc0fd01b9483e36b879ca417041c0dc51cd8b9e16ba893c78304720ea489351b18e921dea8d4c22d0d15468e39c85830ecd468629585aea3331d2c3455179882a189a8afc6c50f2543ee2bf8766a1ef08b434750cb8df21eca863c0fb01b9431611a889c89c71abc27150a188061112847c6630ecd420e3dd87c09f8f15f43b34edd861a3b7226ac6f109a91a563c186949c2b1e0c850409f809e027a47ec61b1f8d23c601091a091d7467c8bc48e9859e43ea471c03d218d23863c2908291b71d848af48d98dde43da133c6cf04cd235e30b920e91a7065c70a48cd832a4732465c787211d230e02491a2917f185c8d848bb80a646a2459c22b233122b604a90c491570404865464b8c2e192a1c0c7870701189e30a86268c8f185c32341df8072077a0eec03903b9106601d8418882f00ec20b40b1806a02c209fc049027d04f6024813c825f00dc09740c7808e031a065c0470195032602380c8819b011c06641f9809607e20fdc04b03f507de02581f6883700ec20d41fd809607f2219c04d086510d60268434886301342184437809a10da3d6c7850f59192630b8648904723c441148a791e222aa3ebc8fd0fad100647e8400910b23f4459487791fa22123dfc8c30f7d206646188188fcb230c3f2485f918621da42ec8c310bd215e46d8856902f236c40b47f791b61fda3f7c8db0fdd214646d885c906f214441b482990a220a2404c85110112206453888090db229c4364807914e201a44ec8cd117d226e46688ca912b238c470483391c620ca43ec8e310f9224e47188ac908b211444e4879908a224a432c84510f1218e422886290ab226c45d482f913620ba40dc89b1035204644d881088f723ac23d47d591d61f523dec8eb0f79214e4758854900323ac40047bb91d21eea40fc8e91129204e47488128e472364391481d91ae1c8a3ebc8d30e4511ee432847a8803214c200423d903e08f23eac81d0479019e3eb80668f9f1f5403347cd8f9e019a3e0c7cd00cd005e3e080168f7f1efc00b47bd8f7a005a88cc6e10c2e44621bec78706f90dfe3c3837e8f171e0c3c547938f061e4a3c8c7830f211ec63c287b08c531854314462b8c2a18aa316c6150c5942f636790bca2c7013c8b1517b80aa45ea159c21f056502e608080b8a253186c89450eb80aa43aa88ec2432239444e37691129f3308747cc50d5807e4352098c03f026142a604a90c8840b014c102444580aa1112224c0550891110e02a844288830154220444780aa111a0f7c04103dd42562e990a8817f00f405f40bb807a02ea0e9c62103a5103630f840c826f00fc09b4133807e04ca06dc04f01b5037e02780de8cbb187432e47c5807e1f120a3c051028d037602780dc81af013c06b40d9809e036205ec03d0179030601e80c0826b00fc09a4139807e04e231dc61b0c7518fe30d863e8cb7187432d46598c3a196232bc61d0cad07b602081ec83e701040f941f1808207c2211c043084510860218420884f010c213442580861092214c043085142163c190948c7b186c31e46418c361902791c04f241522f602988bc84bb010c842425984ba096471647bb8f76005a04fc0d7013a027c35c4b6196c22cc616982d916612d865d182cd16c1102e222861f08161cc2700ce011d66061c79152178d6a093c1268731242b14b42978030a4273e2c80e85f7203d48467c58fff07e63f5a907c6e90c91482e07e84d7241548363928778a417027c06c520995b2177c57b52078d92076c13151f9a3f2481602a85749f8f188435a81f1051539ce74e829b1f8d0dce1b98e72a4070dcc0a183549ebf050c7af51ffa3fe0fcc900cf57030238ea8ffcef902fe3d628fec57123f71c9c3be51a1805212248d051f98aea15c42058442a3ef05bc0e051a58b32469270ac17f032638528fac16502c61df27afc5970ae939ce1b880849ccb39cc6ee81871cc93c362e484151e1a3d7c0c38e4ca3e706cc58151f1a0fe22a28f7c23922cf0f5c8f748efa2ce23ba8f7c6ef21e31e0c87851ed9386171c4e351eb8e4e15a43be51e98e7a1b143c6c7830f19209e4668826a3cf3ec478383131ffd47960c38d3aa3c7)) (q (ReplayFast.packedGroup 6 0x1fc03c82ed1ff23fd49d6c4af0a4106d67fb905d1b9e06d29d3c1030a3d1ee62f28f7b02021ee47ce85ed1f3e48ac17687dd810601fc2cf47b99ada48ac0dac10105ce0bb49d3826f01061be49ce8520810f26542f28087036a14047bd8e291f3a038c73d87b921964e9a043c995275a021c0d98e290fba39ea984c07f26111f7604487dca56f04f400881f68fbb03243f087db0162094491582e6810f26542f280fb0f720b9c176822b010e38fc7148ced07de17c47248e5704fa09b49d384d70df21ae2043c0fb0f720bb410f8225045a081c1738251132a06cc7d28f6d1ee24adc3ee80b1010e035a95bc80f102e070c9d947b98df60ad43dc524985da08ac1168780a31b119c22351758d4a1abc25e49978db64b7a27fc4ff132b17940dd47d9908e0fda27fd1752456432c3ec8997036613fa4c8c70120e519a601c86690cc2463227fc07f05ba0b6c1698f9d219a13cc27f822f044608a44c889951f023dc47b681c327624922593c81303ed265e3ec917505a648ac865928f164e06cc7ce8fa3219a13cc2f68993132e3e7c23992b7010a46643474b278fb245d416c82d30f661abc35886a52456432c94781b3164d4ee63f988c2964f01f41658f9d219a13cc27d868b164e2dcc05b84bb0c6a0a2a3ecd17505b20b7416990cb0bca145c24781b32772147c07e81031cf638a404480b10fb2467406353b988c611bc9dbc52b0add4ed6041807b0a3d4e0e3308418a56f1ddc3475175a456432c2f292b7274e3fec8ba8ff708de147c08381b31ef54ade91585e503664eb49c18501256d4e0e91581b3275a4ed42f2938309f64ada3efc08f0fbd4ed62f284f3256f4adc7ce5383a4564eb40d985e5256e3e742f292b705ce094427f93b505da040407d8e29270639ea9dac07f040e08ac1168225043e3e047d28f6d1ee200e40e1804b27621f343e0880d10264ece0ef866103f54ec60aa814f1db63cb49d7c11502654ade08292b705d94eb60d985e503763dea9d5c0ff23ed4ea699681330b4e1d3408c510f8d7e443a9c1c089270603228bac5e50bde45d47bd53a78212147c04182eca74b1afc3a083af0f194e8e17d8350a7431bdc1018658a73f1b643a887a2a73b128c25886b8a737084c01c8049029e454a9ccca7b15fe0b3c5305397a6be21d2091c1230e614e5617d8730a72718042cf53918c6a1a429c7c5510b3d4e3608b8132a7170d043985389869a1cc29c3c63508494e162548420a7074df40585381812a02ea9bfc81310154df63ed87e0a6f7100c2104307860e00c2065c08901954d269a487e2a6f329ec53a85dd150d4dde04980f701b11eae83f85f90f554dd64248847107a41fc3d553738e5a0d529b8c78726de227442089030f554dbe38b871f26db441c9b5d09106f94da604b810301754d9e11281f0a21f443c3c55365844e07ba9b1c73f0b7a1e3a9b0c105217d4d7e3fb813ea0f7010c83d535d8c6a10a29adc52b0ae14d6644a8768a6af2cf41d98c02a6ab1f5c46e5315a62a0fd29a9c71b06f94d4607380e51ee94d3e0b4832506f14d3604780c8a69703cc0748e76a6931fdc09e4edf806e00ec01c8ede83fb082c0fe534788b6370a6becdb51afa19146e55345856a035a9a1c8450ff94d0690a8570a4f71d0493d533f8eba44c488b88bea67b08e4153533b8126035a850c46121414ce644a8900a66f070c0ee533584ee07ba999c7af214617f2998c3ad07ed4cbe2158564976b090c5da9302a65b05ac09c4bb58e520e425a0c78f16820ef45da532ba1fe1e42983c303260d4ca61858390a64f0fb47c05325a1fe1e3a991c5250a914c8607f80c081bb03e406e531f8dea080432e531d8fda1fd298dc6f50d714c6607b80c0a62f1d441df82fd0f3a1aac1c8531590462122989c12d062d4c4610a9152a61f1cd43c752fb86060f6c97d913aa61b1b1c96e530b85e60e5c1bf530980f20bb2983c3d904920e4a982c7570f594c0e36c83c10f394c061018358a337466c05852ff8d961e4297ec11d028d48fe1b7923ea5f71ac41c952e38e9a4b8a97cc07902654bde17e812906b60cd297ac6f5087e195a979c1db0e8a18a2978c71b0f614bbe1d188caa5db1bbc3d7523f85f648fa5a0cb410f214bae39f878ea5d31d243be52e78eb22352972c30504094b8e1b7877ca5c31d4c39852df847e1ae25a0c6cb16812d5e36286cd16ad4b7620a862ca5b707ac19c52d9870e1cc296ad2d51f1d4b5e1da8f8aa5ab0e147a852438ea6490a969c78b21fe1eb2968c50d08fa4a5637a9294a59f1b4c3a98638a59b024c0184bb58e821cfc5da52698e8249a2965c74b0ef94b262be8560a58f15f42a252c583d618ea5a0c6cd1681431637890c4a587197c32c52c187761d043c752bf912a1daa95ec7d711d94aee3e887e28b4314942d052b98e6a17025ebc6b705192ea65d48bd70742302a5d4c3bb07522ea295bc07f037145ae0bd8179071645aa95ac6990f514ace03c8520a5630bf419a428385061ae2933c52524cd4abe0f592ad8daa1902955c399046e0e02954c6fd0d714a9e2928544a54b1d7c2bd87ad214617ea951c24307194a8617e873091df1cfc2bd878f11de17ea94fd1830a094a76362873d0f154a6e12190e6a53305b404251cd8902473294bc50d0b9e183a94ac43f09c14a4e37a8727087e195c3b8856e9143) (ReplayFast.packedGroup 6 0x198c638544b8e5615c2962c9f10ec60f0c30d861d0db2517c962944b1cfa47dc0e0808100fe1a34a37cdd91b9e1d946ce546da8da17dc2fa8dc6a8db36fc2f98dbca8d7186c310822903e151a6114828aa4531b1c20a9228a8cf36c42a08dcea8cb357c2a08d64a8c7186c30f8424a8c3186c30e924f23523722a2fc1b31ad951766e78dc50bee35b2a2dc4a908d2108aa2cc6611bb127c64f89169836645a2a2bc16106a5478e01f91e2a89701c403981c0990f05a409c4c818c3618746408c8b0cc2321a4f8cb0113e2512a673d45719ce064c6905457832e066c6675451a2a21dfaa27c61b0c3e51362358424a58b51340b680710381498e6e98185258927c6a2889f124c54eb608193aca4c70f4c6d74a37840a0d524f8c6ad0d6627c4a279255068a515c931919309c228da8c9c72508e2464a931c72524c5515e39585950ae128de6eb8a2795da177c56749f18d5a1acc395861d00a2013c02a8a270aee13ac50a8a3713e1513e36c87a507820f0c30d861d07be515c8d8944f0d15515e30d862106860dc40f8945705c624e41b954578d5a1ad414582c3007a03dc1b95455844e07c2a27c7250efa513c8d854539ab635541898d0aa8a30f04554544f80f608b48fb8dc99ada36741f98d909a6f36e46e485591a6d513673e90bea8972c14a24c6ad0f654b166a88dd3032e066c6928ceb23c7045c04a9114a2a3186c30e8ea5810201fc3454e7d80f6041407f88fc946f177c8f14a0d8212147a4dbc74f0f451f4e3718757220d18ce3a992c4865f01241978e70869b1f4c2c442c58d4a1aac162432f80963a1c0268ea7069a0d1c74a86330e9a1d4c4d88eab136e119c2308eb1065e3a924dbc7530e9a012c743804d1d4e26fc75291511d620cbe3b28a37141a39f42a0832f1cd926c60b2856b0c6f11942d1463380963a1c1a38e95069a013475387c51cda18cc75581650ad611942d1825d0e961dc4752833b136e3ac2319c7c51cda012c74383471d2a0d340268ea70c66150475284610c6d18ce0258e8713620c4c73e833b0c661d2c7588765141918de3e28e6d069a0134753825d080626fc31886371d6145461119150946f1d943128a36937f100c2124637869a012c74383471d2a1d9450689bf0a820c4c7528e7d0c6e10924dbce7d062618944db5447890e139a1a6d4471cf605840258e87009a3a9c682834f069a0d1c8769445028d511e0258e87069e0d1c74e83e91d2951162b68730a887072c0f65441843e08b432d543f86060d4a1c6c309049a0e32a1ec641045218e2a1dc4fb09e62dcaa1cc6db051d4fee39b93faa147160c3ab90a30bf550de07c9256a86b1adc12691450b5d50ce24085cf0b6544863979120a8631adc126824f20e950be08291f6a85b089c0f9542b8e924c0aa14d27d0f51509e1f4876a91b7185c46d542582c2051aa11c7c327495086946910d2235507e3c592530ecd19a610a8668a83b2214476541b91ea226c38151218b6e1234890541983c25002a0bc43f0add505632f8702a4d719c43b3504da09a49ac83554138cc21b8488d5411a7f21d9aa07c76724c2191aa06c2e705b23f5aa05d1070d3a0df229bc833112a235418b85370ed550263b49407912a232288dc6c3223550163b28544a8074a4421084030add4fc62368428a7d31b8c1e9937089a310bc88985df120621bc268525b8a2e41828dcd1b907e9233e43688cea2ab08dc1be509f8dc61d5c33893e9220d41de28691549337266c1da91e896cf240c48088af112a18a43b481d524b5266e35f899b16ce1e443c583a90e7e2db25c3d3f11205266e35f899b072a1e445b3c5cb14ed266e35f93ff0b72172c2e683b50f1a1ccc3a08b6705fa2e1c4cd899916ea41dc0bc913f0da650040f581e5213e500aa00c2fd2801500e240913f097e12dc08190c0a80342bc199816902654ffe35f83b50f214ff645388c6a6b34d6448053fb8ce2189a9fcc8a711bd4fde0b7920aa7eb41fc88353f38cc2189a9f8c89b0e094fbe1b790e4a7db1d041d1878ca147428c3d453eba2161ea2962c6d525894fa68858702a7cf16f49f2c73f0f154f8e9ef8165028e15a41a59340a7c3145c29080fd09d54f7e08f812126831dc43984141805600940a09340a7bb04649e353db888a11047c9931aa7b3048408f8730a7af024c07b90c101764ddc06b93d588fa1bf44cb53d38dee0b029e8c0f9036d4f3e087812ea79b1a9435784baa797197434544c189821aa425c53c9896a129c35c53c782ce04ca15ec2bd132d4f1632281f8a7871b5431d50db884a108436990daa783204c0fb829301ad41ee0b680f920f54efe2388520a77b1f6c42980b10836094431181f2a777218c3fe44e98a820ffc20b44e389c613a2043c995010e46d29d9c5f720d54ec691582ec8cd3012c01c81c30cd207e4409880b0f8219cc0ef44ff8d1e01fc2d2408789fe021c169922b219629d42ec8a78810f265404384f3276648ac9d853b3810e130c27f928f0bca111c9d9851f021203f47f784cf1d254ece04384f3132a06cc7ce4087932a13fc2f28087091e13ec91593b127663e747fa85ef20ba4c242cf53b38bca432c28b53b180fa020c1768f7b1fea17bc2378ff68f73042429041b580f21692043c99509fe179404387b90be217bc2f5922b036a4ec403e808308de0bb47fa53b18b3e))) (q (q (ReplayFast.packedGroup 6 0x568e0b3938c865f011c19749bf88c226faa46c0f729194abe3a992aea4eb118493a50eb88c243aa7ccc0411f3156861cb82d32b3d472e1d782d323964e92ab7c3db21253bce180956e932f064c77944a5932e1294145559f87a246e4465559d8bf20df2acdd3af06a95666349869726d9565e23985a6a2ff08ac8bf5595844a09dc177559388e256461168690ab1705a4ac55537884254dc212558f88b603d43e0558d82060302418c3971061562ea5994e4ab13024c9bb86fd01ad561e37e9256ab0b15542648430ab07020c03e82ec83bf083c31281c303bd18ee3a5863aab031aa4273535d88da4d72abfc63503e155f62f684cd0a0555ee0809544aaf303ec92b5577820612bc9c0401b82d6006c09950b9845a42e2abac0a301421ae2ab9c48f2a0955c632784d90885549e0819526aadf0bfc018483185e6232c4188316aadb41d40bc8030a32305848c852a78b8e4a9aab5c477093555a62c185bd0ed61c642a2556785b24a34ab2d10d0e11558e1698704aac31d24937555f88c6110aaaec167036d4d2607287e307aa0332163d34d02224d220dac07d03690afe16386b1057d556e37382a6aab319f49d055578e4e1e8a4dbc6d1136d555687387510d561e8aaa9c4b1012a458404b553faa7e12daaa8c5330b5d553e0f181d2897312e425e86d3137d4fce35e93f2aa9b03e4919554b805200b4298817d0b6955263948352aa8f03fcaa2c0952181550e39a9428aa8302d412280a4983f17342e58c1eaa7f1b6c86084c09f53076c7d4553da2a6223c2c54f9389c64284a828f930dea139aa9dc4212a0a101427050dba4ea100c86d5539888253642224123824a048aa9bc6d30c75005600a81deaa030ffca80553588b2454aa99c1c303ed4e769ce80baaa6300ec22a91528037008c00d816b08de0212a97c08f29a1548e01a80f3029a548aa96c775023154ae2478502aa5310dc4318066aa4f12ac05d55258bca06e2a91c0492a19526e081949aaa431dd419e551f8c0606e2148c60302de169a143c2870d560a42a86d50d0f8154769dd8434aa3700b49c35519886a218c3fe813eaa2f009486054ef82e253baa8ac46d0849544e2338444aa2303fca87c4b3017554363f9813caa1703fc05d550981fe4302970c2fb25c1541e01683fd028e1544218550588061184210550388d6167aa80c44f086153fe1178084a9fb022407180c8a9f74f640a3434b86961cc2a7cc465088153de04980f7017553d608a8146867b0cf439854f38452433aa78c96312be0212a77c22f06f153b604a88e2a9d7045ca5c54e98036008c04254e78032008404254dba9b604caa72c1190265538e22784c90a05538603c807d0b4d146623781070a31537e2028422a9bb04d4a6dd0e302310cae2598420863f04d418f832b0e61536637a8658a48f0c9492354d7864a435204bc09701321ae29afc10f26bd535631a8422a9a71334064538788da4e1aa21c21d2885534626580c8a99f0a6c06354cd87fe191421954cb82ca4bf2a64c0f72181466e01e80ff0109141622a80e9092a02248cd850489af135c26e86b890b711341ff8431082e214c42d533b89c611f427091750dfa4cea465c39707a2232aa63c7350f1953161e982370f554e7e1e1939e855b0ab415c86b8a987123c05d426984b602c2130c2610d2e09a29c8c46d272153060e1804b0f9a1f3c406881b03ba0b340fb54bf903607eaa5ec07d00f6109401781f0a97700a406d54b982d604ca85bc07d216d52de42e9153000e10c285cc10921714e162349384a96b023c06354b38656321a466c8cd1bca060c6f754b18ea21d3c0f84cdf99be06640c18cd285130a24147810101750ca609b8133065205ac3bf54af813644529b3cd4b0bee352263cc6b518f132160728cfc98f30a3c9b3828c988b0dbc9624c3f8cce31e261ec14b021e04f25e5c61d1796321420a8c45179b198461f4bcb8ce2198c61e841519052f2630d861d17922f343338bcaa95b056c0a98d1ea95703dc99d4cdf9a8a060466f53b9a7721f02a54c041007a0a3aa50c6b50e5a186c3108725051a0a248f194a09b2752a46c983f11b0152a61f783f31b054d9e30d862126cd529e0b585a6a94b04cc19a54a381ea039c67e54a1866a07c29d7c15f275d2f560b381c097a72f545e9549f81fe0702a4ecd5b1aba0fb46ac49f18db21c944f8879ca93712bc05d54998c36187ca484d71807600e46b8518b8386462a68bcd17032a060c6844d179a2e05fc6a2549782d24e32a4ac0eb01e6338aa49c025026552462598426a917522c66f81931a2d522e0ca948aa8f7008403480baa8cb1cac2b786ad0d6613846858d631ac23594a32947b1ad1523e19492c4a91b024c06d548b8332333aa44cd1f0bee3472a43c7f9027d521668c85591a0d520e0c98cd6a90301ec03c8378a8ff02040418378a8fb1c046c6509f8d7a427aa3dc4c90aaa312a4f8c9f10e4a1b642e8879aa8f305840db4e7d80e239f2a3bc1670271321630d861d191231f663e8661190951d609f91a70b112f563308bd4a8e7045c09b545588d2518a962c61b0c425152657cd990eca371a4f8d473258a27c46ec8ca98c3618746548ca70ce232ba654c6630cce32a2418c5f9106151ce4f887630c3618743434d5f8c4a357aa38c14d027d31ce02680491a5d31c630d861d18e6) (ReplayFast.packedGroup 6 0x1b2c3789126acd74d340ac966aad0f1b84b43568d8ece14d49fd568b846e0b6495595b52ba948762e5873f073a1afc3c688f90f9223b42fc88f310fa23d444d921d04720b4caa1837d07f20fd43b2872102fe1522b44c65f27415a1e333967107ce1c12b42c17525555a0e02980550cb95a0635b828a903307dc40c87f8964f0724593958eac0f1b84b034b6b86c22e9259bcb6b059a2cdab3fc4150a9959f63a992a0acf7072c10256798dc2199c3ac8648acef0f6c94d56758daa18f2b39c03700761532b38c6670eb21da2b37c6d30c7959b63339542acd7117495d566988b60574a9e48e983ea23a23b0c6170ec1599e1f481a6accb046409b55bd860a56f2b31c4870b65598612582470061597e278956aacbb048c0be565b87a208e41c0564d86c2593240ec54511022072b2cc6170dd622729aad3551749595e2958730acab00bc20e95cc9f8f1ce47e355d3aba6446ab29c3cf2b892e9639c8ba4a58f149496356518dca58e241ac89b1069593e37e84870d7159361799312ac9710549fd564984060d42b23c3d1150d591610183549f0b3e140c98efcac8721d4a7156418dfa13827e3c75b1f8d58fe38d8316ac7b01fc348563b904e0992b1cc4f10e0558de37286710d7a105427893fb27fa1c0a8dcc39923720e7a423c2d9046e0e649558841107e17e4413887d108e57542a4819307f158d611b839925560b6442085f9104e211caea819b07f11d863b088d4a58720b444d82a30e0a07d4961563383ea0d6c1a8563184720b4c8dc837cac5f197c319562d8de61962b15c57d0a9158a637c84a48a6f1ce429b562788d61082b02c6a90d6e0a3a252c47d2c09101611f84050db608fc30d92af03d61292202c61b0daa4abc202961cac4b010401e8286ac4712443845621805200b40be561fa55e18cc97084072c354b263ad92c8ac3b4abc319961b88da1082b0cc6e72235585e559839914d54b6e3a992daac2b1054aff4fdfa9024342172c07f00f20b927ecc6f11fb20a9c2668fdeac2711dc25040bd820202f2b08cf031c8e064c7c4560f833e06847c4560d96360b4c542560b875a2a72b04c24305fa0ef41c8529b877a4a6a8a1c6e52285581e3338704ac0b14342735603876229aa890d43122420e42665c6f9227532f66658cbd0cc63312663c671198d580698493d2a6fb4df40654ded832a06646f642898512025414755ff8d7a19c49fd93fd0e09101620286b8abfb040406055fb8d4a1abc25b55f1880a109a5b1cb632bdb57b40cb95f0abf31b9c382508d87b24232afbc06710ca140aafac07d2be702040db55f1abda062c7a255ef96420d8454f55ed9d7a06147664ba58eb615f43b54b639ef23bb40bf8f5496672e945998b629f530eac7d455eb84420812af4c1032a89579e35e866128264ff497955e583ea0b0415f86fd2465578e0b28146abc31a249e9c105036d3f3e10193d2974b0b641668ba49eef3f3c1f383e91eed577e3338cba9f9f3f3c1f58f7ea87b541431c846728792cce1698b32abbb1cbc1c385b4a28b0e4c398812302f64512aedc2c122c60b22aecc1ff057d50f6a1e868f0c71575e2d1816502e20d5a894d129040957563618264aba7501c3b355d180fe08840998336ab9f50c48908392ab9b1904a1e81ecab970c0c983852b02f614c447581ff006157263ab875f18e9529604a80bea6cb0bf4a528117215e4d9419a54a585fa50040f7807f044e5292ae3c163028d571610193a106a2197c1ad8768ab87197c38250e78492439aae0c2d3170d56fe3389542ab7b091c0ff81d2a4e747a447685f920fe1cf4362927307021c6c34e9106ab771b1439e8628ab7312042d955b78d920b3413295b583020fe2892c72f060244942db55438dce550aad9c48d006156c6298848b0b5d56be24090dcab5b2e1c3ab83ed2b5719c4ad4d3590fa52e1e37186bd0fa619c45c355a787560b3411a9206aadf44ec358956ea2e31bdc9d082030cbe45c2acec8ed0d3a5672849c243212556960de93a12b3f119c220515d85a64572a04c52b2399213e37782d3109e1eba9f6c6a50f6945363d086a922994bbea04870490530ee411a82cf210a481c41488f8a4fb49f48835155a7da45cc977439f85e60e7c8aa4c3f8ce230fa9afc14b26bd436e23090da863f05a418f5435849e50d2a50c6a7294152de02694b6ab0b118c28f48ef8b7a23ba952c5db2549102e02a840aaafb0e5cacf556788b655f2953c73f254d558e35f9566aa871afcab154c587325312a91c7572a854dbe0889522828301cc0a044d18dda134227fc47309fd1a6634c936ea33302048cc48fd8d4e23f2474c6e711d1554e2289584a32301448c8554b895e554aa97c0e92a5d09a60768268a9a303a4a6854d381d2534aa66c45929994b8630d92e0a78b122caa5507b845e41ea274c45109d1493610793c48c331d6492644018c321002acac1012b2955fe114957eaae3119cab85555877e5552aa0c4832a8153d60af94f4a72308a49c854d588da5352195c46b065514663038518a66f082499b4e7d8d4e39f29fdc6bd27f531e63538c78a7470dbc9d148db8dd6236a5dac3c11769032e07180caa66b089499a535181d24d429a5c0f526952d5e35f8b5691af1d7446b48c38296230a45fc75d117d22ee10f88ba915708ac455558981ee5622a64c0932991)) (q (ReplayFast.packedGroup 6 0x5684b648b351b063f4a7eac763237216749cc82cd05ce5c647ea53998ec6167490e8b8ca37314ac17391b9059a360c7e9957d152546e61738b9b2d92360c7e98b6906c246e27e9c75127292e769cc82e71fa5220eb958883172f59845544883ae565c7439c8883172e171c91288ed0bf25b145544b9798062d4c5ce957d1789220e9518883172d5cc690e8bf2972f1d8c2ce9719203d220eb9892a30a564b845cb8b3d16de2ff444186cf059a23cc47c92dd23912e5e29592e1172e2c0a96ec35b082a1ce4449887d25ba45e40ea8765066204a42a74b978e721b2c91288f511e623b447c887d0bf21f245cb939907e943161668a7a972f22bc39c8b97169e2cb4a0282390e420df25cbd6a3115e1e1c2958739046e4aac1be81750e4242642db940508ea2e5c8628c5aae63171c58156efadde3012b97c7630b3a4874649572bae3a4a8cb9585c711be5cb62eb9020ae5748ac65b572987aa2daab92c0af2e495c9e3ab8b3f175a2ddc1b083aaae4b51cca528df8ae430ec4b904e598afa3962b91c0af2c755c861da8b5285f3300485d82d9170e2ff217bc2f905ee1eec40581dcae3f0b645c3571d91be2af2abec3612af95c2e5d68c312b422ddab81c3b50736300ab69cabd26af105457d53559e3a41a42a0904aa5474a8c9ab47238f0a1c8a6e6c2f30f0e0d843ad857d0a4a1ce46e652d58ec6167439c8c93178e3014292857d0eb60d843c382f31b9b37349aa4b99912a57125b5c6ef220d237e3b192d50b3a237c576857d15260d840969009190e3c5a46fd6d325aa2e645b58b031526237c3e193a515fd2e665cc9703079e1d8c96a859d0e7223845768b03253615f4530928d037623cc7cf889507d22e92b81d70b0ec64b542ce97030eae06ec576857d205a3e7c1ec91f32e3a441c3778a7aae3b1ce4b89d71311fd5c6e513906aae175c2cb8157198afa2bb2b89c7c32e115c366478c9116921b8cb7556f38dde5bcab43c61b0e9e429296ac52b09024b542e985aea5ab5c0c295848117321ce496a970d11c25bec5498b0315fe4c1c846812d2e121afca3983cd1a4e23d447990d31136225437b968715f95c360dd85b728e65c4cb8657178dc61afc93e52d5ae0614ac240873925c25c2c96a83cf25362c0c57d8a6115fe172c33882d90dc6443a96ac1bb0e7216dc0ba9713196647cc65592d52b5a3e2ab89c7392e265c22b85cb990e722384b89970aae2b4f541ef571391da41fc3e98afeae230e74939570f8ce24fec29e8766ae1b2f148f995a6a6630d8499853f5a7ea23b2b85cb032e13172cb83c3b50f1d5c161da91f2ab4f04b476d48e1adde2aa21d5c3ab11c14c561b083ab2b4e0b3498a570397322c1234cc3d30eae1e141b082f3072e1a6429b9701907e5c02391c6990e46235442197019202502a34cc69f0d315bfe1d888e0adfb04b478e56fb87aa29eab7cc3b524f95bde3ab96f58dc649f2b79c6ed16f95bc61ce839717895bbe1e98b04a64b1bbc1ea83b5264a441ab76d01f202a150478356eb8d9a0ecc93e56e98112038c05856e788d6169ab72c7270aed5b560a19596900715c42ba872b0a5e14b402a8802a5470e741cc8b5297ff1bb493e4b99973212043b18aff17fe174c8d0859d24565b545768aa90afa4a8cb6496e385ce3fdab6ec17b02f24452b6aca932b4229ea5ffc73924562ffcb6a96dcadc30f6c3db56d5adaa0e7435f96cf298d2ffe915852b23421edc5ff85b70b720f3cb6a839d02ea1e3c8b996d0adbf04b47834b9997325b763db83db15512ffe91587b323421edc94786df0b720f6c5ff8c0316de199c169910ea43b15f480f4b99ada62bfc2408763245606ec5cc859d2dbe0f3cb6e857d243a3e7ab6fc1bb2456598490e8f8e973306ec865922b06f61d8c295928f0f6e4b842db83cf0d0e5884b6f921d1ef63e941698667173148768f9921d14f55b7e98495830b4e110c9db56dd992248745c656db8df6434ab6cd00b190e3c72b6bcfa11e3a064c72f56d5978a32ccad08b9cada71d4491156d1acb64c2c5b456cf91e622545b556a9ad520e4ab66d22b14f55b2e1c486b896d72a4c5b58aecad8b29ec4658a92acc30f4453d4803acc21ae23dfc7bf100558fe09d96c49107300c94e8bfc906f1ce41b0812d075a15244418881106e239cb1f56c985b20b4c59656c787620eb459a56c586b64392b33c8072ccd5b0e0cf8e04ac7f58fc3b552a386060f6c1e092a2aafb0b34abe563dab2e11ccb1e56c18de6195a96fc6d913e24b7aafcc2d32bf15afe235842891832304ab555d38dc2199c3ac95d2ad7b0b4cb5e55a186c25682b5ec6e70e115aee02180410c81489e39c8415244e592ab5cc65f25e94946a3f9250ac571494b1552c98a4a4b22b5bd5db03fe448ab5ac1cb05155ace24084bcac771b3494682cd046a58ec47a56b18ece14f43135405a2f21054a0252e78c2e4b9ab57c83711f14d96392861b26c95ab60b1915aad571acc39856a984860f32892c2ff22495a9e37a8656ad4b1cfc3c185250ec15a8e34f871f06f95a7632f969cad43075496e569f8b224d6ab4ec74d06de1dfab4dc6250831436e86d84e0ab9b1d2cae6569988ba1f42b4bc1871c4d5a5620a956a96bf1bf42734b5988ae54f2438cb590cc22d7a3efc0e90a061f7c438569382aa1522b48c4ed2ac55a3e23b889ca24f) (q (ReplayFast.packedGroup 6 0xe4459e94730a565a1c5b483ad2dbd2da65ce8883166a0be41e0824311be1b641818391051207548468b3d0e722eb45e38b69177e1d5cb9491f12619220e5ce8b35167a237c39c85d711062c140dd87571f4247cc5d88b9f2e124274b674bb1a60e51cc78e812d15252e7eb7d96f32e26441a5ced6e1166b2aa45cf8763166a16745ce8bb10d3237346494bb185f227c436c8c1f167a2f1c5de875707a614942be8bb116d21bbc8838903120222bc43e8895174a3f1c32f85c90e721514a02840f24722efa5d8c23f2c9e2ec42ef91131202221c2af842b085e06f45e04b9d973e307c59a8b3d0e724b54b7883d30d322e725cfcb97180248ac39c8c30972f2cf45494b35966a2aa25a9c5c724492cd61cd8b5311c22d4c60f8b3d05f21ce459a89f117862e5c1b08699173e04b44184b978a562da45e382390dde1d5c88388ff107a5b441be817505e242643988bb10e9e2e5c3638bbe97870be44f886d9183e2cf446f823f2c9e145c54983610d3232d4630812d09e23c54ac59006860f0c141834b35967a0f1c59a4b9d978a2f1c5e186cb2ded2cd65a9901107be2d4c6d48c1f167a0be446f823f173a1b54b278517203a2cd434c8c6109e232d260fcb3d11be30d434c8bac96a70e6c5a9922b2cc12d4e59e8c1f078e2d4a60fd22b0a561ce46008c1f186304b44188a7a983f237c59e970b05f227c45b48bc30dce58c416982f12c2a1cc43a78bbe98032cf45ffc36115252d4e46f85d71106408259ec2f9180a0be446f8b53077a06ec2eb8b3d17fe1724b828fa097ff0ed46194b3d8bae06ec8108b3d1f152d4e3b188df0bae5c0c5a988df0bae427460f8c010e722ffc46f85c90bae4f14213935720952ffe61a8c2d18662f8460787570d8a0f4c5ff4c1f91be175c17c93c52c392e7639c88df183e14ac470901115f6105480a950527e210a42358573068a2e7260fcc35185a30cc5f087570d8a0f4c93e86e31861300617c8c01180b1d4436c83c30f39300617c96771802237cb0f88df0bae4f1421387630b3a5c742e49069209615f420a8c8c98030be446f852b1802175c8d08c038d5e1eca600c9f11fa52e7680f90250eca3ffa5a7c0fd24ad2cfe36392dc8d9f1abc59642f985f21b3cb8e85c915da14942be883715252cd65e184f117610be617c86cf078a0f3446f852b2d0e2e7459f8b35169e17241b0812d082a5b643cb90a50c3e109c6d84b9d85f21b3c1e683c50a565a1c46f8b9d0f2e429430f84271b624d5cb8e4b9d8a56237cb8e80af0b92397c05f94a5013216d25c6d3430bc1211ea528e288d9f237c17c8847077e175c3b186cf16a716745c646cf94c2237c2eb96e1160a1b3cb7d8abd260e172405794a51cbd1b3e39c88df0bae4274b708b0503760be41ca8abd0d9e17247d0902f23e60f645a94b6fa98a2082423c84705f20f2446f8b6f0f322e7453087630b3a1e9447088df15da15f455e8dcf205a5c6c1ef964f049602fc5f9c0af1cb52e762958c0125c2187c21396d31b612dbe5b787630b3a237c5c6caed0afa2af42e4906896df0be45ce83c8908f2dbc5c68b0505f20f243a882fb108e16aca248730908f298417c83c90ec62e742ce88df294a05d44238be117e617240578e58908f2bb42be85250e722bfcb1a8846973b300435991a096df2dbc4704b8d960a29843b182f907922e342ce971924564314b714b8d98021acc5964b538eae5bcc93e43ab86c21d5c1d54b519eee4002190c3210e612d2623484e0965b14ac2db4883983e172461942f985f2237c39c908d11062d445a983b1167e2cb45a485c92d8e14942be875b0ea255bc5aa86ef07aa441c480887d112a152497b8ba496a72d4cb634b5194c20be418188df227e02fc5a8971d0ec6167405797191c892d4646f82f9110655bc846852b2d0e2d4c5c696fb16a12e3661a8cad217a2f1a5a8c2f911062d4c46f8303227e14ac05f96872ade42345a89727015e39225a9c3031802188435a936507212d4646f8b9f173a32b498a8bc691072d44b90888296a30be484688df0e722cfc5a98b2d0b8e4894476907f16a22d543ab972896a355bc17c488385f2423446f87390ec6220c3ab8b510b3a407c2be8c91171a0f5437796ea96a32d445fec5d721392d4684696fb2de65bac5814b3d983e47ca441c2f9211a237c39c96e1186a2e7cb918cb685f32ff459e8b5111061e9447082f897fb0e6c53088830d320f4c5a887631b5242ec5fe8c010b3a407c2be8c8f2e3e3232600c52b1fa52ff65e1971f177d2e9e020803f06712e5e376847726e12d469518b5111be2f8460185c72e592d4644192a311be1ce41e98699174e1d5c9518b510f4a40445cb83de96a32cfc5a98b510d965bd25cbcabd0d9e2e5a5d3c7630eae1ce42ce921d2e192e5e3ab852b174e1b8c16c8b872dd62e5c9708bc4974f32ccb7591330dda2c444528c5c972f32acb7591330dda329c4528c5a9107220cb778b6fa4562e5a441c88311be2dbc6028b5507322e9c5e3972f173b14ac5ce4ba787321ce41cf883f106659325cecc350ea20bec9708731195a187c20a84271b3d2dbe5b7839b07622cf25b7c8df24562af43b18b9d1faa2dbc2ce973096df2cf45b782cd0a560b9c6008d830dce3f4cb0a8ba717fa0d843a7833d1f993f563b18fd52372167490e8b48a3732cb429582e716a2) (ReplayFast.packedGroup 6 0x1d345855173873a596c8b994c695c323cc44a88f511721d6439987290c9258cc3b446cd8ea62b849ac88ed20fe5d1c3ab97290d9a5d125cbc7330e4e2e5a9acd65326b11b369ac86cd2ca71cccb8448df87b242341938a7c8d9b237cba387570d9a1ccc39488f3112a0f64ae2563faca61eb246fc75315561d4c9ac86cd2e8e237c9d0865f0dee1d5c399872911e623b444a907f2b8a3f1c1e791070dda58faba3d747251e1b32b9fc6bf27cd592624085b6ac7f1c9c5778ad1087e4d5c1a7865ca11706cc4774a7d8e525922366c6cd14fa1d5c9ac87330b964c9241dc6ef04720f5c1d4883b11bd29f653e9746a0f300dc01d854e9813494c5a94a7da6b21b343a98b070e661edc1ed8b0915561afc333839d2e861e32366c75314fa48ac3a98b0f2e8a1b341e793590ea61ccc1ec8c092c7e2ab2604c5cb2e7e44c2603c5cf21551b36ba293590ea61ccc39486cd2e92301c8458395181223b483f90789813172c3c74c078e66301c2e591350d7e3022ba4d3590ea658fe83c88ff0f86237a83cd131160d1b3636685cb26b11b36ba293592c7e0be43a987292e925d2c124929b21160e4c1ca81750eae1ccc3c788f7100e23cc44a88f510d61c9c53191cd0d9a2afc23b9079015e0fa40d584a10a821daaba4d7490ea62b42ba4d63f05f21c9c8e697450ea65d24124929b090e1bf43a987510e4a1b7435c574b8ea65d261e98aaaae8b1d4c53e563fae8a58faba3c753161d5d163a993590b061ccc2de95ff161158fe3a98b06abff1d6435f8667283d507635f9679283a1e2a2b0c733110e22542b0963f0ed54d663a987511619486eb9490912cb532264818901115e225490d4c7d8d7a19c463e4c838eae4d646534b838dca1b9c5c14c7d8e0a57fc464853d112a49aa63dcc7b1912198c6414c3f987e31f2ba1c8f51136550a65fc6670cc232faba0c08100fe1a2c3c0425784ae128290dc757243522862de873f0b061d5c450573fa1fe5c1a917c09b245d5cf6270973b88ca1112b9cc2d322855cde88696bcae6b0d841fa57338d9617343c854ff88e253fab98c3610e761da2920c5c924815cbe09685c91e395cb616c9142ae57176c8a7c75f229d5c9e0d98f9eae4706cc2fd57218eae1ea2979c65f25e55c7e123964eae3b0b4c1fc571b882a413ab8cc481165950f621f943ca31708248c552b78fee205c95b40898112031ab89c27b2af55c3e3a4879aae1b1dd42b48730ae173fdc77885411fd15c167ca8f9f0a823b6a098c16702615c0e1f590028fe31fc409756fb817e0304a5295fd2642009403c813516c55bde08082eeadeb50245a656f3875a4c4ab78c0bf294a093c1c852a984924aa2b77d5bb235a4a72b75c89b1081324e30d8c9291bf1cfc46f569b88b25a6ab07c1932c1d59563699654ab830f54ae0556781d2559a0a0c06b028159f630d967ca61b1d0c9864b538e7e2d4a8bcc74322f14bce36492f2a0f7013c83d50cfa19e021402784e296cf1cdc5b354c1807253028a5c07b0d21300e2e896e31806452ab71c6a50f655b7e24086d70ba6452ab6cc751246d59de0409676ada71d449374563809a01242b1564dac9a4a72b68c6d12d755b3e58d8cb516195b1e0ba8d9ead8b14f478853f98cc632cc9fc91a2ac9b198cb26568f8a56121c84e94170c024a52460c47711815a3635e867124d6501cb30567780f2146ab30c6e509e61c0ab26d25323454966207865f24b158d658a8667163558ae11c837ca2871b048a1561f8806108ab0ac5dd15b156ce27d86c10e1155fe3718702aafb4bd4577556f8c3a1bdc869547582a251d2a24c1cb2afd5046365968ea817185436393faa8031abc25f53fb8f0e1bbc11c889ca7331d443cf526b8e6e49aa608c4f309f630428a6c5d122994a1e8f99286a6db199c46d536586f60f129abc43f0aed48c62d885b30e4e48c29a1cf071db6060c0cc8ecb270237f213cc26b04f21ae298ac18d1c514bde38287032b1e1d9a40ec615082a207296eca7525ea29fa96acaa325ea2ab220ec6d3223e00c420e84b68d9f1b3c3d952bd815e390a951d59924f94a163278576a50304a419852458472483a91cc6fd25bd487630e9656a297452c3cd521b8e725c3a907c37d22e61e4a65ac739082a32d28f8c0af1bdd46e639c962aa2cf1afc3c5512985fa0ce408b9400a18b185495e929ca00310e42064fd5825a3c227e6c043007a12fa72cc4810ba6452c9074dcd805605f26cfc52b0b6e046c24085d69b0708e45e24cb58ce250449fd430ba8e604dc185838e99671ce49224cab8cce191a653c757229d324e30e86871bb1324604a950a991f44a41aa4c5d87ae1bbc11c936c986714ac8524c31aaea05f260fc6710c2a1d5c3c287391206240445788952d1a2352600c14500612f1637884770f952f0e358828c978304b45de48df8b96237a5dfc72f060e122c2db4bbd91e621f42a44bb1883a10321b1c7390b0e0d8c3b54badab6256cc2d74b9fa0fe17e4a054b9d8cc6235a5cbd2f52502505a5b4c3a7046e1b348b34b3da4361e3a59ac671194d237e1d4878e910716e441bc4812341157e3ad857d0a4a221c44a855f250a3f1a17cc739166a0be4121888307822cf45768b9706c22e9447288af0afa149446f86d906060e4414481d5157a4c3457d89b70b7220da59ec883166a0be41e082430606))))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc3a886cd04aa4ce445082f906ca15843d88b791727302c653867125ba307c6418903120215f439088af10fa2feca02940917c918a63a9874d0d0e15841b282550d9a1d443148c0b0ce241ca314cb79169615843a883d90c522c525bcc56104aa1d5c3a8974496971d4436682552672228417c85611696570458d4b4b9202225448188af174619c4b258fc716f250245c947b18ac2095499c86cd0ea22c6c6448ca68ac34ce42b082550d9a1b143ab87330cc64594314890312020f3c45788952d624b4a2b0c56104aa1b3436283b52a461b8c5884629a2ca2e5c480456184aa1b3436293390ac21d5c39987290b965c2496988f3079e2e622b0c2550d9a1b14450933905f21d5c39985610c520ed43d895232d1e1bb453a46298d8a1d5c3144561a672095436686c50eae1ccc2e5970925a623cc1e785608f63172c9928a788c531bbc1da942886cf2f8ca048bf686cb09543ab86cd07364c8c12a875726721c9c3a888a105f2538c44387a506f61ec41ef8b9d037a10ac93388930d9a4e8432f9179040622541e9830d0e664c143b4876711fe0d941b38585107a18a4615956f180e5a145a546298cbe5a3ca048c19188e1af45c3909f09ea18a4a608fca973b2e7412a933929c6225439987570d9a198c3b38579116e1ba43238fc708561d4457b93fb8e4e15ba5cec75116291ec612a94e30f621d4458a8b97912a22dc12a86cd0e522e74b1986188f6309543ab875107a62e5c3d888ff107a1c9c450933905f20e6ca7188950d9a58fc9fd86970d8e0e040ba8c07158d4fee39387510d9a09543ab839b07a61ec447f883d12061854542965b27f605d423a85b6ac7f09543ab87330e5257125cbc75104aa4ce4a7188950eae1ba4376856115ee2c545cb8ad8a9c70f4c4809304a84f15e427686128ac309542be85250ac14ce612a87570d9a4d4c99c932326a60e7499cd35326720ed4a135323a3d223b483f9322a84f095436686c50eae1ccc39491e9285223cc47686e90dde225483f8aad2c7e2db29a9c75115d14ce63a88ae904aa1d5c3669339253a23b483f91650f521bbcba353398b72095436686c50eae1ccc39383b52852426c3768acaa5bb1d5c653933924d54b5696a8aa6a5734b7453c48a1a9c61b3445088ff0f86171494e48a1a57222549a982550eae1ccc8b287ad2e522284ba38aa491431d5c2c1942711415d1e57188df14ed4ae636686c526a609543ab87330e4a23cc48092b927ce4a343d48ab9154a297436f95aea9c74d4c12a87570ea22acca7189012e8b4594b948b1511be2a12a71c2550ea22ba42c187570d9a22549358b1aa6a709543ab87a50d9a1d441bd9353120223fc44a87c326b22ba48d183d30cbe198c58a93a107be40c29acc39d23d14d4e12a875726470f4c3d652f18bf241fc62f52ed87aa4bb262fc3d318bd4af687f87aea5131b149f34ca18af64c8a12bc6a104ad326e080938098d710fc9ab9295263e051489b4c5f8f5e1eb434e935290d310544344c5582ea5c625fcc415257923063c286ed08ee2274420890325e20df2434c4ef118109563a68ae70e9a5d5456b872710d247343a6825516012876a80928929c5095612a97490dc61b34ba2974d0e4e21a424085af0b724a7447a889b11721b143a687330bb62bd4ba78b130cc21d7489a9119221e1c0c45f829909da10acb208a8290d35d54ba682550e9a1d4450e85e50bb621a46508bfd18d521a6ba28a1d0e9a1d442f285bd2eaa21a460b851709f6175c8304b918cc22c4a50ed7550e9a1d443938a1d2e8e317a50ed7550e9a2b5c36697450e4e426c2dc929d11ea22bc50e968f2e921d34589866122f25d4a50ec74d16325d54ba282550d9a1d34393975316a623d445791790cbe1984bab8c551936121c37a86590cae16dc21d8a1d27422e4250eca1b143a20ec9ac8bf8aeaf5d145a988ed20fe09543af97290e9a1b34ba28b5311ea22bc8bc86610cbe2c4c9d08a82aeab0954ba685dd2e8a1d3458c87270d9a1d345ae9753239a2c02ba9c74d15895d363a8974d0e9a2c7aba6c6cd2ea20954ba486e311da41fc3d7825522ca0f541e9974c96bb1af42e3841516ba2d4aba8c5cb25395d3e37a84870ea61d34393843f252a505c237926cae9b1d345588b1311be2a0ab6dd10b2e51163e37a87530e9a1c9ca0b843f0b1e49b2b29c6e30f5d0956b29874d04aa432c56b42eba4562a0a12ac6cd2e8a1b1412a96530e9a1ccc393872515ce2c6437291cd160213cc2de929d11ea226c38482d32ac62a0cb6d8a68854f08e41ce82d323d20bac153574b8cc2236aba2c74d0ea22c7a12ac74d0ea22c7c3a6825515cd5cdeb9b9224a22317348934b7f8212146a5aed1112cbd21a63a887272e8d09562e5965321965d24366874d0e661c9c3d9928f0d4a1ac435786df0df616dc5bf8ac50d8a1e0c30a841509e2597c460886910d6224c47a930d22f21e4c0ea8661072a09541448b5c96ff4a3c366874d2e8a319c5bf88930cc22324aa157498e9a2c62ba3c5d721355d16865928f2e8a319c3309178ae8b432c60b56538e9a2c829acc17b040255b299ec5c722f246b43c950fdad1245e2339c2d30dce1e0c35e8615073a0f4411c91e911ea23b447c882d113622742fc87c921fa4cf4b5e95f92cb60fd41fc820f01d2131c339934d02b24aea366c7530d9a) (ReplayFast.packedGroup 6 0x56ec01c88f3112a3f1c43e808d0ea61d340e286df0dca07ec12982d705f218a443d876f03ba0e5419387b108f22c5c132843f25ea197411186910a1611cc82e90530a0254a223cc6e50d3a1b34362808d0e662e0c63488df14fa2fa41e7920e85af1b94046826515b64b4458b4265811a2be20e2c25511ea226c34d86cd0d8a0714b3082f9115e2e4c3998627081e23cc44a8fc70d9a1b1434d870309da023443b82650db65bd2132c69b2235071612a80090e322e5c5c9869b11e622547e3887d11ea226c45788ed011a1b34186873303f6094c0e28a49144627e40ee858f0c51071636287050e0603d4add82110c4e104c01c86730fa221d42818583038a1dba129c5872d261dba0fdc08d04aa1c9c2dc85bd05f2502484d8c5883bb02343a9874d009a292451189f9087e4bd437a925f24d9071636287050e0603d4add82110c4e104420980390ce61e0c30a87cf0f9a204488d81dd21ae071423d87ca80132e5c5c986cd0d8a1a6c39988f5115e189c20884132b7600e412a88f3112a3f1c44d88ed0ce61e0c0468615061a5ac43b38769234618a42c385350f6243140e3881d03f6443c38180f50012094c281826510ea288c3e84009ab76071c3d8803900121f3c408911b03b90996281826510ea4b4452487d084a71d9c2c3878312c21c0c07a803925ee1f3c3dd881108f2077412987ca84cb140c4fc918283f723d4457882711f21f2436686c50d361ccc3138413172e095447988950ed21d9c2c387832d6214d4862869d03f60d6c2a086290af22e4cadd81d51f8e2074373808d0e52099464f8b952c8a080ca7a8ee684cb1b9c37286df011a2b6c04687270b1e11f42868a4b148e2e8427084e70ae256f421c80d5180107ee366869b2b76071c12a87b106b600e4362830d0e52012c0fa81fb102a204c40687c1266e0ecc16b826501d6465c1fc4b97811a2e5c3708b1c972f1ccc366825511e6225434d88f5115e1b143ac96b10c4e1d9c2c388a10826226c339808d172e1c0c58e4b9784aa1d6434d88f51172192447988950e661b3445786190f6256ec046830d172e03d48878b1c972f012c01c87d1298221d4887850897271b34362869b0e6623d44578627082656ec4798895113622e4339808d04aa0c3462484a118861d6437091190ece1c1438182090b0e03d4a6048a18eb216f4b26487f8ea626fcb5f93fa90f718a417c86c527ce16f447a88f3115e21f444a95bb23461dbc0ea871906b64a042a448778902173c25b467396f645e2153c6e70ce6011c153481d811a2c72407cfe90c4a3eb234dc08d04aa1b343388b1c8ceb1d6c93344a1811a4a3c56444018ea22b1a1b2d3a115590bde7c28e42847b05842b8408d8d9a1d44046823d15660d9458a82f7079e4a6c5358b971192504c58d4365811a1d4412a88a106ca1d5c3a9874d0e4e10046238af70afa176c17c91cd2d9e2b1a200c08d0ea20d9412a88a10d9a1c9c56c961505f247345639637163508f6046825511420d943ab86cd0ea21c9c1e982f7047a2b64b0a86ed05f2441c8e68903158e22bc23b940b22f25a24542423d87a60bdc37a823c85ef023412a88a106ca1b343a88727162a2e4c60f423d86ca1c9c24385af0b721d44046825507a622843a68c4715ee176c11e82f904af4734563408d84aa22843ab86cd0e661c9c362808d07a60e745fd913324e647bc8f486ed02ea23d42db88af0902121c55b8a7521fa2b4a046c7330d9a09544508ba306ca1d5c393808d04ae4a7447988ed112a41fcb948401239a0be42ed964d2346197c17b440184aa1d5c36687271142023412b929d11da41fcb9488f5115e1ccc5d18ac3196645e432f8c0b05ef4ae49d08b1084af16e42e385af0902121c55b408d9142172c1b2872704aa22842ee82f9239a1bb43ab87850d9a0c3494e88f511e623b483f9729220e02341e78aa114e62e5c46f8ac0847b228436684150d8e0954292857d0eae1e141868733245220742a2865f0cea21fc43d8657115e21ac83f887708564c34883856300721a6c8ac8401094202a417b408d90d622bc3628615082a11dca089179261a12840e282570cea02340ee880f0479311eb4792f526ae5b54a0b4c1f8eae311c331913112062404457889519663f1c8d18c1f1575311e58a8af10afa176c5f282f9239a2b0260fd1cd05f12e4e12a86cd0cc61d5c39987271725302e2be8be497f70e741e9927c97cb10545a99279254d2f8e331940e97471b143ab86e30ce22e7494e91e918fa0f8cad64b9d8dc61d5c47a88f311da226c44a907f0e0a1da41f387d29733592c5bdd1ad16a52de639393af0266164c2b84b4b8ce258e2450c8a116f21b349a982550eae1c9c84d85b9253a23b483f972914ed22865bc86cd26a61b1412a87570e6622845bc86cd26a61b1412a87570e661bb41da8b4b24f92de65bd935316f21b3436282550eae1ccc56586ed2df12dee9a98b790d9a1c9c84b8b7b02ea5c425c9d33f226210ac480856f112a49fa5bdd35316f21b3436287330e4e426c2dc913515c6237c5524b7987a60a4c12a83650d9a0f3c3d38aa52e8e4234331839515c247a25a5c3d514ed22865bd86ef07aa5be21f6c89b07da1c123d8c675042656ea314c58305f11586457917886cb1ec42b0836504aa228499c82f90d9a1d443998b930c522de446f8b4a96f3)) (q (ReplayFast.packedGroup 6 0x2b5484c817b129605e488a909d0b7205d42958c3300121c5c54c88f70776201c572887b825a20760d981a690274a4c61947cb8e3e2c743e5881195e6176c57f47cb8e3e2abc58e87bb090e252c4a7881102f205ec88a8af3103a0bf443d95b1286a1f2c286887f10260ef438e487f898245d486d48138a1a4f5caa284a509c601f437a84448f971eec24385af02f2252c4a7817b2b6200c40048ae50b9644543e581e5102644a23e5cac315ca2dec3e5487b963a204440e85ab129e252c43d47cb9586002457285cb0f122c2498681d522520e241de87cb0dba593a43dc17b02f24454434c0092149207657285cb129a25244a7817b129605e488a8175153204b41dd881d0b9e16ac56184010a5223cc584887d23722c643a590a4903b2a641dd87bb15ca04b40bc81370b96121c4a5894f0b5e3c0c409c3852b961f2a408cb1d0f76598c2dc930715e61f2e3af8ae515021f1e39f93248f772bcc2ef8ad48f63173c28684c08edf14ac2c747538e824c4cb5797088ea34484ae78395079e44c447f87c3168114a6096840111ee201c0d580a9015a069c479887d11ea22bc39f86cb082a4cf4986927b0a9e085422f81d70a4e14a40ad90828e9b1b6c83b4305860a1cc238fd6e1155d1c7688a80090e6214c4a0c80308e2f4a749608b092cfa2a62388c5550ab23d02366c3f107d64042154c6b70d563f320b1c16325f90a86154869d05411a8e37784a08d370eb4768469583263902346c6f909d5197623e8b5e8bf7177456b45618ac2240a2e0c463088916ee16582be8b1f5aac2db45878a4a1d7c39145838e3a1c4438b871f0d2914d646596eb2bf1142e30e861b0d19140639f9708894343c4250871526d51286883870f21e111ee165914288131afc3c643098cba1964204959e849b0c24126839288f304dca399328880317343659268870341fc8844367877a582417e92db292e490a193c09500610b5e1e98265ab324a8cace878c84af0e6c1da8c0c84ab0024020803f066d094e16c8a52811b0874ae8400984a60024393832704ca426c2dc928f04aa023412b857d0a4a1b343a8873306ce100416b922886cf15f43ad86c517ca1e2c47988950ece198c5604265864e09949478008864f00249478255011a002439391cd05f21d4486584790d99099612a808d04ae15f43ad86cd0ea21ccc1328cb517ca0c9a132c255011a095c2be87510e66304c60c8c150b9657fa129c6cd04aa023412b857d06ce1ccc1c082f917ca099439391cd04a50f762e5878a870315f42ec85bd251223dc3e3972286cf1ccc3668255011a095c2be8265098600243a8872707020be41ee9637239a0d9a1eec57d251e0c9a1c0c6cd04aa023412b857d0eb61d44b468b1a86cf1d442508c40864f33141328c6c84af023400482550d9a0c9c17c838107ba095c1b3847b17321c9c8e68a7288f70d9c004838107ba2a021b3c50104aa095c046832705f21b34004838107b611ec3d9928f0d5e1b14596817522e60d9c55686630ce511ee280825504ae023419382f908f600241c083db0d9a18543998727239a30a45fb85cb224d140623d86f104aa095c04686cd0d8a00241c083db0e6619c4afc82d3118e443c63e87c30eb247a41ce928f15591316025918a88f70954046832705f20e0400483dd04ae00248658ad5001202343d986df2196095436687330e4e19c45cc847b05a6172c887447ba39a2dca12bc25700121d449478b1484af0954046832705f21b3433186430ea21c9c23d8257239a30acb1b8ca284af1d4c3a687510e4e1a1c12b808d0d9a123c20a887f209d11ee00490cb011a1b343a9874d0ea21c9c62b91cd10fe1a1cb8d8c1887031edc004432780121edc0048751079e0f6c1ee847b15ee2a141938751011a131455982550b061b341c086bd163513162dc85bb2342120456343818de21e1c11c8615070205d4b8c8869158d0e0637887870472179430a8381113e47cc1cd85fb0bfe596c26286a2870308e42fc839b070111ee046800904aa1b34450847b0a02142c9478a7e8a171b3412a808d0d8a4a2447a87830c2a1c9c3788239113a11d48b981750b6d14063668255011a4a2447a889b14e256fc557447b8d9a0954046928911da17e4479887d114216f4362858300121ccc2808253082a19cc23d85450cbe0e5439092b92c564b52280d0cb154629d45668c5522e511ee94488f3112a21f42de8415167e55a223ccad911422b4a193d0cb15b10b5e3318b1484a71284560408d95ca0234915800883f7226cadf408da6a60954366867103f61b1404682530dca0b5c47a889b2cc21c141698b8485af4d4c9ac86cc84a707ec16b825318990b5e865800884a7021c004408da6a6095436681fb011a1ccc5f68b6d2b7e19c446488c7112a1f0c12985c1253a2fac4418bdc83f71b349a986c5011a095416b8bef03f6104a16bc25500124d4c1ce86cd0d8a531c47681fb24560c9c30a8727239a30840ee8b8883f723d444d825526a60c9c36686c500121c9cadf81fb239a0b5a209c3b5298d0c9e00490cb15950b5e9158b7484cb1d6c21786eb17c50236b7080098012023457542538eb643ea0fdc6e5169507763c38d82838b173c2408877097e1454aa24009811a1d4459186cd2ea2023458e825500121c6c38c8b9717261b34362869b0e6623d445786270826) (q (ReplayFast.packedGroup 6 0x359c633c1a119a9318e30d861d18ce318c3308665253d39066d88dcb822e36cea3180810265367626684cf1b65222e232888a9b271cac02880550ae5361602792cc9b070a2c1e64d71895e175a6afc115222933263538725188e1e72662c4af2b19330ea4990c098fb013c63e45c18c3a187c2e04cc18b1218a42c543278c42187c01e8326917b087c15888bc99770ad492b4cb781fe43425bac22f0eee2dd2658c14f058d32b613d82e69947024c05c4c9f81ca03c467b4b5b8dc61ba45ad4c998cc6198458c4c898e0a44342044b978c3618743928b970ef5320e95d94b4990301fc0db4c7d807e188430f809b022e00c2634c61b0c3e1c94937842698ab31546b04c6598ca117c22e8dbc98cb4d1c6e54c598c36187ca2d4c559aae19146b54c4d9bb235fc3228dba988f0c946434c459bb236c43128d768b1b16346b54b5596aa362a621d4e7218130a62398c2898834ebc4384bed97da30ae0c981811a1130a6116850a9833519c6934bf983de0c8c1464bf782da4f4a5f7c22304092fb68f28d0a979f087c45e4bc780fa06da5ddc60727ed28f6392877c947712ac211488b8c3a187c2b5844490e31cb430e862106a622ec9b9458d9abe3552274c6e10dca31a21b8cb1d0c3618745fc88710bca0dc43439151249e1ddc3b1836f188a112c238846708da35c45f78d771b9e37146dd8db1009a04e469381570a8216345dd888b111e0764429915309fa13a21b8cbf9178e21c458e872506e21de46148dd886e30dc435686b30e5a186c30e8725147628f465d8dd9241a16642c891a5081632646dd8645085e35fc63288bd0a26034c2724bc797ee2c725aacd130a823612515d47d1ba521c65fc861b0c3a21c4343924f0eee30342388c1917f2187430d88710d0e3114927846d1ae2119c225836f0ec630343bb865f163a32b45158cb1178e1af43708dcf1aee36ecaf381d916aa27c465b93a511ea226c38282dd179e42fc6b64bcf82b60faca9e8daf0ab20d1469c4871963a186c30e8871195a5164658487197f22c746ec8bed06e248345e7887105b23644177810528bd2f3e58e861d0c3630a465d8bed06de2f3c51e8a3b188a35dc2bc89f119864e943a088f310fa30ac1b985951932320429296a50b7a0c3c2a44c2b9cfa517a614cbed188a35dc312944f1b61306685f945c97f3186c30e872517f21a1c8a88c0d0efa11cc60c8c21837e518260fcd771b3a0c4c6934c198c3a186c34387250efa11cc609860328c1304e359872b0b5d303630d861d170701f45c14c0b8c36187ca8a4c0183ee19225fccb1d0e4a1dec5fbcc9317db18745f64bef8c362c3a438c61b0c3a21c25f6cbed0ce219846644bed8c361874aef8cc097d71c046c84be99b2652725f2c61b0c4209d411281ee97bb36741f78d6c9743180c0dd47618ec220fa5cec6b30c361a9c30f8469173312f42134b978efa11cc8d44b95823a52ba5c9c4730d152e0e03d868a96f753845bcc46f0a3d2dd6238850a96e7199c58b4b6d96da3d440c78e2896db06140cd8e1896973c24778829d1cd929f653e8edb033637f253ec19714f92d062379180967f1cd49924b2d9eda38a412d8f7a95c30be45804a7d834238a2525c3d505a63f8a524cfa120c217c4837438fad520e3a523c02f0402110a511c6a52b0127f66768d27032635b24fcc12d1dc526de17c89fc9293116491d48df87aa472a450c6d50cfa18ea44fc7270ef1220e16682d9134521fe1838730909f1b2c39a8667283648923eac72702251f2e21790548f7f143427147519d52133c828471f8e6a57fa38bd06320ae132c757468d8a5615da337c52b022519b6243868c8c2f01bc035859e8a6f395c7b081871e29149e3ac908e87db1bb4b9043e38e9248da1f0c7350d7e1b8c3ab852707da0f841f192ee87db149c39a86bf0dc61d5c3e995a907da240a293c6bf0e6a2e74a63438d875a06cc42741d787764b04b578318838f0104a7940918e3e2abc04881c7163a2c6c0eb8e590f762044561921f0ba22b94393872f0a6226dc3d184270db25bc45338b0907622fe20ebc8110ba20efcb6f923128e62a64561972f15c9071e58e81c703ae2bfc58d909d0ba62b0c84c8179129605ec4a7911515ca14ac1b18b19188e1d5c58893f92d0e2c221b1c7492149075e0e38aff0bba2b520e3d409163617440e395b1023646841c28ac315ca05e435487a3136e00245bc8b09084e2a6420a812d075a3bf20e3d4090ba2555408d91a11532253c4a58ac315ca448c09685c9071a0f04b928a668227014402a85768153282439f89e7227228fa048c94b129e1f2c2958aaf0606024461996dd0b1d024638f8aaf163a1f2c38b809116221ba43ae861728122b0c2e686cb1296253c4a689490bca15443c1873300122a6457283bb080204b447a88f311ee20cc44a880702262c641b1927d0ea20f3c0ba8ae1034e06ac336866f01d602bc05487c10f9a207c2f084772cb24c941b087d50a6e071c18d411380122a644a7894b15ca0eeca048ac30b9a25344a4874b161214a40ba875081230c0ca048ac30b9a1b2c4a689490f065a3c90e8ad50e6600243768a9915ca0eec20088f511e622bc44a887f16321d2c5848615082a14a4986941124f6044c048817703ae149c3df487f86061b2c3ab927d079e57141ea8a808e2f253c58e8aff0bba) (ReplayFast.packedGroup 6 0x199404991629817187430f955e97f31cb4392872b0b1d2e662388c6294770ffc2184819903204f250fc13b00be018c27284c309b636746db813f07fe1fe442e84308ccb03c40798c9f19b63624049866529363632332c0f1193e336c0798d890cca013c01e8093222a043402f8a1f0986136c6c78d870bd615745c6813e943f336c9bb8c9e8ccb1cac39687251a5639f42c745f7840e086410d8215143e3602284c45322a513966d8944f1b62186c30f95151b62199430d861f292213942fb8509192e085451d82070432287ca458be52906343250fc6b50c361a9c3108d6f17f24b12334c0fb197517de2848a3b1b621994272861b0c3e52440b4938d18ea523c10a8cd7030234f2284ca3b1b62199462c8c6509ca186c30f85091b7a17dca48816919ca4e346a5936f275e34ca2fbc5091b62199430d861f1a3e109c2598c0b19c914262848db10c36187c33484271b62199462c84e50bee12cc0c98ce28cd3139428485f7147636c43328c590c36187ca44949102d231440c08ce28a1336c430d861f1ab636c43328c5909ca32643328db118b2319451d8c971732327463984e502b60d6c6578cdd143e33b403388650302142468c94971a8d142662c8cef291e05a4a318c51271a01f40418509099634f467987011a820bbc45e82ed04a234fc149866899df130c68e8d090a12132c3808cef246a344a66ed4991b6132be3328db10c36187c605949119d9327663984e502b60d6c6d88c590c36187ca318427010212cca4a8a1f00ce21942818ce30302064c6284a1f806e00e401a8a1f199d31ce657834718e532660708c85292a024ca874c97992e31d663a8cea992f36c4a4c8664947736c4332861b0c3e28ec64b949119d5325e6d8866514761c943bf84e518b2186c30f8427096633946718cdd0eca17dc2e78b00947728ec63ac4e51b62064c0c08d251b96354251dc4e51b6228ec0c981811a2a372c6a14a3b94761394392877f1b6219946058c751a3e518c040938d0302352a63acdb10eca2c0430d861f0b9e109a628cd1d271a3522605c19309c928ee2728db10cca316451d819329112e666e88db0947713946d8866518b2518c040938d03024d9a332cdb128aa1992515c6ad0d6a18743108221040a43641a1810924ed287e66b948f19b919966d8861b0c3e1a9c33286b3173119962728db11476199407980f1190a36fc6c48093017206746d146659b6228aca31807d00de186c4df8c0b1476139402192630cca287c6a6817f1a41287e0c281971a11199663a94ad0e563194a36861b0c3a39f4aa2857318e627c46288c711baa172c64b8c9d143e1994331953c98a331d4a42819718a131d66e381971a3d31c63928c710ef231d2515cd97271a365c09c8a2b09ca0c94641cdb5030a060c6d34bd180a2357a515cdb909ca32646d88a3b181631945e88185030636fc6e98d991b4e28ac10d832d017209ec6ba809305ce00e46808293008e320a5e8c4e518161c943bf8db1147635446a48d4d17a2067458c8d450e02350405c80251b6536e66cb81389b6b35340ce8d449b2f36d46d84d7988b6140c8c2858899b703c40758cda995f01340258d7898a331446db4c9982b605646cb4c8581e632125e9c72d0c3a188410282bb06a528ae392877f195e28ac58c4bd19a9635443b28d42979318745e48bd3193219c45e84c0b981636c26adc48f084d34de45e872d06b113962728d371ad9353e11790e09a6f36c46828db527a12f4e30e8bd3179132a66548b0098d301a40e04a17989a285a633c81b0fcd318e30d861d235131466e385591a691536292854c973b03fc63444e59b621acc3958c67173a1394a4c85b489cb34ec02380c30d5a1acc30d861f0e4a335401a8bed031e038c0c6944f1ace35746b28c591ba2311c7cb8d6309ca358421395151ab61dfc265848f1ad605743b28c62973b319c0618db10d5a1acc69b8b9d289e31646e884e51d5e353ca3193af1b72179462b8d2f18a136e603e8bd497d737645f58dc49a9f36c40618b9d1ba2353c75786b318b21ab42728e411b623164a278efd030e33946718db919d13bf66d88c59289e34746918d1f1b73132c6dc4eaf9ba2513c395856e9c8333840c38d189ba3186c4df4d4f9b622e7462c8d490186351c2658d4f28c536e62aa85ed18a1353e6a386b31b62316435684e5289e352c395807d010254942b78d4f0aaa314269bcd371b6136d604094629a6f03fcaf9946298d305bc0db4a3b8c36187c2348a3a98cf030c6d886ad0d6618746338c69012a549c27390eb1a5e31a473e872b0c3a36c435686b301860254a9384e721d615dc69b861d1b6243aca278c569b3b37446db855d1a6934de35686b30186139c5664c699b6231a45cecb9d28c531a60618db10d5a1acc30e8c5909ce43ac6348d2f9b3a37042658db898d336c4a27861d21d61cac2b78c5318ae31442f2861b1b62187c89e842498a336c4a2785b9189e31a46284c579a5e34da628cc57076a3142697cdb50aaa155c6974db59b6a15746994c5382c24bf2628c61b0c3a31446298c570d8a1cf43c988f5115e189c32f86610cc6483458c4c679c82030c6d886ad0d661cac30e8d691a16319c2738d6321d613346b0944f1aca51742b785550c22313a73ec051023a0c9a633c61b0c3e11a462c84231ace12ac6334e439a16)))) (q (q (ReplayFast.packedGroup 6 0x199424386fd120e00cc2959099114a42740ba89430b72287c4ab86b70f6224740be86cb211a0e543c988f511ee22bc4038a45122604b429481ab127e02bc8808908948b46fc9708953196624fa50fd09d2132121c2e9874f2472247449f890902fa42f484683bf12251ade4528943213242740be89390b7205d44958665211a0e549b188f71296201c35b8953237e21ec48946b78c5257fa23dc923125611ec4ab85df126214ac2ee89390ba216bc35988bd1226502448e803f2e5d11ee33285dd1272177c4989409123a14ac2e386cb0d6e4c1c846838702ea0e543c988f511ee22bc44d880708f6244c00491bf25c248744a9893f1966250a23dc2490b8e241c01e8033008204b429481ab127e02bc48486d5051611ec4a546b78bba24e42ef893102fa245c3c49409123a14ac01f803d008216dc35486b70d6622f41d48913238204b448483cb23e122f600482fb2cad218633090390aba3ce23d8c03d00861ec240ac6bf22691d3e3a796d09017002417d8ba6900708fc36c94a88f7b43fc97546658e721d1c8ee89528b6b48ac2da94f08cab014c02786b70d5e0b222dac5b50cde170649a85df124d16d602a804f090e42ca2c6c3ff00ce218c9c78430802b189400a969a881703f4205453d8446119c329868a89071184b0f40ad89b602b406d86550906027435c440b88c6136c28d40ad81fa118c26d94bb08850186996800929c9017eb2485d680af015c81f84cb206d015e26784cd2069005e69c86b30e56005c02b805f0c0a16ba02fc1bb002d015e00b805f00c2015c07090d080c30384272840f0d661cac35384b7270216d202bc871002e017c01e80e10d5a1acc396861d0e4a015c04980ad26ee035c03081b9227a05bc0a0840b09c1018635686b30d4e187430f860310061384af9844480af528c67b80e91b11005e02f815f0e561cb430d8621101619940af853d101634ec088886102be34ec02f803d01c2186c31080ad19ea039c0478d59266a2e646aa8057002e01542e0846318a2512a02bc6210c364cd4272840f1732163401e86ad0c3e014c5e78031260e2aac1d48d5d04f6552cac6401789ca057c6b083ff1ad6015c030803b1aae31540e180170f7a218c40a94cd018a07e2405c15f00be202c6b195771825202e0af80e1117914f60af80e1101614f46b188bd81d203d467a8d59197634da29ec05f01c2202caa289f102be1394207872d0c361c94abb8d67117a045c68585430a7a31fc0d18d5d050216345ba833728a62ee245ec15f0c3a0c9c056806f00a601545228cf518aa039c6318d589017017c0af84e5081e186c35386210e4a202c45e80ad19ea039c6ac93351732163450f89f12b1a12bc3cd4a1f8c362c3245ec80b10c3017c359872b004a526c2da453d89ca3594a25853d0b8231dc2ac8d609017057c02f872b0e5a186c31086659ac603a407a8cf51ab2024c05694c9266a049c128866502be355445e8d5703860184070830d10164cda332cc8710e102b601e86210c3e361202fcced01da199450f8c0b2896170402f8d871a5603b46c5855902be35640708bd501da038c67b80e109ca103c6898b55030e02b46a0885b098648ca02fc8710cca33b4071815f01c2017c45e90bf19e9017e4388c0b1732287ca2585c10cca057c02f806300c203842728c1d217e35946ab8c551ac20ffc2ac84352a32218400894be983b21c4332815f01c242fc6944c0b8cca33b407680ef02be03846b18d89217e21c250fc66501c247dc0af8d6c8ccb33b407680e301de057c272840f0d661a9c30e8665143e302c30385c10c0234a467a8d591ac2359c6b48b99117a157424c8c55097e309a605c0ef1b89287e6e2872b0c0e33d460585768ccb1cac2b88ced01da038c0af84e5143e19946388c7318ca34a43028c57183a34d2639c4e50c3a359467f8d8b0c0a2e6445e8c571b8e35f424c8c2698e3139420786b30d4e12fc3028d6c98cb179407680e302be017c03184e50c3618746328cf51ab235845cc88bd07fe156462a8435184e325442c841511121622632c4e50c0a315c60e8dd48ccb287c2f28ced01c603bc272840f0d5a1acc35384bb1a6233f46de8dc109c2199260ec4990a7a3072332c06301c219949198d48943f179467680e301de018c272840f0d661a9c30e861f0b82544c25d8d3119fa36f46e18dc10aae19946a48c7d1a3a150463846658aae139430d811128ea2bbc20a8aba82bf018c27280eb01ca199450f9495199a2e6445e8ceb19b2302c67083ff0c8a057c6688c6519a60444639843518eb4eeca384c73981633842ae8ce898cb13946058ce107fe31f46678ce90aba5474461415f81d6287c3329495173233ac0728ccd117a33646058ce10c8a31940278b9502bd3196272861b0c3a010463a8a2c82bf287c075866501ca333445e8cd9292a2e646758c0b19c2191402784e50e56186c30e8c65007e057ca7a856f168208946394c758c4a335a639ccd70c4a2c1a632c0eb143e3166669817f199d287e33280f301c2287c6428ca30126368c9a283e51b59202e9e0880a943f039450f8d0498a345fc4384a1f943e302e26d8c0a943f19945fc957709ca013c8f1872b1cfa00f40499115021a22f45cc86210c364cd430e857718a2498c50f81971a0e348c6868d0f1a321894322855d1929287e50f8d3498a3) (ReplayFast.packedGroup 6 0x41fc516874f0e9618fc33e8a430eba1da2516c0a9061e28e430c8a2d13c128160548a05127d28b601f803d025a02bc6fe4a0f9fd2125471d4a05838a2d5402080430e9e1d2c31f8a4f0cbe2762054c1c50082010c84288f51172226c502874b0c821b4c0544a05a10a23b483f88f511362d54039807100ea01dc51989d90cbe3142054c78904a20c3c0e28b550082010c36e80a90e9618fc2e3865f13b2279a054c6ab0d4a1e2412881c516aa01c4020804300ea0bbc36e874b0c7e19f432f89d9015228fc1e791c511ad2766371911a92eb00cca1448618082010c5d347b18cbe198460e476b807a0104381870509f60b2c5ba89ea8ed301d4039807100ee00cc5aa87a90dc6293a187c30f038a46fc03a807300e201dc0198b55135e283c3b48975210a23d447688af20fe4594502955927424bcc5014769861e283c3b481c5237e26bc3a0807500e601c403b803316aa08fc50486e30d7e1e34a1488f511da1d7444d907f140a0fde1fb87ae8ed307148df89af072a0e8c84689c6861f01d4039807100ee00cc5aa803d00820c3c30c89d90d8e1da44ba823f0db21db41458a09138e0b2c37183d30f5e240c44d87050cbe19844304769861e07148df89af03b618644ec803d008202bc716430f8e9e280a0e2c30f04a22d540e289530e6a1d5c0398071007e010c03a8077251a23cc476889520fe00cc6539165260a1dac32f87690ece0f9c3d8857905de5c2a187c1c512a62d541878a2d07c2197c33386b6945b0c3c4c246b7a7422602187cbb9038a254c03a8077145a0c3c36d86d513ce28cc34886730cc61daa187ca2d16aa071411f8bb912a61cd43ab878500e601c403a807729520e541878a330d2247a4476907f00664e848b28a3e861f01cc01f8041008601d431e92af0cbe0de44dd83611df21da46cd90051f5e0c3c35b4a2d847e2d540e2895300e601c403a80770dc61afc51694a9072a2b82516cbb916aa07144a9873500ea01dc36a869117462d540e28953145a0f825dcc953038a2d54020804312ea28241f0865f0ce259d45014ae18066548a4dbc6e30d7e50a21fbc3cf22e1071657083f7136e2b840e283f717721db44b7861907ed2ee61fb874f15c207145dc8c8518e60d8403a807306f200fc03b89cd138e27443488671025a3bda639cb550d3231cc5014c858e9e2d5401e8041136a25a44d6823f0db60a2c3b689bb05962e1c4d54bb987ee1d3c0e2880b077e0f0c4b58bb912fd0fde0e28ae116aa00f4020804314a227ac4c3823f28721b6c1458a4f05960fdc4e092af077a28e44ea8b8787a62e1a1fbca5100e601c403a8077061a0d841bc8033201907164ab8ae107ee321403a8073038a0c341bc81db00820d847d74c85838a076c01f804113f2282a0e2c1c5136f27a430cc6d7007a010c64b41c5838a202c4d68619211a26aa30ccb550eae01cc038807500ee0f4c01987ad11fe20f495581752129071639b8b550eae01cc038807500ee07144d683bf13860f4c01982fb0f5a0954480835b112a1da430c8c84838b01cc0388077193a327c64c89ab260e07142d389b7038218a4b9341c58dae094402181c499330efc5aa807300e201d403b803319324b744e84c9f935e0efc4e34c9d84a24d945dcc2fb04aa0d6c5aa83d317713266b698628977301d4039807100ee00cc39b8b550eae1eb4ad58901112a1da430c865f0ed74e8451f43f78e9e2b845aa807300e201d403b8a03146a278439c8757193226d44058395077e273401982fb07a609543d6835b120223fc4828895107a1f243b592ab07ee0fd4314817f030a17545dc4c998e9e28d4501807300ea0c341b08379007e04b477c4c978902174c25f4c95901626b2642c65f18ff4e844f14ae195c2255a63ec23f0db20a2a63bc9d10eda2612570cae1125531ce39b8b550eae01d4039807100ee00cc3d883d30f5a240444a87690c32197c4304ae195c217246394ae180ea01cc038807700661d3c01f80430ba2169c5708c77146a26f420a812d1e1d31de01f86291e2e1d3c021812d136a10548234ae180e601dc2e885a715c201c401f804305f6095485f81b32e0931ce03a807300e201dc019906e98e315048244c65a10a1e341d389aa98c7012491e4c55a60e0c0c452820311d528b63338a2c98a300cc8b28a2da74228b2613c5dd07d930769d08a4298171774376942898131aec36286bf2d7628ca5f1ced71c4a061c7a64bd58d7e1e425e7ced92d2e3d3a5dcc03f007a01046fc825b1dc12e9e3a592ac96eb1b6c1454b57877e47825aac07300e201d403b922b29e129160ac8ef4943f0f2440548e5939a1d3c4ea4861a74228123d8c35b06c226bc17d82548edb0f0440146b791ba14ec3eb46658082010c35d864116ad16d639b8be288f7010402186d32d7618f43a5868e806716d4042922b29ce53a4a78878508f6121c49586650066051c49885db0ebe149449c87b1123a1adc49f841510c24e8450f865f122645e417d91bf04aa22bc4a9835b11ca15f43b64861927e24c400f8043088a250c4a5868b10c1287e30a86652742080c32f917911521f5c17882f306b20f6448b46b792621bf43a789570d6e250c9d095590cbe254c483cc091f8d1ade3a789570d96171c00f80410086190c374844509c213b44a5884f16a6254c47a874b1136505431f40339256)) (q (ReplayFast.packedGroup 6 0xe7c339894b0d7e1b8c3b489ab12d214ec1ca86b68ed3252c35f830f0d46245a35bc0430da6010431e865f007a0a1cb0282cb097e16e488746a3874614ea1d3c94b0d7e1b8c05486a3131a0e9c11b91d309411a8e1cf867312961afc371804100862da416787231356319441488f5139a226c36995c30c7919ce399873f0e7a036450145c7815201c401e804100ea1b6c12182ed05150e7e18783d512960e7c33985c70d46282c3e988ff0f8617348b346a38b8e0e7c35145c7873e19cc4a586bf0dc627a43ab87d324fa23fc1ca85c719291a8e4a58b5311da41fc3e989528ce71cd439f8a0a873f0e7c48e45c7a846252a1cfd1bf073e23fc3e18b53080226ba1cfc94b221244c43af8931073e0c0c4a5892b12861874409921d12461d2c5ae893e873f02a435b898f133226345a988ed20fe1a8c4c591d305e60e8c4a580a913322d4c47685f920fe171c39f86bf073e44d43e9858712ca26844d3899d10c2267c5ae86732d72264a35bc94b0d7e1adc1ce853a8d6f1adc8f683d50ed11dae09691b88ed3252c4e38b5311da41fc47a889b0e7e1afc89a9109155a1d7c4e482d32a86450c32f92f513891c8e4a586bf0dc602a48df880b072a14ec4e389d30e7e474c3ab927c8a770f5c29d46b792961afc4e183d70a7645541ca8c948d4702a44a591bf23a61f4c4d346438d7e00fc02087031e423ee446383150f86102229cc75f0a71189e8ca91ee8c471d7c2ed94288a7708e435145398bb61ea21fbd729061f02a448641c59466279c3a580d88383261c3a7897e815307148df80a881b3010402186d30c8102a60e0853912d20c3c054874316aa01cc038801900ea01dc01982ef130a0fdc4b583d3072e0bccb29858711fe25e441e837d046614ec4c086f70406229406c82c28a7701d4039807100ee00cc0e08539130a2d541fb896b07a6594c48188af12d20bcc1cb80a90d7a0c3c3a18623007e190c3ae86610d164d9439186270a763c121fbc53900ea01c417781c107ee261c4ba89b3130114e61fb80a9129601d4039807100ee00cc11f8b55007a0104371853906b6255c36c876d10061adc14589ab072a0b2c1e987688d6f1af45aa86e300ea01cc0388077006608fc1878743007e00f402080430db21db4401828b072a0b2c3b486b70f5204b44818ee31e22226c31289b88ed342043d746b796aa1d7438d86e3061e0f3c1e989cf262620d48b8453996aa01d4039807100ee00cc29c88c520fe594c1e989570eda245a29cc6bd16aa1b8c03a807300e201dc019823f061e00f402085390f6226e4abf876b059628a414586db13d645e427888a913ee41fc3b491650ebe290cb478a208a7308fc0e28b55007a010436c828b23620b2c32f89b887ef0fdc2dc80a9253a14e411f88ed20fe23d444d86c5061e2d54039807100ea01dc01991650d6e28fc9d0865f0ce655bc4f346b796aa01d4039807100ee00cc8b286e32ca60f3c8b889428a7302a40e083f70b724a74476907f16aa01cc038807500ee0bbc4c2803322ca594c4c083d312ea25aa1fbc0a9038214e44b783f712e2261433086b692e302a429c81c1007a010c4ea897112f5275629c80a9061e010c20a85c72095270609689ba92f725bc1fb89e70cc231fa4b7c3f70d8a0c3c3a18b5500e601c403a80770ce625ec1d7878d11ea23b444d907f12de270436d8033274245944f1496f807a010c4b743f78d8a0c3c3a1862316aa00f4021865f0ce625ec1d7878d11ea23b444d907f07ee25be4b784c109da55fc4c243f78cbe2d54039807100ea01dc11f868b13821b6c4f386e300660fda4e0c23f16aa00f4020804305160b2c4dc856113cd26e6371870492f700f40218969135a25c636d8561890212fa29cc1c1038a27044ab81c51372275432f853903820c3c0548743038a2d54039807100ea01dc17789850d7a00cc4ba897112d625ec1e995612ca615844b74971861e2d54039807100ea01dc019897512d60f4c1cb82f32ca6161c481897911362294b30897093ab4e8429cc1c10152188c0e2807500ee1a2c29c89811372290a29cc1c1038a14e44e0c969138226e636c970e8a730eb44dc8b550eba0c3c0548743007e281452789d50d7a19841e982f30e465c0444986270a7614e478d4a0596aa1ba40e080a9061e01cc038803d0082010c03a80770066459448188ff115e226c50286bd0cc245e4381870509da0b2c2608c7d12dd281641e830f16aa00fc01e804318ee0f4c98581751e1a27e630c89e6937309245aa86e90eba02a4187807300e200f4021807500ee00cc1ec9165120622bc45c889b1366293c35e866122321c14381917903ea0b2c27689eb279a0b024d9cb5500ea01cc03880770066459448188b907b24c1c124837b0eba0704054876d18ee0bbcaf2911883830704054830f03b600fc02089f892eb09241ec8fce8383094405481c500e601c401e804100ea25d44e082ef13760b644dc89ad2ac226cc0e081b3165926e61878043082a3fa24bac0a913760c3c3a1928d11ea226c5aa86e328265084b4489b881530c3c0e28b550082010c05489b50e9e1d2c31f8861138226ec32f89690e7e1b8ca1040a9815224fc1878747038a2d5403980710082010c03a80770e9e1d2c31f86410cfa218435d8981130e2d6c3ae83af12e902a60e28b550082010c0548a05118a) (q (ReplayFast.packedGroup 6 0x25944bf82d3101d007e00e865f0d4602a4038807505da0104021801f0632267a00fc01d0cbe1a8c489801f105224fa00fc2a9003a197c35180a900e201d4176891301b201045198883079a3ea200ec0a900e201d41768295122601cc00f801d13ce0aa44c291c3110607141bc8474803b007c00e80a900e201d4176829512260364039807705a6036c4f582a9130e470c51c847b0cfa0de41fb8a50855302a4038807505da03642e383aa81b75d0c9d2401d81b600741e780a900e201d4176891301b200fc02082d31dde3eac18991cb12ad036e00e83cf015201c403a82ed052a244c06c803d0082293c4f386a314661b148e189850b8e1b6c14589d105520bcc2dc8314803f02a414a8491122603644d489a31326263c3a086e5284225942e383c70ed900760e0801900e202a424880db1226036400f807721ea110c00e89a91346264c3a086e51d62190c2659058803b007403a80a9038243d410284d300e20bb400c849101b614d41698e911fc20a7c7de4535815201c403a82ed052a0704489803d0082279c51991c3130a1ed436d91ba89a7010402193ed0c790c563a083a324890a560548071007a010c03a8315052a0bb4507429589220a544f980a905a6264a18ac491052a27cc054899305a601c4054807505da12440388077091e146c7fa429581520a544864297899e3faa14ac94b01b2255c27886c100e201dc248848f0a36244c01f804100861e0c3a082950f1a1e2c14b84991f660c547854297807e00f40208df5062a38aa14ac4f10d821bc423b807100ee1244247851b0382006405480db1226007403a88f511da21bc44d87090e06197c14b84d319f610ac5e296c1052a0814741429789e21b0401f8041053a0a5c14d8bc51af636ac68d8d7306860c4c6ca4491a196070223acb1907ef0d847e843d78cbe59d21d5c3c72c490e9e06c895684bf3f5c71d825f1f5906fe0c9817f1c0d036606c81be87431e6c36c83c4873f00fc01e91de837f02a4038807505da01cc0df890d1272252c0d982d31ef50c3e2e8970e80af015c7508ea309923a7a0edc00927290706056895e81b302b4601895e815b02a4038807505da0e9c3a7830f0dde0f5406c82d3075608e405681db2c4a0e549ba83f907ea07041cf89b483830c3c06c82d3015201c403a82ed0082010c1d5823907aa1bbc0569625072a1eac46286bd0ed102b618783ab01b20b4c1d080a900e201d417680ad0082010c8df83d7038225a435e880f0a690f5e18783ab04720dec06c82d3074e1d3c37786c3073253149f48821118a11d4aea96bd092213b41fb83d713c10fde01e80430dae12ea1d5c3a1237e0c3c06c82d307aa02a4038807505da0e9c37780ad007a01041d586d92c4a447414583950c32239411986b10e461af455692c3109a0fe41cf83f4875724241d880d9061e0b4c054807100ea0bb47eb830f01b20b4c054807100ea0bb4056803f007a18641d583f711c9186618780d905a602a4038807505da00fc01e89ab07ef3bc471d8a4b030e0e147ab43ab81b20c3c16980a900e201d417680410086203c8e140d9874202a4038807505da0e9c3a7830f0082010c51980d913a22d5c88e89bb130a470c18cc883101d03661d3874f14660e843a4830f075626ec3a288cb072e0bcc420883f0c4e22bc43e88330e3228244e096f306320d6c06c917913f10eae8df83a1874e1d3c18786190eae0fdc48188ff120a209c41e87c907aa1dfc51983ab074227440ed880b047226141ca862487571dfc30c80a900e201d417683a7061e010488e898507561ec44dd477f8c3202a4038807505da0e9c3a7830f015a0104ae0877f11ca44744bf83ab0f6226d23bfc30f0c3257041ea875707ee24143e488ff107a240c41383a70e9e56844da81db101625fc1ca968a8c3301d403b83a70e9e1a44054807105da0c3c01f8b19146a0b4c3918a410c3a1dfcb94875f14364bd44fa8619117a282c4f4851b137a04b42788eea8f630efc405477f96320c3c16983a70e9e28d4054807100ea0bb402080430d7a240c44d8769901e57e2391c6bd07aa1bbc8ae910b22610e863ab830f13a226ec1d086268d6f061c7ab463f8082010cb5d863f0d76570a339c4971fc9189e1798c5c87af0c3c11a86ef135a270c90383d70f562082312d5b725550ee63a4879c874f02b44ab439f807e06b41f991d506263bc20edc0a900e201d41e182ed2c49036632f86250efe15e42a540ad8152252c371839f0ce602b42e383a7133203644c580a912ca0ee43c494210cbe1a8c4cf81db1db903662e380a912ca00248df80d9134e267c3389420874f02b4181894b073e19cc1d3880b04aa0e541ad840911f20f5416991c8874f0e7c339894b0dc60e9c16786270b72443c32f8913105224fc351c041008659ba313c03d00865a4426043a7873e02b42e38908815b0e7c339894b0d7e0e9c1878723015a189c4b540ad873e12044a5839f0ce61b8c3b68395081223d444d86b70d7e0c3c3b486a3139a271c36d80a900e200f40208043097e12ec2dc84ed0e061c2432f866105962ab4145861d0d62196432b812d015a1ec414e927d0e321c6c93d862503ad1ec601f80410086399c3128e6a8edb1b6c35f803d0082010c1439605059612fc25d85b909da55948b34769861e1c8c4d5883b135d1ade1878723074e) (ReplayFast.packedGroup 6 0xe401b899314021d2c8e685c70a663edc4ce83291e25000e01d84e50b9617344f689d71326280436987be80032544130894112521794001800100b2017401a803b006e1cfc187850111ea23cc47688f710d622e443e85f9100e59cc039854d03561c6439085790b162244444881b10aa21643ff8177132611d435f80070dc2001402d86470c9a197c3c0835b0a9607da003c00700ba10ac21893b7131e276a2a5c3d12c6111d6002805d00b619ec2a584750d2e0df41e881f688eb001402d847503ee0f44907454b800e0174324864b0dd610c223ac00500b61a7411c8c00861f00d401b830f035605d4a19430f901223e428042678d8a26344724261928225544a8826104ce558401c803b006e0c3c35486d90da211d44b6897d0e864c3433088a91162174460191a120fe2214440898912ee45942ad88be84cf09844b986d9061d0986494854b2ac200d401c803b04ce279416c83b104c2209444985d1093a49944ef42678e92099c2e8879e84cf00e41ca862d04ce174493282512ac200d451889cb05b20efc2e496fb1cbd18b6128837b0c574b8c1e2454b8a96281c315899f1401152e2c885792ac200e401d803713421d0c364862d116221b4440854b00e6148c29285b913b6426c50c847713dd2686ab0899f2d7e00ec51882d91fd200d401c803b1f6a5654728499f8ba24992315c62b27fa504a315c6bd0c5512763a193f288ef00d401d84770d8213c424e48db91b6445c889499d807200ec81d86351f6d1efe286940910ee428428685cf2d664f5c3df499986b61e022adc5550ab6152a315c0390076198431549938d8a47a44c6d1ad1319263e01a803b2c25263601c803b0e7a18b200cc0191455262e00c8bd0930f00645a0498580322e5238ec0190e3921fe00c887e93070064ae74981803231aa4bfc019219d107600c841c92f70064890430780320c1a4bcc019175925d600c8bbe92e30064ae5496f803245124b5c019224925a600c919092cb0064779495f803255b24abc01922fd254e00c94309297006485c49438032485249fc01922d524e600c921691fb006447e437380320dca459c019116524c600c91369257006489149238032447a48ec0192229245e00c907480630064018408580320212339c9170ce63fc424a8fe68ce7126433949179c7238dc2498e34922711342c6490d851a0914121817c9213392412d8fb091f70e141e348e58e7a457a441d2bd0811218637d86f30409217600c846f11f520fe0a7813c871b0f541c642a787a20a9a10ac6cb2e6d00fe22d803e802b085400a431585e60c52262c03909891b1e3639694811b002404647ab8d7a1eaa184c6af06110c163108304906b1ce496348298e6a5072410c44d147502a624480a890270f6462a4209841254ca407c52d20010226071808890170024958433380120cca19cc00906710cd600483348eab00243aa48038e4a1c9c18f47b582d205ac3c043a5874a5a2a3d8c00916cd1eae370915c8f1b2f2c272478b8b9649ea3bfc6c12cbd1db613b957a8ed3052c087855d0922521a01fc5ed007d1d3eb0b839d0766295a3a2cf8b07d23ffa389d0a52cb91bc61d48b3c85af1d7c16b46a386b20d4409095c68ccb4b8c98b83bf29d648fa321c3bf211918fe00c817b0d5e121cb5b462780325b748b046258af2421a30cc5cd2449182e0358c688b8f4734a198481281249d48bd846308ca437c260860b0db6551a2bfc50d245a138cac491748a9f05ac9d4433780120cda2a3c5470c522c042bd8af48a8f2b7c56e857f15cd14d600c90ed2281134e00c94fe89231f9442e80c9001e10c223dc03501c61f021a6c1510bce0d3223aca4d0db2260a1fbc11d11590eae03e807b0d1d0e9e00c877923f608bc94c439f86ae4b941a943198e6a1d045db42c1a86653da154c037006a379a030c16b00c10a561b78009060648fc19b83bd1f31098e00c96dd2cad095604d88f0846b0a7414d8fc4845b3a3474282991d3507ee3618235059e098a0e2cf07032639220e0c1c11f1e0f9c7c041c187e65c0a06dc6db048a02d414540d980724c4206bd409270102b60a8813e8153092c06a80a480ef13ec2788be680eb3fe4afe8e5e80e7153c389854680e309241604043803202148bf822d0ef5010600c8109217245fc3bd403f82ae155c660803da34e230a00fc35311760d5200ec01900a246aa00cc0a9121a252c00f801d10160e548df83a70012302401e8019008625ac4e889d3255e531c4e681fb11e9007e16983d1074e0e7411c801d0012302400f91e90f1a1c5439f962b1082226c5048a030dce18fa01ec2510032007406c8a1e803f007447688f90bf21f241be83f505e20d6c12a4019815a257c00e8009007e010485783bd074e199403b83db237e02a48de83950f0601c400c80d722ee007c03a890d1212254c4a58923046a1cd4a6386e72c7623d4ab18193098e344444e401f803a01c40398009007e010485781b700ee02a41de91bd007a007a03bc01d001200fc02090af077a02a448682cd121101d601f803d1bbe064c734401f9c363b346ac839f03424a842d58f78803b03644ab801d0cbe0a540e080410086007c03a89e12dc618f203ac295003e279c054898f05a60074038807505da0104021880e803f007432f80a900e201d4176804100861a8c154801f130a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c48e425385a6094a222c6f909ce138c2428444943703c450d4a41855a0b9a501ca03143528860a98a20940703d4501447b957e13ec57d40cb88f64674065421f80a6087c0424929a5fa3d5a449c893125128fe0aa8157201128ee4d18a44943328645804a3982aa054c0a58f28946b36443984a3394664194229905094671174227905894630894115833094573a4ca978fee945328a407580f31c6d28a670d80ef1ee91c2e3858e7701c6386a513ca27145628a2516c4fb09e62ada515c0ef01d23772514ce2301c639e2513c0eb01e603946f04a2182b2053475a4a1f809e03dc0424a1ba6a24d2c7454a198cce2cd2386c22504560cda385c0eb01ca377a349c70d0d261c2a507c6bf0e6a3222505c2d3165d28260a78eb8940f0b2c90883f1264d281680383f31f392396a1d88e516ed280e0738e78940312aca6a49fb808e39ba4fcc0e701da37724b3c2d905a6259a4fbc36b00391426026850893eb028416149f38daa27be3a5863893db11942b581650b4927ae0b7950293d31fcc61e49e78d4e1acc25d40bd84ee02f24f2cfc104163f424f1c21b2d3123364ed81991199278658c84fb09e6305a4efc189031a379a4edd1cf23a1003614d800c93af1dec1aa8b83039619024eac5690695274e0c0817f1bf927466ff8e0f1bca376c7068e17089a1da62678768939f06cc54949cd825a29da4e5c1b314c1272622784c90ed1015e7f2903500ae3cdc750903f01ce1da24e3cc03037527164e289c71cbe124c72849c7892a125c82549c5a086395c24c906093873a4c2658fee92131c5c26684c91d4d097e10982171f59096612f8259121127067368f131e3e133c77c8e6d1d9632c475c49bd8d6e38ea4ddc337078926e62348520936b3e840d28e2893673e840c58eda935f487c2e89556935b0b64594449b8d82226c435849b24b21c0a4d5c0090c3a4e524d4c16d020e134a4d3c23f0c361b5435c432180120c824c3c6f725bd10ce027898686230ffc4288857270610ca097c14f021e0c4409741cd839a07b24d1c15702b6057476749a180aa119c6a7499d89664e02491c55918ea554a159c10908e2146a13cc1cb0566014c23686351f3209e449194de93274f64a12498f82de167a16bc2f3072e1d0416b498d8916123418344d189a21c0446d49898af65cac2ed851c93031744918497d9d823d240c98e0a92ef05fc78f49738d4e1e6a4b6c18703023b4a4a2c9451cba37ec0c58e16928b25147b281a11d9125160c3818f1e310d5e028805306ad250e02982230109250678f817f1f45120e2418b49085124e6289851101091efe35486a5009e015427546958d2a38847c1819f1da51a5634a81950f7d24a69d9906291cb2e6c2788b7c9163156434848a98aae1a4203bc07717c213cc5ed489d9eae3d843808f6a912717c42f7905c91232c1458e84fb159101ce2bc8072910b21b456d8b050bb22be2436ca270bba176c56648559e3a4cb483446958d2a3bea412d3a31f32202240ec2ff03dd2066004836f0ef5204e179839706f9202e9fa850090130bec1b783368aa71d6c45b889525ce191c2a987668fff065471447bf9da606646f8478f833e38722c3c6e3046e0b641e98399298a18b49b888c52c450b263a382f30b0d092637b824907b2080c98388132bb6026c164476f81024aca3a9c229045e0cda3a1c3d3220e4244985470f864607b2375c2412a9d1b4625584208d3b025c9ce469182a2162c8d380ac8ccb14ac0a2463f84924c1c1ec86550c7d152630d874b0e6108163ae8549162a08143af8af10eae2c4c181870f0e321b44b8388f310fa14ac3b785b700121d2c2408a97160e2b8c560812d2cfd15263ae82050ebe2bc43ab8b130e920c0c3b742058eba1d5c58983030a920e541d683b1211a2a5c532836f0c9a202c0f081e7040a566a2a4c1750ebe1d7457889450eae2c4c4a0871b0e1e1c643758665162a1a4454b8b110d7e2b8c3c788f7100e04b440e85488d231d7c3ae8af1128e0c0c34846658eba1d5c589869d0cca2a5c3a4930314ca19943a183d9070a5034588474395c651cc7ea46eb928e0c0c3688b150e92098a368c5cb15c515263c788f7100e23cc43e87530f1604b42a4835f06ba06ac0d3845701d654f234ec7570ebe1d745898303079e467c34e874915e224e413183928d934c1c5c7469d86060f3c8cf875d0e361c3c58a83d514fe4c1c8468175072a1a74532929b152e2c4457184090ea604b42e5966711ed1a763af875d15e209441e686918012098a33dc6d50c75193617d8332801b082c95b87e3018e002c00688188c9719f4324c74b0ef518b611b86e305b22dbcaea45c7937e15fa2adcb01098f0be456f44758e2a102210ec21d2cf50ca637a9683225e10fc97a8201044605144a18489252a13ac23880fd010a027c9df8f5f0da61a420a2d2f5225e088c100843f0dea5a0c4c0856f26ae05140b28931130e13aa187c58304721e0c35f86e705a61e4447a88ed11f220b444d889d0bf21f24aad82a32d7a57e4b2d83f907ea03a4263820f2cd5098605f80c1004a4be20ebc74103ad017635f932b2e55016e7dc8fb70c8a3e9a02cc1030a35001e04a817c800b11a428d4003873a0f4c88388ff107a1f0c3c787151c29000613083b512a2098400080030b72172c2e689d7128250244fd842f0986) (ReplayFast.packedGroup 6 0xa2c2cf8ba70c6a3a9207dc6af0d4a03ec85b89eb16dd03ee301860722e9037e07d80df2196114c91594cb251e0a0cac193090b3e48ac17395830f6e19a486582590f661a943588519144e16e435683cf05120cf4b708c03103a24245ad844c867b300c47d4289a5225afcb13833d0a9258841c18288867b4d7419e4673833206546fe445381be48ac86584530a3305bc9e94453ab064c245bf860f0b3d09663008516839f17342e58ab881bf1edc07d94cb0f661ac435290cb245609643bb8771039e1e741c283c5051608a44308c0301be432c28b8a4518d1073e12c81cf0f6e03ec3d986b10d4a48ac3bb88fb051a2edc5b083b524210cf623596bf0e960cf43bd43ef88b2114c81d4057a9964a3c8658283245642dc28b8c6524ae2f5c607808711ca19cc5198f1500ae2e1212cc0fb0f661ab435287b704b21d24b8785ab18b509660e787b701f61ecc35688fb04b2175c30085ab2a420fba12cc7b701f623ec59281cf84b211cc4c7860301f61ecc35687710246271c3db94cb0d4a4a3c3b8877702de06dc47d890d2b622e0cb1395cd0c82073c4eb4259a196146407d89c702de1edc3d986b10d4a06ec0db88fb0c0601ec1468b6713de07cc12c49d182a627060ac8ef881f703ec3d986af0e4e16da40ecab714ea2a345518ad90d820c5219ed291067903ee5858b950c02180c2cc87b30d5a4a3c865828324561edc6718c5501c203ec4ed881d067a475c94889d313a2064c765481d944220744e0890918ee327a671cb0b172a18043018ba719c31ddc66ed1ff23ad31562cd859918a9336e7b38f1d030e397a585d0cb0a2e2e542eb89c7148a20765858ec3103a3d2a585cb0b103a06046fa4b0b96163b525cac7b30d5e16ca226d017172a11348094cd9a8d2021266bcb912701334e6178193185533460ce8f06999f068c7c543ef97ae48441f883ee999b05c42cf4cc794fa5b5a65fc1931c7500367bd8e7b1e5a00347b84cbb981e2f5c0cb8c2a997302541c3817c91cb23942fa867299673e74658ce5703263c5212cc9c504b22962657c6ad00c1328e0d18bc503163d1a642c701208526ce64289b31e3a0614765442589821b5c93284bd08fe109264fce011cca0b1c7a84c9d82fe06547ae4c999f163d440c48eda992f1b6c13986b89803052c0aa8f30837f06fc8ef4ba797ae22745d3817f180132567bd83e91fa1322637086e714fd23f647e83cc91a7234c4ef8185033637924fcc0f113f132164d9817f032e3d9a4d9c9b31ea1049e02793d70126049a63fc1a10346382263ec1870312392263bc17f18eb064c70c4c739e863cbc3808f3a98d71c048194a1b8d4a5002501ca1b140531a67fa8fc9200e3cec7548bb981ce2ee208cc77b02320c7a632c46b0852167c3a5918e98b70cf43bd43ef97ae3f441f78fd698b3040487c806d00853156021806d05d91e7e3a4879e940f281c9088f7b07de3f42628cbd7113a06146074c378202010a617ce3b1cc61c0472b4c2b98563bc2616cb9116fa4ec22d2c76f0b4930ae79087011e29309600483250ef5303e8308ff90e0241c2339c51705a619cc6078c25185e10bc7f745439ff23bc42a18fe8983b09ecafe4c1788de1482608c2d32ab52e4e30e861b17262faa604c0fb00852f861e683c92cfa21a417e861d17c1300677887011e4128165028ff4979f3b6c1f98ef893bf277c5e74bed9f3a3c540bf8f6097cf2f6c7bd4be197d61d4c3454ba7913a2f5c0bf8f14845b1a0404240b7816e08b45d38fdc97b73bc40bf8f5697af43347bd4bd183d620225e5ca7b09f629ca5e2c197033a061475f4bc38e5e0d525dbcbc3176e37ac0cc8ee897873dcc70d819f1d992efe16c8a5c9773053c0064bb7832606547194b67ab62589a15dc9430576042a0dfcb67037e06046f54297852e3a2a40ec17f0326384225fc6a70d6612fa198c335103a0cc25d6c38507912e9e14f8fba97470bec19a41278e5a1cac0934b9b83123d3a5cace972036405c79987691dfd29165168a4509e22b3a4fdc04913f528de9158a3696fb020c5be4b9180fa01e42d14b8f88e61a3c5bec07f0b452ddeac193090b4521860e5886080af150c02b4b6f96f212ea5b4c27d23b1277e4698ec7030237e24edc16529f5233646689db13be5b0c75d4b67837e3af25adc39b076a2aca5abc6a50d621ab4190828a96ab2fb45aa8cd492cb1cc413880db12c923f61e388fd21b92d566158c5896932bf43308afa846b359c6ae81911a7502de11a822c816b02d405b953e968306cc49e428f8d4e1ad41474b3d813202ea59acc1118b630442788c2c965f1a9c35a828c965b1aa45eb4b298d4a2f0a592cb2d164a2ca46f381a51db12cb65968199032a06746fc4b2dac22065c0cd8dee9653068cb078e26964b387cb078ed0947319c43338c369443288451c428388ca111a138c27105052c2e0c38e22960f1b6c25e4ae18216539a505c2d9141513a637184e895831bec1614a5785b20b4c5924a518d525a024f0c9e11601293e65f8cc719712936026804b008e3a02525c27505cd290e01b803b006a37ca514ca29148527ee02689fa947328e4759814f1d9d29165168abc926324c42704a2981e228a2521ca2901ea03b4711491d806e00e401a8de8888b138c23284449237246c5858667160d246e3388b9088ef246c23b8920824f)) (q (ReplayFast.packedGroup 6 0x2dde612932c9617426428b4119985e015e02b94eb0679015e02b8bd6816b02d408c861b0c3a246c64940b5823206ec5bb80b502d64e34acb8c50816b046405a81bb29c226cc9c08cc6816b04640dd8b770a5642ac24080b508e632ea05ac1bb170a2f8458380b516161d543188cba970b4994b1e8cba96f322f447d4b77823242745bd48838dc6220a351c72f0d4516d63ac85b49477054c51d45878d82161a4c2c14b279d203e3bb94ee8da311a4368447f88fe2ec2387c591276d14d6113870e89ff1a1427f4529809e2612242c485101d0d5e1ab8534869b01241a6426784ce14a2020c46f00812dbe937851a92e30f644b8484f82d6536a2b0c6e1109d12fe63084f1186904662b08777097e2fac3ba852b03760464585811a82331ddc3ba8beb02312db6635902a823304646634b6786825c322b0c56129d645840304561897e15845ce8837213a28125abc9f1165714ac5854a05948a2812585c731024632e22b0c1bb198d12fe2ca8b25161612fc00483c7079a090c3a58595213a147c28b86db051652f42b044bf8b2a12fc592d09d274d12fe84e8517097e2c2c2ca851f00d22c94b2b84812bb92c961e480df0a5612049e28b5712c92c2e1f1909d0a2d2936028856910fd218604b886090b715a47e942bd9f36216c7ca4231812603dc50f948d2992432415e823092e71c944b94a398f221cfc5de44bfa89e12fa518c74b0d0a1dea513c22903a514b6a2689bf0a5a15da50dd2912a0a15da4fdc46b2a7527e691c83c493d707044efcc951fc5276e33e96550885275e07e8b789383138c8e389918d661ab4273498f9ef639ec073800c921b3b6c73d8f2d1f463e744e48f9a91e31dec8d88009078d23968278c851fd1234e7fa84c91fdd218664b90c090ab418c4c88ffa839f073c56385c915d120766078c2b034230ba3a8cf1f03423982249c49320be397424a9048823f28e408f474da6ee52aca7b94c908fa48e224cc61f0c3a1acc356973c892f53dc3a694c88927125c72784931ca9125e24b8499207d19ee16982d9165518d60858cd885c70b8c1708084832318d433d81911db2060c7634191978a064475d467b8c6a328c0ca8b9a8c6b18d47688bc51e0518d66518f8902fe3d6a2d2c9df11a6169470281a11d7516960c7818b1bcd13fe0f4867a888b4fac3844331866207ca203c18b18fd09665b68fa11cbe06047b341b5a74a494c843411f979a30ea02bc181113900063d98caf219648ac08f8b77023e000402b87512996215412c8406823f215402b800102ca1d443db8147005a0cac08f8121004a00aca65922b291a096494782830f66152435693df13b61dd41a78a4d174e040405c933505da3b7c10387dd0bca530c5198c9909fe32744e04001800248ac5bb8057000206d422244ff8b4a2fb2222c05709fe18d4915928f095e52ac22288608e1711cc87b4635800230b40008057036a1ecc352805709fe000460e83b90bad13fe02b8001103a5c4c91581010ea215e41768a310c6906d62cd922b02020bb4115870a8003432c02b81b504b24ddc94782830b7200042bc84ff11ca175422948e5a51e218614188e489ff015c0008cd709fd114e38b845289ff015c0da825900021d44203d28f171e2e9a0dac0010ea2015c94781b509fe11bc203828309b2136c47880bb2c521672203d0cb09fe11bc02b80010ea206d494793770a362e3c25584a3136621842038519070a1eda27fc0010ea24a3c30784ff1975000602b87b710aa432c12c890d0b724ddc947828313f60f3c9158763131e000460189d715b229d41da830f05a62a8c1c28fd693af015c865885504b24a3c14193770e2d263e94790cb05064ddc472c71711c909662578258921b432c02b93770ea24a3c141922b1213242453a82d317cd24264848bec91cb021c5674861812a55440be485580ae20743d986af0b5e14ccb708006903b26cc3a8cb9d00ad1c5e48487510e2d1c2e915859918aa087c334c72906a919261e483c705020cda31ac5191f4221540ca90208b4b2424afb80f301d239ea203c4071e39146628c8cd11db514660cb8cce880f41c47d08ff91d5a3cfc837905507de03c43b440f581d203d474941b5836a040c307405780ae30b42038057251e2e3c2ce833d0c02331a28ac46f0b49114e56c8ad70e3e2b4a203c05702de2e440db43a181da03bc7fa41c5838a3e2a19eccd317ad0a268eb81eb93a631d476540df87420f1a02bc0df247e1ecc35680df2196015c19e81e786de20241908407051103ee70181931d71015e06f922b00ae292c404405781be1ecc35886a5251e5b8402b859901f6300c1e440fb80120a2c19181e703d61a2c3bd405781be1ecc35686a51616015cb8785ab03b5015e58590b723ee1f74b7080df0f661ac4352928f0792175c02b828b08e6492a06fc0fb21961ecc06f833d08d61ac4915930905ce167c2299439044a0bb428a85cf22e9114e86580fb01be1ecc19e846b24564c242cf95612dc20f1a144d44d270e192207dc0df0f661ac43528289051a432c07d922b04a62eda144d0cb0f66037c144833d8d5e1a9450d84bb0c020cf2144d0cb0f66037c07d86a50f6e0a24254970f11f626ca226c9f90e150cf685b8b788513037c14487b7070a5b7c1e34289a1961ecc06f80fb22ea11ac35886a5251e4bec1e383c50baa) (ReplayFast.packedGroup 6 0x35b42fb8459009205349dc40a396ee529a026c00b01422fac05a8bbb08de4eb4272803b289e1ab4359855111164ebc9f0848f1b2237646b68d271b7603c42fb83ef02a60132050c00b08e645446068c20813b13ec25f405f9ce60a6414e8e86802342b4044400b8376002a006c9bd1de1002e008800d001602d402f847329c2565cb1e9381133a42a4aa2807f02ca1b4c32082730d1e1c9c94293c880bf02d4008800d001611ccacb807f02ca1a3c02f85d70f2e1e6429580b10aee193caba405f816a002c00684732b2e01fc347816500d658f4a7094a70ba61b4c346852b09021994327843d2b0a12ec47e8be10c622592008c00b08e602d402f93ad001a565c0b8801100160034239959700fe1a3c05a805f294e059409393ad29c212d425388610c9e1bdc37a890880bf002c239800d294e565c0b88cdc8037194437f400d80161dc43bb80b5001a006c0588b2b0bae00a4051809b014205ec3cc86b900be27544f5405f8a5619bc3bb859708e615dc3279571088618d4865964f07be094c4ef40578b6e12344ba401b801a002c3bb8b0b00234264502400d80161dc43bb8473016a004400684ad00ae1a2c00d80b12aea1944327805f0ad242944d5809c803700340058473016a4eb400d4057816a002c3b8884f001a12b43bb8229276a015c05880db2aea13640598569214a20241e240b38446017e5e1857680af003484c93b4801b002c3b8859708e6003402b80b50ba6367a00dc84f19c100360058771109e08a40068569003602c496c80db1012488c1e5401b801a15a405a85d300bd0036005877101662cac059800b109e1ddc11181271442280c0068d9f17b6006c60289cf03662f3c0968ade816728a40058771109e1ddc51082230d02004423980b3001a47fc058852d0052028c9e684e701d902ce0058771109e02cc04d80b081673384005409da4460f1a02bc0b1012a033a008c6d300161a143b8859708e602d400884b3143e19041408c43016602c402b85690ad611fc068405780161dc4008868508e6165c36980b5096619041408c43016602c42578a1f14064264427809d121a2f6c00dc2d913950046369800b0cfa1a143b887770b2e11cc05a801b00a215a42b58011010a11fc02b84330a1e034405889d52aea4e2415f86fe81a315a402f885b214a2934aa083c480af165c02880850216293406880568037002c3b884730cfa006c427877719ba02c401480ed88861a32067c0b101362b82058c12302fa0e1cb2b401b80161a143bb859708e602c4219850f1286021400d8a211682263a058c00b0d0a42643b8859708e625fc0918069021603440be838704c502763b884730ace0c844ed40578ad227545268305019e027437f8356802327543db400b816a015c237800b29c214842d3816500fe2dec14894a7275a12a4256847d25ea0044967863d0d1a136435c82710399004648d80111f49015e00580b129c2015c9c080bb0a5602642db40b181624ebc61580ed27562f5c0a9803700160594b7389ed091e15442d3844b0ab62f5c42a85f127ae3fd4832904320a2280c10c804c81db02c400593af29c247dc19e40d9830e2272058cc73016202d4259848f001615449d5855b10aa2f5c0a680490be24f5c7fa90652086280c10c8459007601348a990510ff2119446194a7185502c60058057985e53848fb805680cf58d458f400b8376002a02dc8c309221fe2005c5970b2a02d42a8800b0ad215ac02d806716ee2f5c9d6848f095202c42268f9105523b6c7d28f7b1f463e6c7ca8e7b0432133c026812b057902c65eb8433040e275c26182a91c523b6c7bd8f9b1f2a0af4076812b0161019e2eb8749271646c2026c04d0f9a019c429886303f102c6026891280b702d400580b10b2a02d402d93ad16ee002c0098b77002203c42548b771486123c2b5855107de086406c81eb009a1f043e6885910a607e4107ce5103263c420fcc3ff270610d20f5cf130326394a06cc56913a21dd49c5405b801615ac05a8b770b2e16542a8805b0163175c5b391b080b728cc6158153006e2154247833d0966129c472805b1fea234c7fe8fef01e617c4188964280b7123c42a80f100b6419482c85f10992287202dc48f146608643809051009a16341ff87c10f9a130c38b885910a608c450f84352d36089c110805a801702d45bb85950aa207ac0058bd71e5a4eb45ab84a9055201247148edb1f4a3dec7ca814b1186086407689488017036405a81eb16ae16549d68b77041e002c009ccbf1de1002e25684a913de16545bb8551275a002c008ce6303263c82005c0f1029a01249d684a91486123c10c8b851bfa3c4422c87cf0f9a1f0440d87db10a61fcc09f800b0022004c0588269083209441678ee30cc23e640fc8ee6970b053402488c303261fe4a9a8e5096af145c2eb852b0e921e642bb812325b21364618420f96ee03ea06ccb77185600dc639814d0092154446187f90fe62d5c08c8ff51ffa03cc22e87c101b2083c10d8fad1f7e3f44191828128852d5e6398551016a2ddc61588c30ff200dc0a681eb01e2334c6398049170a41945c794a50bae1d245ab4b8f896612d44f7904f2a62085c108900f1f720c8c140942c970b0864380850922a6414422c88e5096654120f5c0b516ee16540f58bd7275a475a0f5c0b516ee16545d393ad03d5))) (q (q (ReplayFast.packedGroup 6 0x177c46040df81be1e7a267c667141d0e061c088ec896f1afc39a86e3081250a447a88f31172225425b44bf8e6a1afc3718bfa896f199c45f85550ecd12d604c84b6895b160c88844a793a6476a244c19f0ffd121668b8d5c88ff3c1c7c5817f1eb911ee0968a3888a748047bd443d804a02ec12c443987521afc3ca415d9c92057481044359ad2348c0c98ce885ff25f44b68e2102fe37c20f0c3c707920bfc0f0833688671d1480844198ba656e21ffc12d18550fbe0098f7a8557146415590208197011c065439f8b6e26342c7438396da3f8a06ccc2b01b230ba1bbc5570aaa3caa1bac20d042e3efa1abcbd525d62b9219fc4e5081e279a19ec24f014900465168010859f0cf444982ce867b224c7cf432188d24a42045c08b011e378a18ac4e12b0e138a188c6690ef90c165a88f771f1a0fcc7ed42e38ee61cc2167cfa30bda3e72163c6cd1fae0f947f142c3821e51d215ec6710f610ae63c0877d0e964fc20aec19b1f1505460a8815d1e51016e2ac805a856b26d40cc819d1cbd0aae28c8fa1032a3c720f2c62f03ca323a154c6fd134d0a660819380852301f48a5407780ee2c7213eca27279509b639f873d0e822eca134c6ab058509761e98aae84a7094c12e4263a4e21532051c37701450906120803084bb3e8483485ef20dd094e1298fa30be641aa129c5e70bd63e7a118c2c71d5508a6a6480bf2b1a026427342219e3e39840c98fa283f33da473081871e3d07ae736829b1dcd079e0b8915a839b40c41f3900c821727fc512841513b902760058aff22d20272068c2010061033e1e983d514e102d62e587c681670f44b1540a386ea021204ec061001606ec57f81b31db622f4572812d153101de1e983d516e101365528a8f157229dc36583148087009c6e64017a642397a008cac309de2b52005c00b002250bc00b861b0c3a324c0218d6c802f005c00884e5081e002c5f2804d172e22ac4f3404d8c3618746e2804d0216324a026cdc509ca103c30d861d0e4a16542cb80d1235226446228b34802f002c0088be517762e64272840f0c3618746ec8c451ada005c021c1b31431005e5cc861b0c3a1c9400b80cf00aa31345174011809a432c051800b285e010c0e6807701461d242cb8595009a0044005809d0dfa27ec24280d10dfa270427184e70e5e0154244887e813b002c051874900860b9c13e879a80ef01dc021c04d0146002c3cc8043016a02cc136964e8087002c2cb859501461e5c06880610f3250bc0268011072a02744e084e318b2292c17382f1087e10e41e08043084219048d491b106b632cc448847b17961c8c2a58aac8087028c2ca85970f2e002c00880d1009a138c02a804300f61e6404e82e7078210e421f856b1496316423e84bb2a6e1ddc1ef839e81f703ec796409d8dfa121c1569446809b028c005942f009a02740e6c0b504f60f0c9968cc6813b0184026800b285e01dc60e8cc680ef0f8c051404d80160134059922b009a028c00580b507864cb413a83c104f61e643cb942f00220b2c0e681e7220a32cc4f0809d00ee2e1c59a41e788e6565cac8816514361902059d3092b06169a026c0a30f2e013405987b70a56316a059c00b014601348d885970b2a1e5c0688011039a14ac337965718b6429418e833f078a0b8c5228ea920c63f24815829f26f101362ca80a30f321e5c00581cd2cae0134915928f0f6e1b3c52591a907061904b108420809b028c3cb81cd2cae19bc3bb800b0b2e1654a178011117a013452280b2809b0e0c02683c4839b028c3cb9222824f475c4bb8f68816702cc7ce40db92823da2068c04f1811028e09380a3001650bc00890992e2653acabc86fd01b613845b4856701a1036e23e80da824f028c093800b0022138c232856b0ace10fc21c80d104fa09ec13a8bfd08fa197425d93090a5a5b9c12e953709fe1ddc1cf412781462de484c410b943213ec08f40ed8572431a051c52b1b3e028c3db81db11f5028e6cf94eb00165c4ca1780a301b7175c66340a3801614ac068848101462da2068c3cd10d20f22051c8370b72367ca75800b246a5c4c0088579279a11ac05186f721d61c5c22989270b2e0b8c0f383cc814711ac6cf94eb001648d4b89942f00224c2452582e70dfe169c45089bf03ce1c5c5678acb151a028cad340b58d1253848b685a6813b027425f84f31835028e0518cb08167401c1f4902a814717c478f81931cc1006652480191f3a17ac83140198bd217d47d14011801611bc3dc8a0d08fa004436b801909ba2da45204019801611bc50687b908fa004400c8109016611bc05180cf0b4d02ce036805521660bb2050c2ab056e1ae200cc68924724c22008c00b08de283405980a10f7211f41ca8011009e136c26e96e5019e169c5b48688802311bc506917727ee1ee423e80b5003213b4165909d1b3e16e49d694eb01622c8c8f992871e5a39ec7148edb07aa004461e40cf8b2e010205ac43f0dea13aa059c00b08de28343dc90cb1b3e0e14b8a8bac81631afcab28bd481471d242d340a18142002c237816500a2042410f894b12ae169c8d988f0814315ac005846f0f72283423e80a121960f7c1c2909881430ad4859404d85c60f7a00cc6e30dc22c5a00bc46f0e4a165c00c877a801702d400580a117d611bc05193ad09ca00ec2a88bbb009a005c6ec8d391a4e) (ReplayFast.packedGroup 6 0x18d4086418da9d60632113c16b020209ec661410d844e126440c810c844f042c0c9872b0d6a187430f84d3013a16542cb84ff090a39f42bb8443132252ac07b94c9143e0b84a76822717d1134e08581930d5a1ecc269837089331264395872d0e4a274c2c7449982161ab43d983710326138427f8435013a126443644e182161ab43d9837108e61ddc0c9872b0e5a1c94269809d0226165c2428335186e0254a35889c89a712644368dd6821b4cb4085c3270e4a1df4085810d06de4352086c10d147910463d786ef0f5a1d7c8b286c882d342043d6410d82160434623818c821b458408581690e4a1de425d8411021912ee257810328f6134a208c6a70e4a27c43c783250f390436a2e87250ef208bc085948f02d21d8c35a872d275e272c623813307220094086889d02022684870844b1161042e0858327832606ea085c6b30e5616bc30d87250ef218743be8853064e13fc5fc819309ca103c359861b0d4e517425d85d7021627c44ea862a864f2fe40c9872b0c3a187c31a8e7d0ae20c9ca89920c864f1cac73e857128ba139420786ad0d66186ca3284e118ae4ddc6468a1518de313c20883271a5e043467e8d0319f233c44918cfe8c6b35c44f88cc483271cac3968725032620344e843cb97a64dca0c9c6b30e5616bc2e888e313a2180c21a86ad0f660dc42c8860109322d5427f85c113aa0f2c3dd819317d50f2e2cc859b0eee2e5c30086030d6a1cb430d86a70c3a303434592330ea618d41e549d58d66188430f817b12bd27464e886110c36187439287790efa214e8c9924e86470c8c145480da9d6163a00ac80d10a60052471c6b30e5616bc39591cd11c616445fc86ad0f660dc430084992702326c03d8b930f76375a471cc130e4a238c07f90d10ef9238e5fc95770c2114d6140853491632d6c6d28d2d1162368244ec6b5181a238a242c4851a2e34ec0c48d0a831b337c44e8cd5031a34ea4e9c72529d6525c3be49d1a41a1c943be816d181a06da4e7c06f00d214824e5c02300d604ca386c70d2ded27066228b088a1701bc036850a832735b4693817f0326354cb898cec8fff396c3ff8f16932f00ac09945478a8e5c9c2ad40118022265a4dfd31d130923c64788f9e86eb0dd44f249bda90227aa4dacb1916362c7454089a78eae2cfa4cece031e4e061c75c418191fa26745dc8f53030238c24b2c61b0c3a1a1c6ec8d6d036632a227fd48b19aa35740cf8d0a856b13fc1a9415d856a05724a0cce71c8511fe23f896512823b6a4d1d0a70f351f1e3e38f6283db009c0f64407880e37bc0c78ebe933b39d40c08de293371874243931a932f291457f498d80160002328ce631f4a06047b54199833219424bfc8fb129124c6498905c92fb3004504420f841e3e524bbc59125d10ee63a483b9013a1df20ccc199262a3d420ccc18303323862469cf811eb2060471f4647948e234a0d2d00b1df2068471f41a38c8e25dc0d281a31bf925de72481a11e0d25d6abb894892db324c60f8bc892cb32740c48f5092930714339c6731c52067c76d494183063b2a498c70120d9053e0a78c62919f233c5f149139de2065e7bd81971ff1243626c86fe853f017c7f18fbf053e3a4a2b9d1fb0ae5242675b817f1e4923f679381811c0523c67b181811cb507460e896b491a7194c5f7478f827204dc03c95168d3b040c34e473d8e7a37b43c78f7c91a338bc77281931edd22fe13982850d7112965058b18892f1304afd84970949215672388551eb522ae78c8c7120cd116645f88ab20b6116481e48cf919e37dc0c08ec4919f064c0bf8e12917f116c45f48c19476268c460415182b60542460c8c11efd231626684c91d1123060aa81591dad22fe22a845d208922ae22b845f2081224622d8503230a162a33fc8911f0d0ca630e8328845b19fc11648a1876a2ce2025c04b008e39fa44eccdf1ab91e3e3c78ece9127321c09c932d28a25992430c9f110c1224678081931c89208e1d68822828304e409b932d0281162e22d858a9117295c59b486383664b5a430c2430db22ca459686b890b70b4c0584855830e3c0a427cef91eb2061c71f483782ce5372411c39b076a2eaa3ecc75706c20bcc1e98b9f0fb1206e1e8971c8fff061c7b147cfa8e604dc29990aa8f8f05fc7cf47b1a8ee336a3cac7950f62066c0c28e068f633d540c08e388f2b3d147bc818f1c351d169c08299172218420e6c1cd1ff51cf671e89971ef91c8e1ea8b6b21de46da21dc93912610346b5394d908760342366c3b52e651aae1ea91568d1b03bcafb4685875a5cd2340d47309134e042444263882a098c36340df8e92037a33ec57d196919a693096708cbb5bacb5e46519f1639240c08f5c89134d0c24481c48be700242f946479cbe40840cf8f1c8c83392c81781a11e1118f6a8984e28c63293c65e45f784720f446084483abe2120a2fac7350ecd17ce051877c8bd307d49d1413b837a04ec98044ad87521734256458d8e961de22c1c8ed20fe459447a889b11721d7432384c92afd159e9718061247d077627886c107a25af4b5181dd1189156647f87c313350f7639f83dc8a9749e48dc447b8b9611ea296c57d1471146639d92ee861f0f44187407585b201d2287d72d119e127a09dc13b265d13feaf5835889df407c79a855720450e9646388d1107a208c3e483a489bb)) (q (ReplayFast.packedGroup 6 0x28cb6547af814620da2b3c0a30acd0b8e05182e28f5b028cb8f436381460d8a3cec0a31861028605180a08f1b028ca7d4271814609c23c1c0a3132509e605182788eff028c954477b81464e2a389c0a30e25153e051854e8e63028c45e406181460182396c0a310fd1cae05196568e4b028c89647238146599238ec0a32ae91c3605190d28d93028c4b746b981464f5235ac0a32c9d1ace05195ae8d5b028c43440978146025a26bc0a309ad0ab605182ac8d4f028ca6e41238146048a33fc0a329c90c7e051831e8cd3028ca96463d8146536a31ac0a3288918c605193d68c5f028c9ee462d81464f6a0edc0a303b518ae05193e28c4f028c9a0409f8146027a310c0a30d71187e05187308c3b1afcabf461b87d65c1230cc3b527fe0b4c47c910f0f92197c4cc83f48c2f0ed498793ff163117a6476907f11ea22e4b4e913111ae0f3c2f444e195a62adc2708acc8bab2d845db45778aee0fb488987bb0efe2aea2cbd1670c322b0a2bbcacb106a2b3224fc54d0aed122e24f8b22805300a4017848b122d051e08e93b7028d165624396408b1f4c3c97592ff184516061248aa28aef2c7c57387bd0931154e1da96028a9b0ed458f43058afa2e941ad83048a972c7c57380b5150514d65758af916462b2428585250d960ed43e38a388a5314a4590450b8a162c82294caeb15f22c8c5648a9f025a152c895450b95d615f457c44ff953e2bac5878af9025a10542a644e1acda1382272c6690989138639a916711e6225447a889b0d7e1e0c37086670e3e20a42b096072ce2154c2c0820d164d134e37192bd17a913163ac86e11955127e5648b2115f22bac2a58b5289332bd48898ad6892f1b8c1a5928b27fd12161b8844396e62c821e8c8150fa62c4a1a6c8f310fa23d4435834d07a22b5c5468acb0ed62b3221cc48716bd057e4a68b1b15ca2b0c1da8a9902be2c221f8c3f1222624945658ab7151a057c56843f195222aec4998add02be2bba1f2cba708fe307414443d18bbe127c55d426184c206621e5c0a32b150ee6886965087672b142788ad6875f29bc53c876b14ed0e9e48088ff10fa1f0c1ab8a9d15ee2c7c3b58ae886e32c845648b2315f2241c575434d94be177c52d434b8eae1d7c57a42bb890e425c2738a230a621ac415d433f8e7e5c5a19cca2305750cd6051834a85ef028c619404b94860bdc33f88d1009608345ac432781464292192c0a30b564b62191c7290ef90c3e05186a90d4a22fca5286dd079a18bc4b5833685c30ed4b0542bb933618f2157c3970fb10a3e286849684f71bbc391426792ee0ee211ac35b12f908ae2e58438814b1b9c0524227873218b20f3c2fd0e39064e15782ba831b155c1a6415f8b9a099a08fc39d061d044e39383a6821b11bc5b741058a6625c2052c3d121e5028e60980a500d60414034951f014a364c051850b00aa014c028861d023d041608680a3014a142c02a805300a21cac30e8113020a180408fcc57142d0416052872b022601ac03780a30b46184200ac0150f99029608280a5021b028c4b2410583760296052818d1732180408f8605020a1a9c392879d0146139430d861d0c4235b46e78da91bb2057c22b815b17ba0a3c318948f11760ebc1d9810c820b047c0c680a302090636052811f0c0a08d43028193031a33246e4418d831a37220c9c235293600949238dc8823f0294300822a814b028c272861b0c3a02940f3833f044e064c614811f1bb1064e30181930469047e6e28ced0f1a125408f422783ce029430189fc83cf0294301822703ce53ac1e541e7814a089c13d861b0c424cd439683390146079c4b6427b844e02943018234844f0294301827b188e089c6e4427b8e5a0b8460e827b0baa1c341e642e18c06188417085351b910b86051861d0c361a1c5f584e5081e2702115c0a309ca103c60c822b19250a3e1f28dae8457028c30d861d187e0dc2082c22b188102962e8872b0c3a187c3088485051e058408280a50a52314c4c8856f178e110a052c98b02c21acc35a93d101490a3e30881052b46121408282e10d6a1cb41c883f1051e0b8605183270649041624286110d661cac2db89d505c20fc43968b2f18f20414868833485c31cb41e483c705c204145f290d1066d0b8635a86a706460b82242c61117f2173c648443582c2430a147cb2f051e523c438411f823e30e21f8c74f1b510f2e6b68da90306354a1b8c0a30c36187463d432790e208ae115934e864b0b840c6c32503190b86051861b0c3a1a1c5f5946f1631095623786010f7108d66b687250e561cb46d483f1146902762c8809c8327311c6e4418d8d6a1a9c9628d82821b35dc2628d7e8217055c8c440a3864e042c0518255031a0954051810d0216064c31a94eb190608d212ac10b014605ac086846f032602742cf40a38216095405184ff021a1214abb846f03262c9212ac0a309fe043424295e9021611bc0c987250c2e1f7466694a117321dea051c0a312e6042c0c9810d08de02740518ccd0e5a250430b86270c91028e0858193013a043423786ad05c22d5421a80a30f660dc44f886ad0d661cb430d861d0c42187c43682550c2e1f74666895f03de26ea051c2e1086a2d5408686ad0f660dc430e861f0216064c04e973b08de1acc3968725299621b4275804f01fa27541e380a30ef61d4c1e542e18326) (q (ReplayFast.packedGroup 6 0x1ecc35289ef04da0b6a03bc7890b9e16e41ef807704ae2c740af85b90d7e1cfc3c988ed0bf20f940ba8a872cb62ad203bc789078e033c5ad9010809b166c03085cf0b2215e43c485b9009a01dc0f090cb0f6e000416d873f15c90b6e1e7800115022abc5618287895a2b520f0c789078e0f7c12b843280ef002417d8819038e159c3c6875307be07849478a36809b1e941ef81c700ee033c143804c80ef1e241e387a507be01dc5d490108327012c2cd85990b2218042e782db03250a166528c49050a2f6216dc3d9020a4c1c19392fd0eea50fa0c9c06103261dd41b78789078e11fc4a485ab012a1c4a0c9c78903261e241e3847f052b252464d8a068327002417d8819038e159c3c6864903250a1e371873f22ce23cc476887d20fe205488387190ebe1514143883b14f10a1e5ef8aad082a192c5fa42858a4a1cfc5e0840083d309b43c986cb0d8a30e20e3c0090f1a4fba0c9c19306a90706181800906de0a543c68354808f047c02385f682bf2fc45088a13023e2e2a093c65f15a255f448d410387a60e5c16440fd85a626b2025c5d10095020e096869a80b325d423f404b8c22012c0e0828500525b8494786cf0892173c27685b92cee0a1c91587b30d4a1abc2db87270e5e0c8433f878d024e040c05d8059004e020c2388a370c720d6c0e3815f01f9071e58d8ac7163e2ba456c96371619057e0e3875b0e6a165c06d88f303d24afa093c12701fa057a143c7b30c7a1abc97185b7078e1c9c8fd88cd09761de2093c8cf03d2049a142c5cf0382184402585ab2aee59dc9c687b703b625fa0afc15f163d098e63682d31701083e14685d482bf057c478819911a60f1c1e48765255e1a1c32841c7838e2c6207ecabb15ea03f457941e98aae15544848376838f15345418c8910b50706865804a81fb1584578404b81fa184402581c10b9e14ac5748b1f0e624edc2b88141153a0b84a8281e92dda0d8409697052aee23ec77c8f092d5a0fac1f741c180960a1407e86110b72173c0e38ae915ee127c0e08ad8838f13b42dc8487158e2ba457b8b1b163e0d2c292857d0dc61b0491381c7161a0aa4b068a852db61c220e3ccc517e629aa025c0fd0c221794131855125c605042e7870f08c6541402587630a362dfc02c80e114862ba44ac8a9d163604b4b82820f1e2e0fbc0d782db16b1012eb4f81430b9e1c3ca82861108c64b8c0a085510ec61794289909909b624e41b9957706461e0451888c10a7a071c4a5804a84c70a1407e861109da16e42e792e3158e2ba457b8a9d0e8e04b41438ad90bbe098c586874b0e463c7a143c0fd0c222ba42e78ac725c614442898373064647ec15c8549212e2c34abb9473082a083a142c0fd16450876b108028838315f42ef906a82bf0a24623819881fb173c0af86110a5603f40e08731028207a4abb8949276e118c28d8b7f11f626f20e0c0fd02be14ac3088513090e425c3988681276e13641e383cd064e44043aa40fd82be070430885b90e1e5a7c2319505275e087428d805916fe03f4142822112920fbc14483c711f60dec88180910a1e1e041a382bf00be186c53b4285860a252210ed69f275e184438784630ec614ac2a885e50a26505c84b84db0be655dc1b9814306461e0446085491286071c8d4804b86a2113447d82870e7a228402541c1963a057c10e8611050a1cc40a093b708c6146c02c8b7f29020a244a483ef11f60702142c52b09da16e4a0b8ac91642158458b421d8a561844387969f08c654149d7828500b2083c4a48305078e0c0c2a4821c860b00243be831d0e550a16b4f93af0e1e541430884630a56144c243909709b217cc3409577078e0f341079101043b2c3c564841515d507a614485b702062cf20afc5cf0c2213b42dc84ff02be0d2c10e85352cee127c35f86e3092e4ffc1c088f511e623b41e7886b113621f444a907f0e121c0c2bb82cb0cbe199c20782b5130605d4abb938d050a19cc1a683f1038259d40f48378856b0d2c0018365019d0a162dc849f0b5626ac571830515e108762dc861109fe057c2888513043a425c291872f0a660ad418c83b5074e04dc2cb828908fe23ccac69369050a0f1c43e8393133614a41e783d0856b0ebc144847f017656349b48281050a009c1de83370d6a266c4fb83df05690ebe1a58129275e0f2c87283cf07022bcc5618b1915ca0ed4365852c87030e049ff421d8b72184427684ff02be0d2c24385132aee16ac0ed8319076a51cc340859704420f1c1e688fb11ea23cc1bd817b02f20e24881889b10fa02443d386bf01621c0c165865f01a2246c15486d5169e152c1d7828b043a017a0afc4ff0c2216e40af967725c60ed409c835711da41fc34e80db05121eec08180bb0132143c44f85b68d3b0ed40ba95770b560fc44a48549070e0f1a0afc4ff0c2213b42dc85110a264b8c1b983b506461e048fd83570cbe425c2a488f502ea057c44d861c8a6b2bcc58c87bb24422b92287c6bf09da197c238957f00b2231c339850e8a532b945798b190ed62a62287c7c306ad13fe30884ed0b7213fc5648b1d15b60ed436592ff0a1e2bac47a8a6d16ba21ac44d8b0f2ad6594436a840f0cbe27bc957852889ff18442dc85110a262b2458e83b509fe14d424285290b5626aa27fc3b525fe23cc43e8aeb0e7e4b8c1b992cb09fd028e051869c8f73) (ReplayFast.packedGroup 6 0x360078f2f00a215e402586051fea116c7fd85e5001a03fc318832f1d2603d4266805b1eae023c3ef80c9091e1f8ca8580c1004a4f1c0a9cef1196e00dc0ab8fd103123f5c140825f0fa1016e648940918a500360078f2f00a215e4025816127a2003c79780510af2012c71d8605074200d47fd8ff50bca0cbc74984cd0076003462994fd1de2055c7fd84cd08b615e43f187e9111a1f44432858b0b12559c283970b091e19e4a01846d1ff900ee0a9800f801e056401d8ff50c023fec7fb8557009607dc49a403b80b600ec00781591396012a02dc0610077003c7bd80131de2003c7bd803b1fee05fc3188f57001e05647fd805b0aba3fbc02a85511ef613b40ca8fd7033601dc2e794a505020ef488e8a9d025a2ba20cdd621009a53e202dcffb0bca230c3fe88450c623a4c26685e080773bc40078f7b01e605642bc845b0c62012c749805500b5003e2f2819b1fea003c7ab81110076180c7fd8ff70aae116ca3a80ad0ff21f9403f8ef12e16061c71d95110966024ca828a2a80ff059c09c80090c5d00ee01d8ef102ce3fe40078f57031e430c71d403b801e3d5c0c58ff8801f003cad18ef0801f00ec7fc81ed01f218c471d955d1de206847fc819b1fea003c7f7844f01f25574778810f00fe17943018ffb1fee1574a3a400f8c62553426f800f1fd211840cd803b0972541203fc00f1fd2066cad18ef100763fe429f8ff708d601fc31894372a9a1bf4a9d847d097215fa03fd5a31de23fec0cd8ff51d2603d44e48fef001e3fa4ad18ef100763fe429f8ff708d6066c201807f0aa23e4ca7c407fab463bc47fd8e9303363fd426685e5171a230a01dd5a31de2003c7f4819b1fea17943018ffb1fee155c22d803b1d2603d43b488c31fde1fe4a82885f091e559a01dcffb2b463bc47fa80f90c6250dcaa68e3b0dfa130c1d0803b091e57cca9d403b88b6155c087814b272e140a007c40f2b46003cb8586030a85003ead18ef10296066c7fa819d0bca0c1400786311c760e840d08ff90c063fec16d8ff6801f066c7fa95a31de2052c182819d08aa00ec02485e501ea140cafb887510e6081c3f78857130a106c20b830d03b2003c7d693bd00fd0c16261954d1d2613347fd41ed834201fe71d807f21850676247849503d9066e2f281070c0e18147fd8ff71ff206747f48457033507b66488e3a833b18147fc819d1de2062c7ab81ed034238ea0cec19d080618147fc95a31eae063c3688e3a83db12ac648419d820e3fec2f286071fee18147fc8fef08a2066e0cd955d1de1066e2ab853f058505667bd81179ff206b4489819d030a066c7eb8f571c7606b4a6b8117115a27aa0a9d3af1e5d05269d78631002504be0ad8159029a054c7fb8fd11e5e3bc408a94f50682200c2b4861e80ff05b47e881611e5e05bc7fb81671de201fc07f81491fea18147fc8ffb0a7e155c12088c306261fd47d687ed025d0526040807f02c23cbc0b78ff702ce3bc40b6814901fe3a4c07a845b03da016e7f789c300b507b67fb8ef103da14fcb858ff909664dea0f6c45b01ea3f4479783051f5a04bc4f487ea825f2614097830d1fae432414081ec860b043c9cd83130fe10b6e2ab8d78856b240c480889b112a1c0ca13876682870dcc0a18572852b01ac03481b6850f14fc2c44285a2f616c2136c5910001095e025860c848b47d43c64241937e230a110c3cb23f9036e06d896315d645344bd8b23076a172c7eb902126124f4c2e7938d193607120fbc051240907a604e92e283cb0b6452c40d1ad4e015406841e18732089c16c95b52555070639a87572e2d02ce41e87c308ea02ca0c9c29b03ee319c04441718eb212da08cc245048103ee07484cb0921035639a941e80ef01dc865801b00960004947828301aa2bcc56a9149162103560008b190e6a1edc1e7922b2196173c0488ac3050e2a0203bc04b0c02006c3c485b90b9e2e445be80d500ee0bb407d8497136901de06a85cf0096006c3c485b900ee046498394eb0e8a088208cc78916b6163c24b88ed25e22aba06ac04b00362df45c885cf0c0215e43c485b901aa0bb407d834b02320dec048812929d61d143c4854b27fe0fbc65988f30e0222542fa412993060f3c1c0411986961e244da80cf070103ee06d837109162c747bd865f0252004c3a28ba681ab012c00d8b910b9e18043c485b9032603541bd930704920f6404894eb29961d149ff80fb11ea0124435889b02320a0c919849f08ee1c5c270411996fa10e42ca84650d1e575c158811881ab15e410e81c10872165406a89b102e107061a587892b4a127c3dd84e907c21c7c1c0865f0569064e2e7807682e30c1c31b973b02e2591206dca8705a62c7203bcb1d06e25a24242404da88e138c37a973a8037064c025859b0b32164430085790f1216e42e78061009a5b8400d87770eea0dbc19385ab252214c44c1897b079e0d0c1ca83cd2a7227cc32d83e506f602440f488ed20fe10440f0401b80c201dc06d80610f12006c14a897a8037018403b96e106060f340e08243130600a41f282890c4e18ac18794f70b520d5431083390035036e1bd809101b507861428c8a81b71e2406d8fa31e3e07040ca902283834bf40afc8fb287d01de181800910320704404878d0c960792026c04b00c2173c0c985910c020874b13804d0eee0dbc03b90cb0f6e))))) (q (q (q (ReplayFast.packedGroup 6 0x234c0a882ed131e06042294033939600842d2952700d206448648edf0172052409983c904e60e540298045009e00cc560894f1232256c496811f121d00ce1e7806b00d201b4037894f12b60f7ca7881ed0066134a099c133040d06fe010949b03c504ce0358023044204cc0df4221929e01a4010806d273e4304177890b05b21e52103c06b004604d44d981bf8042526c1444191919a0644257947a829313b40358069004601b40a48135122a081c0df8bb505dd06fe5da81be840f253c4ad93a50d7e23d444d96bd260e243a0dfc94f00d20084860890b05b206fa0a4c94f00d201b4b04890b05de052200ac015121d07fe035806f0cde167a0f6c5cb1259078e4e5828883c31b8c22241d98b8a256a0e3c05500a206be835871120ad067628e87a8821b183403481af033a1e6c3df810c833b01ac037819c835f01a4037970f2ac21efc28d419d8faa168a0cbc73f2269065632f9542831306247f6401580d201b414982d30029051697a912f04461bd4b41931f028a00fc29785930875062674784cb1fe5060e23e86db0c41058e252811682b31b0427d865d119504be3609731280e5942094c4950d1903ee0d9807c812f025c05440f58f721e72055c3bb07aa220a03ec07d14c202ac12183030ab604a42ad8adf01ea02ac03e8a611606172c07d812f0d66175c008925a825f2bf428088f511362bfc35f8acf0dca0c0c49e812f0df6041458285491692160a097cafd0606090c57f893d14f61bfcaa187ab07b6197c57d874b2786078c36440fb95be2bfc581850111ea226c2e5873f0d7e0ed42ad80f5159e1b94055807d14c2092453d82d32e725af455e86b30de62c1407d83d50c32003457684d3013a431c2668e9881eb02ac181807d14c2090c2ad80f502531b641e083630e920e442d587a281eb2b7c0558ccb160a03d4576875f15fe1b8c181807d14c224f458185cb101602d409483cf14f605e447586b9020a07fc2eb897881eb02ac6658b0500fa298401f8adf0ab6081417b909d0e92175c58186b9016a29ea055c55b01561d2403e8a610db22b7c57f812f160a1b8c4708aa9073624f410e80f502ea010c091879d0d5e056454982c90e864c2c576875d108214ac57e889b12f2261c33285d314f62b3cb9c8abc82b3076c2d5939e81eb156c3a48adf15fe106455e86c101ea44244818159115e1c541798a9306de0f0cb0e864d2d422bea0accaff221223fc41e8903157a172436c86e3173e31744338a7b047e1ad41be8acf00221a84363849b15f503d649e875f01ea2bb2055cadf15fe04bc58286e311c22aa41cd8b030156202c476871b0ebe17e41bf96c715d904be554812f15da48ac53d8adf0f0e01f45308aff127624dc292811f16063014549928f05e6232c3a3876115f9047e2e5811e825f48ac53d84c716022b7c0978731152504be03e8a6111961d1c0968843106223e41ad80ab0db2099a055cb0315fe08ac56f407d82b204bc554823707622bfc36182d904a224ec49b8b0511c2058c3718587044e0e949ba8afd01562764384807d07ea0fe432f821b09da117442081af274220b4afb8a7b05ce0f7c7ec416395fe1b84554823707622c1447093752262424403e412f95fe0b641288117025e092457e412f95fe056458286e307620b64128812f1606133c0068b010d1242341ec83cd03d2071a097cb05025e2c043a4893d020a0c9a097c75d15fe1b8c36182d90cce190c0974159ad9a2bfc128829302a70b9c0a4c2d9001904be57f8a9317fe146208bc2e7001903ee581911311fe1f0c2808ade81eb14ac1cf407d87a6078201fc8a5065100ee31a835880732d84006401585da0032009d4e1013a42da006c00d00763dea006c0151eae00fc7fb800d022e53ac7788013032a55dc3188fd71ff63fd474984cd0be22b3c2718aff00162634a65819b160a3cbc1c28fe326921fdc61e4015807e3fdc09781ad001a05d407a818308a62f6c318932d1fae52e4197832d188e153c0128fad1fa201f4225846b08e602ec860803904263fa47fe848f04a2005207ac175007e3fdc00680f301d603947fa8e3b1d2611bc79193ad0b65023ea7a87c50ad2076a01fc1ad1ff600fc2a885571e5e53d47788be7002606540b18fd707ee27aa01fc00d1ff617bc5768579011e3cbc01f82210ab500fe08b81ad001a3bc45f380132aee00fc7fa408f822e06b40068149275e3a4c7788be70026065408e9577000e3f5c7fa83851fc617bc0ad84cd08b63304444888d103e4d242f1403b801a06ea007c115278d00360068159011e3fdc0078f2f007615ac2a880f51eae181c7fa8ffb1fde1324227800f1e5e059400685e50bc2225c44c885101f65404a838e931fd203e4919933b2c4d03d601d800d019305d408d403b801e3cbc0068ff918a63d5c01d818b1de1023e0078f2f011e4ebc778408f8af2023c0068609020e003ca3c8f2e811f00340cb405b84361422006c00f1e5e17940068ff70c0618049d78f7b1ff63fd4778808f02923a4c266805b0ad63fbc22780fb11321782047c00d1fee180c0078f2f275e1544a658be680b73dec0078f2f02ca05fc494400d801e3cbc0288579009618140068551275e003c7978c531eae3fd422d8ffb0bca3bc402d8e3b01fe18c41978e9301ea13349a687df0fc6123c0a980c080b7003c7978c530d6d) (ReplayFast.packedGroup 6 0x2e6020800f299603da020c00f1f16408c0648041203e17bc05c90190ada035c07282f92dda1f14580811500120c7c3be40e5a046003c7c58041203e17bc0648ade81af408c0078f8b0082407c2f780c90aa2035c075848f0212039480e410982b603cc6bc82f9112103ae05c9505203102e60078f8b0082407c0ad90230bde03242a880d708a233044448859104210c480a83fd01724074234842101cb12ac254815c8173154406b8041203e11440078f8b02b6032481185ef1982222442c843708620ff44109015111e217c079820f0a0e140c335848f2c364092047c0eb04be3922020c569019205940078f8b204603942f8901d08de169c1338fff011e15ac80c81db00821dc481283f31fae02e4084821f288208947e191e70c8a2a5a020c165001e3e2c020820c81cb01f4064c0e51e0e003c06486110ad215ac06b89490c62076c27180f1951a04b456540e58192003c03086108193003c099800f02ca18048108f8b030a0112002c0f101d603940648fd71c923a64286800481af4ebc00780450242035c0079023203a1844264856b2031048606b84c3001e408c09995e3024200b480e94f909924062090d3af001e011206bd3af001e3e2c811807d0be2011480e40c981e203ac0728fd71c923a64a7b948d094612c4156400f801e032480e902302423a6426680d682433c1c318812118fa3d7206bc0d7203e3c1c0ab80c9203a116c0b081b727a603e407f800d1d3239240cc9011053a032c10b820b045e3ffa0ccc00d068a0d3c7e183750536032a090d437211a48ba064c1990242058430280c91eba568c10940c98c0a0324090cc53284a048413c827f0c0a16c213fc2790bca035c80f94f51e0e50940128c531eba408c80e845b04fe3a6426687df091e542c63e427fa9ea3c1c6298f5d0c6231f213cc0d7203e408c0cc901d0bda01f2137d6ed095226e206bc1bb0c06035c6299425024216c206bc1bb0c06023c0d1816101ae046a133c7750ef5084e0d180d781fe035ca4f420d87e600320a9c25102a5077e7ff8213041a3ec20e1c2131ffd03de9d7847e817b044402480f32a19024e30281a2800b4c64128809301ee02f4137827f1f62135ca4682b305260ac4812800508163f0c80a90190386077c9bf924c84bf03cc07880e5203a3f5c74c94f729921b6c251826f09ae0ab4a4642578bd617c48109577203908367ff820d042e086c7e18fd7204a546c13c4185830a4e347ae422f868e3f0a116c301066508ae22884572032100c80a422788de4e4a111c65f11d108869be96e8843b06cc1e99332842b1b041dc8b52841f03cc26494b6840f044445441ff8df21c920fbd30924924f4c02581090c2507b689f80b683cf1af415e41e38c0a012a0f0ca7704922b8a0ecd32d28ee012a03ac0af00e9071e2ac972a80bf05ec02f41bf87a62ac20dcc1bb236a01f200ec22f003906660b0920a822f03f408b4197836620aa059c39d0165064681783e72015051621f8144830359a43ff40b982ca02e20a8d5e32996052629990968287171c147413585a6003200ac015028504ce00a82568233005408c4113802a087203bc01500ed012e00a804a8037005400d4057802a015a014c0150051043600a89a8820b005411640db802a044a05cc01510b9010600a8040816f00540f340b1802a1cb2042c015130501be00a841c80db00544bd406b802a0412034c0150d91017e00a895e80b300544ab4055802a466a029c01512a5014600a893e809f00544594033802a24aa018c015122d008e00a80308043021400ac04f00aa00542718927002a01540278716802b005401189cf004207dc4a7800b1cb1008e01080150046043430081f68047008430381f6804301ac03481b7004600840868014804700842e88014804300544e785d3139e01a4037851f08fa005436b80210efe243c49a894f00d601b402894f100fa176c0199555071a2452010c06b00d201bc28f81b9004600840be81bf2cc5005600a803300d20154027806f00a6243c32a80592166502428d4053929e256c27681ed00a6247c496873f0429014e4ad81ed00a200540198053009e173ca0480b7059601ac036806900de53c449a875f129e1b8c4ad86bf002a13b438481e1118e17043e1850d123e2d4c496405980d601b4034806f00a253c449a875f129e256c35f803309da0154029804f0caa0afc85982cb0b820782028c0330f6d00564a7806900de147c00a8051006613b40358053009e01b44ad94f1123207b435f86e3075214ec05885bb121d014602a804f0cd90056034803300a6013c036801525360bbc15f8050802b01a4037851f00b2273c1e6894f0d72005202cc03300d601a40298023009e01b43058045026a4a6c87382e900a3003402f89671349011602c82aa806701144e7806900de147c01984ed00d601540118021009e0144036894f02fa01f41c2866d29e207fc72c81d9125a15d44c48934808b00cc011802102fa0e141c5894f052a0f3c0348055009e01b403780450176146c48f87bf0cda266c35a80db0d82272c49689af128e0bb410785cb032d01162e789cb055500ce0358069036e015401080510066526c02286010aea24d447881c724ba155c47e4045804200cca4d8133029201a40298023009e0144036806f0a3e273c144819929720f248c388f10d72)) (q (ReplayFast.packedGroup 6 0x173c2d5842105c6576405c80d781ae02448268b8881af003461588e51262150453b40b9801a00bc14f81d1068e0804511969f0892035c1698090814f06ec09880e9014257d401783cd01d20e141c3837b0c1202744078775009a23ac40e94f903a2072c04886db0172124c38b8c14814306eca1583632ac2174429880a1014d03a607483c681cf00f41bc80e7037603a4075c823000903a62e880de81cf4f4c01e83792bea01540738005011e2282073c3630b561e7a072d54d0136426c092817c81af1c5c06b40c996320ffc54d408f90c201b40bc90b1011e0322071c6030035035e82681af189503362dc800d04c65bbc56840c985c2001205fc0051c7e067c77c40bd8b5a03d205dc811163902e69e18a51160e108a057c3cd0345029e00b8ab9004e51dc051816f015d028e05180a6815f02bc4e284c1004e499401e93d3036e07cc00680f9017204b478f8f151e2237f47718e6d04b613340f28504817307945d740afa642542436b84b48147028c9aa40a7a0d23c5c0d0818b1cb6551c7b140a38a7e5b12050d627084211a4304409983b60f1203ac2d105aa454a021c789078e0ed4002403985ce00e200fc0a105cd006600b96df1571005e24780170db2007c00c8c9101fe02ec04c89a28033005c36c970f008601d400c855a80eb183c021c0170db21e8400f8273091e0a6405186af1345007e24780170db21e6c93287a10782009c9189621084e010c03a87290e4e5c3c66389c5037600f4afa8fdf177625a490f94b10b5e15c452886af0882564c32b801e80eb123c013947728e604e409b807908790106129855a802f123c0138017035a010400b81ad198e005c0d68259004e51ca020d4a50f1e26ca00bc017091e01040578075014e211c4d940a7804e1e3c7144075804e51dc05785c9091e4c8493295f5085200f42e189c51bfa39445dd89691cb61d4470184570aae0b0a020c0170b92297200bc017014e3e8402080270f6101067d08017015e009c0988a5d2dfa295200bc48f002e3e82013d399077e009c5578041004e00243cd96e31639010601396d9158600243cd86a92342009c9cc83bf2db24e7c932804114c64f1421392411685010601392651612185411b80af27320f4c01380090f361aec35283952db24e7c9328af309ba2b9456a85c9082a120c1148e4c804f009cb6c939f273201d4b6c9399077e01049e29265084e00243cd86a9234202e437180270d764e7c53180bd24822d1459d95c90ce21cdc1e99109213e0ad42769321138902f69cc83bf01721e949cf80bc817300243cd9399077e4e7c93280bf2dc602e205fd39f24ca02fc531802700121e6c35496e323422d945a6875b0cfa2d1a05fc02727325b649cf807585b202fc03a800d294a1a249e9938d14f9009e06496d9273e07949cc83bf24ca009c5648ac515422e1c55f40bda4ca02e605e80b88193300c02040bf801a1a2460e93d304b102f61ef82fb06de2064971806124aa18ac3a996450d15010605e802785f60024b6c939f273249941b7881925c601840208753101207bc7cc802700560d5405f9425198d02f60dd96d90e62156c1298515003102e69718061104902de298840c80c705b403140ad8416064a04bc39d18bd024e84c82ba811f0ef405b405f8e6e149a019c03300bd01fe38e809680f7598c14240578e5e015a032c60103c5018e0b7974080b3101c42a4049829a02f2020c09d0ef900f603d8c80801f1ebc7ef4005807a00140478f8a800b00f40248e9901ce3f5c0718e4901d2407403180e1000a407c0078f3500823c1c087814b204613bc05687fd10f201648108cc50c0a09dc9b0826f23ce090202cc5e7050d0126318803d1c9203bc80e8041012606ea01ec005007a01244ca9212809301040228995007b001400784ef000a407c0078f3500823c1c087806528ea012401e806500b221d4002901f001e3cd40208f07021e5bb429f90210d2218a402586052046407405c807f1d3102e6002901f00823c1c0078f350ed2559cab9901880ff41ec8128bf704320032024c065000a407c0078f3500823c1c087814b006e01243e087f3015900f6032800f1e6a0104783810f006e3ffc0a78005203e003c79a80411e0e052c0ef96ed007a1622032c005203e003c79a80411e0e043c0a5806508b6115c22f822b203a40548128045021a3ffc09f87fb0fea20e43f6807f23ce26142c2836880ff535450084a9034501660078f3500824d7c7834005800a016480c400580fe03240209023008a40740e280b900ca3e2c00285e5001e3cd4783810f029613242ae89c9027e3a643fc94f710be54aa02cc041019211fc0e280b908ca03343b6810100b2070c7d840cd817203247c5800d058e281c10583431f8502e603f80c91f1600142f2800f1e6a0104783814b006e012405c8e99008a071423f901d01ae408c3e884cd0fc657dc8d780cd091e0b4c64d8fd681af113c22a9019202a100c0648041038a0cac15540b98172032603f860302de010486181a28173010431881c480ff06ec03f8f5d1f1601040e2902304ae01f203fcf8b008205fc783404180fe3e2c81180410bca17c42f7901d203e11bc2a7404180c204cc03e400f808253d405c80c9001e0114308807c819301040078f8b204617c42f585ef203a408480f8165044d001607980052039) (q (ReplayFast.packedGroup 6 0x28c04485d1002e2b0c2e88017004e0794b7d8cc68147014c4cf96df0ba257d401394770852009c00c800f02de028a029d6df0ba2009c02980b9802e2a2a029c5d12dbe00642e886d90f420f0405c970f00a502e634c8017154102de2e880172dbe2b22001c0031631017632f866700b902be1e98a88815b197c33393a1152d02a6035863f0b5d01ce54b824914dd01761b28a7080770bec4d581bd040600ec3514057868a09148f583348057015c0c4402580560094091803080af231414b4047808e2c7c0018b0100ae2c842e281bb01f60ed430b886300ba23d457a889b1f46002c2fd82cf0a561cc4332848709da15bc02183cd0c3a1364880891a80af000c0438b00808f011c53482d900062c04b6f8ac509f60034344916f21d203ec7ce4047808e015c55896df158a000c58085c30db213ec0ac8a83047e01cc59086e3043a1ad42fd407380ae2ac40018b012dbe2b140ac82ea80af0f046028a9b00ab0eb40024047980a2a6a001c00300aa2a6c0238b2100e62c7c1da8005077a29a416c800d2bc2058c02b93ff11da41fc035873100ee426c24c40578b962b9a001cab1008e2c843718055153601cc58f80030b7217349e280571589000e00187310695015e0238b210dc6015454d8073163e1afc55883a900ae06fc25086a10a762a0ca0480a90e1a55bc57a8ad708922c4c21784d120520adc006405780aa2a6c0398b1f15620ea402b40738ba2009a02ac0550ba2005cb6f8ac480ab0c3458f807315620e8c02a4073963e4e9447b880711e621f418683bb015a50240a08ac5039e2b9c0968f1d00ca3c541d9909902ea069c0d581ad092a01cc02540ada74a23dc403804716420eec3a086bf0dc62bd41a5927d15ce0f3c2e58525025a021451c81750af2069c0d68132808f300c58f8ae70b96300c58f86bf07ba23d4416895124565b845418047156102a628694090b9e598c94b80e50afe066c30440958e9e015a049c07d0b7e1714574408f83de265c198408ba45629c2044d32d03b251dc306407b8b8616fc55c406f80161672034c7ad015200c202cc04b2341008e127802280430dac1b6802080af0f240024055878e0012029c0171589014617086ad16b500f60358326806b502424385cf0da650cc8e690770afe143425e95b1012a049420f862d00de3e4c12394aa801f003c9e995f5037600f40db8055006604e401a85d1020e57d42129265002e0a4455c881d01922ebc1b081a4806b04e401981b72bea00f402a800f27a6041c07c800d00a600d40d28ef9017e401c74a8e3f174228fc1e688fb201a40241289003099a116c14e8221019612541ba82190422401480794491f5d00d6029803500a223ec0e6403581f201640068051078e23ec1c4803507ce3a7201ac051079a0034083803507ce40aa01ac00d042e03e419781070376179426683e71e12055401a864108b62e848164035806a03848d781290706015c8134059801a0164028c0510009016647d83e71c95014e006810701f2038429b8053109d015e14893910daa0a2a029c217065e0b840298005078e0f341bd8303260e09441c78057069e08d44ce80591d96386461e81a10fe6336cac78ba10ffd0166088808b027a1fd4400817680af085c19780570fc61f9c3f0919d102e20bc3ed805900d2378c6fe8e310316055414d81fd2b1e2a0c16f871f150901a60c781871cda3b9c0f580ad041229bc54281c903ad016610b832f1d9639d470c8f5302aa5ba414d87d109f20b7a02bc0571cea38647a9829b0111015e0458057030e39b40f580c680af378ca678e3080a725441b08910806706dcafa803d00aa003c01989c70272014c5d087b7172a23ec0d140538efa1e043a5928f17050146450808f104500ce0dd800f00661d244bb877d0f062e843cf80df287e0e144c04033827206dc07c95f5007a015400793d300a6015c02c8ba106461e048fd82b90b5a15245c18033028e0474327853d06a223ec028817d13ea0f7a028c051011e1b72019c78106460c441a996450a7a08041ef80b7006501660dd800f2bea00f402a805300b21644a6581a302be03a202cc1b7020e18240dd40578376041c24085cf160e02ba029c1b72bea00f402a800f27a6014c02c811b060601b41e680290b6616c4354848d0e4e14cc3c1802303a20d52029c763020e03e407081bb0bca2e842e780570f0247ec15c80930b6e15245218b8300d201b41e68a5106760c242a8832f06ea213c0c08536801f4f4cafa803d036e0de402a80f9020e00bc0078c87001a06ec4c0805717421d8c2f2806906f64c1c029806d010a0f341a283430a6e07e43ff809108b60364380807b01260b8c26685a9067a00c437581d303aa0332053d64715690286352826880f739c41038e7480d30f1c075400f805e06dc08395f5007a01549e9800f037657d44a2898100b20dec181838f0686014c03680290b6616c403d8091079a1abc246853300461bac13e80d880b30f1c4118058805f00f41bc81bb01ce03a41c2838707120dec09893d3036e041c3b180f901c257d402a80a1079a00bc03487750e961dcc0f8891d05162dd4162842908b21794006832f01ae2d2c05388e512620b442a0810a814f02448268ae4805f039c9e9803d06f257d402a81b701f2041c0dd813101d20e1c1c280a1079a0dec01780a71742) (ReplayFast.packedGroup 6 0x1ab401840b5816a041c53640b5821229a41da8005004600c43988a5f016a294c1248a6502e2299a05aca690eae02d452e4109876a001401881e914ba032452f873f079e1d7cb8b8a66820f5b8401141018062001207ec7b70b2203f202fd1e924a6017a038c8b9113659e4b0381f5059601c207fc757097d03760238b18805b00b406e804a81fb00fc09940f980de001207bc1b30b8a3e8206dc00f004a57d403c80da81eb1df4086877881270bf40f64007800e024a028c00700a103be003920881d7001c0e740e9800e154a073c00705c103960038b3080cf001c03340e1800e2eb206fc00716b5036600388fa81af001c6cf40d5800e5832067c00723e5033600389588197001c4aa40c1800e0f2205ec00715ed02e60038ad88163001c54240af800e2c7a055c00715d1029e0038b228143001c559409b800e2c5204cc007163502560038a9c811f001c5634089800e29aa03fc007161901ee003875480df001c1e34045800e175a020c34529ea2e8a01fd6e1000e48ac01f87b30d621a9494790cb0d9e1cc447d95f52c02008c8fc8435051900fe2c8816f27a6000e001803980722b9400682d3245629da01cc00d0072001c020922b007e5832020caf30e72001c9158a8121962b543db83cf163650241ed8ac3095a2aba01fd28f05a600fc865922b14fe29d43338215281229ca01fd22b14f100e6003800d007248acb0640398b964a3c3ad857d001a00e438f82d305b21afc0da8a7f14ca035454b86fb080a246a01cd28f0afa432c588855115aa00e421780770c06414cafa844680731544834800105061f2c5884031800e0f32016d21901ba184a013c7410155009600785930479008e00380948033001c01c40178df2060a008c0250c421e7412582470061001e003801701f606ecb6f851700223e72009c07b00f9001e2438019004600fc3cc8007077e1dfc1e082e711160032003c4870046432c01f80070b56004c013805524720262009c023002e00fc009802d013a001cb1085ab0f2e174c389809b00fd009e2438023219600fc3cb80070b56011400b81bb004e029a003c02d004600fc3cb80170376432c00c9099048a001c020808500fa01b40134041800e00b401f90cb090e0f3c02083df25c627e2020c03f213201ba003d099007e005c8658013000e0f3c02083df00df0efc86580230b72006400b807d01f62a7c54792a515210106011803f0f32174c243923901820102003c02300c2005c01f802d21321e5c12281bb21960064042806d000e0bfa036d3ef015d01a60b2878c808b076c1938045078900b600b802d213216740dd85468083121c034402d8046005c01f87970f32174c24385ab0082004c2ce806f0cca01b438e80bd005a02c2036c0170b3a15e436f8c1716322c4418a842b287a16d458440418046005c2ad81bb2196174c167876f00821bd437e890d028e15d42a34041802e008c0dd803f0ab60b3c24385d300821e6405e87b9005a4e1403683c322de003407d9705011101b600b855b007e06ec865848701960f140138045a4720f7a020c017037653ac036938c807f005c01181bb0ba600fc020855b008a53ac9c6801700db1dbc1674045808a005c011803f0376174c6028260808b00fc0a48136808300fc3a4889306de4ba401f8017297253ac0b58669045a301485d90990fba023a01fc06d247e00fa003c0230e9a1d242e98487002e0094003403f808a008c3a6806d0e9201042e98487002e009401f80078226001c84c90b700ff305c026404580da1d240208017004606ec86585d3003223342d58713064e187c04d8045015e1bf421c807f0d2a09541a480a080db010400b80230376174c2ce94e109124262022c0af00d90106020801703760112036c3df0d29010600b807d002e06ec167403f86c616ac0364027a05a40c42f78f8e8047005c0dd909d0046006401383e30171008e00b859d008100668658019163a0064011825d007e2c643a4801701f606ec18684871f1e0f7c91c83c51126020c57240a7802e01f2011c01906f6024400b81b88033432c2438017037603ec00c802324720f7c7c78055819e029a011c30d00320f1402a4019819a1d2401e80d7019a432c00b82e70e9203ec0dd830d05ee1c8c00c83cf022e04b406f8ecd0b725b2459992a50cf5006618687490e460c9c29885330606005c17380fb0376036401183250032037e00b82e7025a3b3476c85bf2d9103661d6830d06163dcc04180fc81af50ac066c03f008d032e06580af815e2a7a065c03f037e2c82011c24d00460e4a064c009018f1cc412293ee817f17143c840b7a25e088c97a40a3a456054a04fc78520fe4ad43eb403f8ec6005c01f855a81132efc572403f81121cec3b1830d002e06ec1b080fb014651fca40922b016e4944167851f0a421be48bb86d708fa027c1e7862109d64cc4119842b1096212444a883d2112204c5538aaf007e139455640a3802e03ec0dd80a2816f005c0dd947f29024944665851f059d028e1b08f808113005c0dd80890ec60c34af780b71f02022405b8763061a028a044c0b7055e0d8418683ad0ec6022205bc01701f5028e00b81bb190e4944575812d0c523b5a044c0170376156c07d8197000a3e04b6f809128fe5204290806f059d014e804900b0a7e3be200bcc03016e5b7c02985d1004e)))) (q (q (ReplayFast.packedGroup 6 0x534441f8564812702c4039969f017a1d7cb9489031136166c02581732cc61f3c00d808f2e720042048c303048601641c983cf260e02c404683bd072a020c03e8073035a003c0b0969f017a1d7cb9489050f925c740084059811a0ef4181838500b2003c017945680b302341de830328e60e140558095025a020c03e80731e120f5405882490c7e00f4008809b040a01643a580bd11d601fc0fa86612232236c45a801b114e1ae48bc808e811b0c0c121839102f200ec073800481070c0c12180ab0bca06cc0dd808d072205e401d809508f2020a046c5e5037606cc05583bd012a04b404694731db5023618180ab036616fc2f2824300e60e4c1e792a501ae02f203cc1e700fd015e24382a900ad017e03c805f004a02c203cd6e1150e00440588a790d7e01e43af85db00fa29dc2e593e511da23dc83f880722120f3c53b80b1009e0324537407980221afc02f804714f2176c53b85cb27ca23b483f810c80bf5b845434057876a040201fc3b5226500ee1de80928073002401d402f82da00ba008cae5013200442de8039007e2a0402e88ed0bf2232c54c873100ad00fe915803e80af00fc04c8011076a00e4579908b15e60dec2ec90cb016500fe04c80110b7a017447685f920fe00e42f28b1d004a02ec04b403981320ed401c8175012200442f280990366035c4778af28073024404c80110b7a2abc1ab88f7100e00e429586ad10f62a6201cc0990022422c57940218b9e00d40a1401f85f60024063881903b60dbc97183df0c560d54299847300c259140468bd10d15004603e8099076a00440128b1d01fa1edc01f87b324564a3c58c803902661a943578b11000a007c656857900c21c2c02f8289161218cc06c401180221edc1e78099014e1cfcb7090cb24562abc0598a81095a08e4561943302ea1bc2008caf30a4a02641da80a70e7e2c743af8501264a23cc4768a81110e225483f91130036121c37e809f01220dec1e9810304ca44c454c82f1162200240de93a10ca600ec00884670cbe01e40108fc706aa015c58c409fa0fe1d7c04c9147013e45941e782f102762c42053c5cb01310206099859101b501e60698513144501662c88058802b1644025400d80f205ac3da9199064604140408015087e0032052c8c70f8602fa03bca8714f2071c058403f807e1eda039c007014d018e05a808880a3092404d404f861a02140ba9473025a0eec0d38f1d035a01da015c42f0cea02aa00bc73101dd003690186470029001e006802b001a013c3a5922b01aa001c44d809901621b9c03e95b3011e1b4c0288017003613cc349865f0c7618cc04a80ab019e06ec449812d010609d4766401780a248ac06a80071136026405886e72b66023c027800d105a1be423e81ff002e02842fb80c300c6197c34984ed09cd018e369863b04d609c406f8fd680a3013c91580d5000e226c04c80b10dce56cc04786d3001a209c04496190cbe18ec0ea80e903f5013e03f8099245602c4003882d01aa226c37386bd0e0a197c3d5804f013500369158007105a0264058800d0cbe019c027d62d0de607d4052913b014100363d98007113648ac06a80990d260034ac180af11721be437980ed0036026c87b84c509963ac2003d6e1000e01f404c922b2196006c42080b10142037cb2d81dd02ea50cc0474007800e179442680a1245602c404c80cf01be206a003c099000e13ec04784f3003648ac0ff8018800f013c42080070142014405e85d92196006a028d22b01621cc44658094800f179400380ab0bca228c40280cf0bfe15ec05e852b01ae1ab4028817525060252027c8a3009e17f42f280ce809f1794003403393b2022200dc01b00662b6a00dc0b9076a006c03e8ad515965cfc476807310da013a019c01b00fa021c56a401b81720ed456a80b32dc22b6c08983d514ea09245698025159a05c456b803d015200243a5801b00c600ca089c0b32dc22b6c05c83b515aa009408940b381722b5435f89211546045456d87b72456054c1e78a75016a0a9c8aa80b315a22a3446381950c65045655180b907a6045454682d7004a2b3208acad501720ed43988113959a1d7c19f8aca809f41fc2fc916525da317c569858114e90096012804e821f1cc407c4025821e01cca0487310a560bdc0a080eb004a1cccb8388ed20fe459497681e102261c3c2c8801b2a0a22aa089d16501ba329c1f681331622051456a410f80e6502407587310a56009417b87332e0e23cc44a80f106f6024408785910265043e0238757134e04cc3128a6e81e30dec12480a9040a0244025801b0af2011c3b381b5015901ce027807d076a001c02e88ed11ee41fc403873101f6035c0ba81a700e61774078909d0cca0114102972901ea273453740f5a11a1ae40184073a2ca4bb40f0812d00e501761da8356809f1cc4021402d87a60f841ea805c805703f43d986df0d4a48ac94790cb017a035405c809b013209b40168133015600ac03f86610d7a5d2c45a88b7114e232424e91790e0e103c04784ed10ed00ae94790cb0b1a1d2c341918d0efa03d4027802a821b0ed498788f7100e23cc44a888710fa23d444d873506965ca435f86e303820f8433b8679079e199c04281e102ea042c2be9113106a14948dc8ba50ac641e409583e707d21c2409481a8821729e41248af082130f4c05041078182) (ReplayFast.packedGroup 6 0x2b400386bf008e104c47c87c911e6225433b8679076a00041b090870af204cc0d683fb05ba1c047ef800f200e059c0b080651df23cc40c88053006e063200ac007076a1afc37180472a46004c0e083d500be0f84338875700020c6403e86231816006c02b81268027001c000804280070a4c0fb8134800300040018011002a2ad40098ab103b60dbc00b807d04da47ea00bc00700221afc1da80a50002000c00a8ab50116001c000800300262ac400886bf2bf2197c40c4013800e004435f841311ea226c0008003002a2ad4051922b00c629c4adf80132bf100560038011000600041da8015156200b40e040158002000c0058aa70ebe1e94008830d000e0ed4552873f08125c5c4db83cf00aa177c0368039003605442f48aac802758bc555400b804a001a004d165229e042a001c6ad0a6600ec031801100d6054a000c37b000e0ed4002806f03b6000403e8007037603dc1bd83b5000a01bc00187310b8a03ec00480630a6214cc02e804502323e8c47c86db110a1f2400886b500ee0154b8e4003810e0042000c01100160004003801301ba03fc4b0895d150e047c575400180160dec00383b500220014037873100024b8c09996010005002e9158011000e002c07f804700270024031837b000e0ed4002801f00dd002e009800b0012018c1bd8007153e2b2439886cd0b9a2be44798aeb112a007c06e850b0e3e3f1cb448b1680270024031837b000e0ed400894092ade1afc002806f003e037420988f3112a03fc5758af908863f1a005c37b000e0ed418680f8801309441bd8022800f001c0048015003201cc05787572e5202c4005908d0a56121c17b8107055201ea005c015003201cc00380af0eae5ca405882490016004c3d480090036005c0089409012a019c097808e801701cc00380af0eae004c00c9107021200240398013000e02bc3ab801900fa309c00d86650e62025488383cf0022019c01080892126033c0dd800b06c23e94167935b1f0211c41d5801c8043002439880950a5609441db81070009006600880190142240c44d800700e60084124806700b200ca010c07301620f5405889031136004c00480290112039436180210e12006c27884f3011e502403e40298162006405089050f9201cc00380af05a6570403f83670d0a0252010c009000e586405b806680330dec00ac00901be043a009c00900e61bbc37686e90162006c452809a801302ac03980130dd2026c37780b12742197c0048175260e028405e8007015e3f1c46e907f0029004e00480bd00e6001c0578757019a032c009801b01de444c4818901105a21bc44d8887112a006404d80ab0a4a4b2433a8ba51f8e00442af8111085610b48be883f0cbe1bdc32d87f9016207d403a805b018a13d426a82a4803301cc05e80130036444c480888701de001c01580ae8027002405e8073000e02bc3ab80cb0032023c055857d004201f400985db0a720674851890109ee221c44a85a1174a3f1c10d8048804302f400380af015615f4261800902ea598c84b80650e4e14cc0088021278e180c3c187ff1e2e417479e82c1025613f4118402182ea598c03280290096018402682c1094d0066055801900fe02f40398035120214e4010807c806b001c057857d00e61d5c44a926b0021006605e8073000e02bc3ab80ab006a01f42ed85391202221c44a90b51f8e10ac32f96a700cd002600480a1003223fc41e807300820f4c98540418032240444a80bd000e02bc04a8051017a006448088950012010404d80a111fe20f400380af00e6197c331807f0c6602241e992aa808302840398007015e1d5c0558fc70cbe4e8405880df2435002600c80090082004402cc303120222540398007015e1d5c0339731012a0d9c1de8078808300640048903017a0224020801080a33f1c05540418136226c45c8007015e4db403386c30036586405883d90dfa01c2004c0191202225405e8073000e02bc3ab82490162002407786f5090e02ac0088fc70ce2197c03f8659220207d413d8088801300640288249016201cc1ea89ab00120c0c48287c9000e02bc3ab8059011203a446c907d0d565bfc16681f500fa06b41ad86a306aa01049d780690f1a038402582e516c501660049609024600ea028c007015e01cc12480b10eae014407383d502d20b4c0084051812a001c1b080ae803301cc00380af0eae0054050801922ca1ea404d86ef049202c200cc073017a444c00d8007015e176c03e80ab00221ce42be87d300420f3c075808502f605e400c80950ed622044738fc70cbe03440334019800e02bc94d80890032574c028401580e6001c05783d30fa60042003c01506f6037c07c801506f6037c0028015000e0dec00f80c0802b028400a8059211a01ac08340598032005618180730486020c03e808d072a0ef402c9307072602c41e78091002a02f43af9729012624141ad87c901aa0fd2049c0150156025409680930f8a025c0084015802a046a04bc0d5016201cc05e875f2e52240c44d80970e4e1e340349309009657b47764097a12e301c00d9143011d024e03980b10dde02ac04a87470f0a033406583552d3e07d405e875f0a4a5ca44818901120a20b444d88870f92024c3538a2100220354b8e83f505420a8c0d8835d0d2e1a7c11d95f92d7a235422e89e305ea454c3f187f929a6)) (q (ReplayFast.packedGroup 4 0x2a7c9d288f7100e027404081bb01f6069c76d81752966438c983800c8007004c00383b500125b8457580010b962a7c09693a511ee201c479887d0e821afc57c91b90a4a32840238a3900fa15e40018a8707b2013a004c0132dc2001c35f8001076a1b8c005807d004a003c204862311ea23b447c8a91113641fc3e4800910da005403b96bd07aa17c4b8e4015815203d40224009800e009c004400f8002003a005c0010016003e00a80068017004c1818007004a002c00786bf00020ed420488f511e623b444d889520fe57e4004805f07b24c1c00c803d00d603c41718c532a91002e0098007076a002c00b83d500361d044db875f0eba0094085401b802e0f540058013000e00041da8a6f049208144db87330079005e0058001000e0ed444180158e82005a005c00f00260004005801b003a00543af8a90803b17943b180070d7e0ed43a093a52e2e00fc47a88f90e321d7c44d87c9126624bc08596bd11be5c7422e835f06ba03cca9e847b15b9006e32f801307aa017c1e7800f0033004c0038001010a006407180a8803302a4025802f0f01005637180070d7e00041da801524fa005e39f8a8e802b197c007801300020f5402f93a1152e198401e874b1529003e3718013000e1afc00083b5008e07041f087572a460f3c1ea805f002a) (q (ReplayFast.packedGroup 1 0x4e94479889510661d0435f8031025a172c00182f700162c84af7807b062e0c6c390871b03aa1e2cb98840f07ad002e00383b5000a000400996e10012) (ReplayFast.packedGroup 0 0x11000e0ed400480132dc22bac0028001153e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33036 : (runProg 6 (evenMask 217) (s33036,get4 s33036 0) p33036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h78 h79 h91 h96 h106 h109 h111 h120 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s33036 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,Z7700,(R u1 Z4 1)⟩,⟨(R u91 Z958 91),(R Z4565 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1680,(R Z5568 u120 120),Z1680,Z1680⟩,⟨Z2491,Z6749,Z2491,Z2491⟩⟩,⟨⟨(R u68 Z172 68),Z3713,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1119,(R (R (R Z4933 u15 15) u79 79) u120 120),Z1119,Z1119⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5778 u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2701,Z6964,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z372 68),Z3883,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R (R Z5039 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2050,Z6086,Z2050,Z2050⟩,⟨Z2878,Z7132,Z2878,Z2878⟩⟩,⟨⟨(R u14 Z654 14),Z4170,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1471,Z5266,Z1471,Z1471⟩,⟨Z2252,Z6450,Z2252,Z2252⟩,⟨(R (R Z3103 u123 123) u128 128),(R (R Z7443 u64 64) u128 128),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3527,(R (R Z7765 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),Z4614,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1760 u106 106),(R (R Z5668 u106 106) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6784,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3759,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1150,(R (R Z4967 u15 15) u79 79),Z1150,Z1150⟩,⟨Z1949,(R Z5811 u120 120),Z1949,Z1949⟩,⟨(R u53 Z2735 53),Z7010,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4077 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1319,(R (R Z5055 u15 15) u79 79),Z1319,Z1319⟩,⟨(R Z2082 u120 120),Z6154,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2928 57),(R (R Z7172 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z670 14),Z4234,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u14 Z1506 14),Z5306,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2291 u106 106),Z6542,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7485 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3594,Z7806,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),Z4698,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1813,Z5700,Z1813,Z1813⟩,⟨Z2611,Z6839,Z2611,Z2611⟩⟩,⟨⟨(R Z280 u78 78),Z3808,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1177,(R (R Z4997 u15 15) u79 79),Z1177,Z1177⟩,⟨Z1976,Z5861,Z1976,Z1976⟩,⟨(R u53 Z2756 53),Z7059,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z523,(R (R Z4101 u15 15) u79 79),Z523,Z523⟩,⟨(R u91 Z1370 91),(R Z5134 u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2151,Z6246,Z2151,Z2151⟩,⟨(R u57 Z2953 57),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4306,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1535,Z5398,Z1535,Z1535⟩,⟨Z2362,(R Z6662 u111 111),Z2362,Z2362⟩,⟨Z3327,(R (R Z7587 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3649,(R (R Z7839 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1097,(R (R Z4914 u15 15) u79 79),Z1097,Z1097⟩,⟨(R u68 Z1848 68),Z5737,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨Z1209,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1209,Z1209⟩,⟨(R Z2024 u111 111),Z6002,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2807 53),Z7091,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4119 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1407 32),(R Z5188 u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2212,Z6322,Z2212,Z2212⟩,⟨(R u57 Z3013 57),(R (R Z7387 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z895,Z4490,Z895,Z895⟩,⟨(R u32 Z1607 32),Z5525,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R Z2423 u15 15) u45 45),Z6725,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3384,Z7658,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3458,(R (R Z7726 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R (R Z4574 u106 106) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1698 65),(R Z5573 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6769,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z176 1),Z3725,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1124,(R (R Z4938 u15 15) u79 79),Z1124,Z1124⟩,⟨(R u117 Z1913 117),(R (R Z5783 u106 106) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2714 u120 120),Z6975,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4050 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z5043 u15 15) u79 79) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2056,Z6106,Z2056,Z2056⟩,⟨(R Z2883 u64 64),(R (R Z7144 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u14 Z658 14),Z4185,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1481,(R (R Z5273 u106 106) u120 120),Z1481,Z1481⟩,⟨Z2264,Z6470,Z2264,Z2264⟩,⟨Z3158,Z7449,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3534,(R (R Z7781 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),Z4666,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1764 u106 106),(R Z5676 u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2582,(R (R Z6792 u64 64) u128 128),Z2582,Z2582⟩⟩,⟨⟨(R u14 Z237 14),Z3775,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1154,(R (R Z4972 u15 15) u79 79),Z1154,Z1154⟩,⟨Z1961,(R Z5839 u120 120),Z1961,Z1961⟩,⟨(R u117 Z2740 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z440,(R (R (R Z4081 u15 15) u79 79) u106 106),Z440,Z440⟩,⟨Z1328,(R Z5063 u106 106),Z1328,Z1328⟩,⟨(R u57 Z2093 57),Z6174,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2934 121),Z7191,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z676 14),Z4246,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u14 Z1510 14),(R Z5336 u120 120),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u109 Z2326 109),(R (R Z6566 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3232 u64 64),Z7502,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3615,(R Z7812 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),Z4707,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1817,(R Z5704 u120 120),Z1817,Z1817⟩,⟨Z2635,(R (R Z6847 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R Z303 u15 15),Z3828,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1181,(R (R Z5001 u15 15) u79 79),Z1181,Z1181⟩,⟨Z1982,Z5867,Z1982,Z1982⟩,⟨(R u53 Z2760 53),(R Z7065 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z546,(R (R (R Z4105 u15 15) u79 79) u120 120),Z546,Z546⟩,⟨(R u91 Z1378 91),Z5158,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2159,Z6270,Z2159,Z2159⟩,⟨(R u121 Z2973 121),Z7298,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4386,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5403,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u14 Z2366 14),(R Z6678 u111 111),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3339,(R (R Z7622 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3674,(R (R Z7845 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1102,(R (R Z4918 u15 15) u79 79),Z1102,Z1102⟩,⟨(R u68 Z1857 68),Z5746,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2672,Z6889,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z341 4),Z3866,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1231 u120 120),(R (R (R Z5019 u15 15) u79 79) u106 106),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2028 u111 111),(R Z6018 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2817 53),Z7108,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4126,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1418 u27 27),Z5201,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2219,(R Z6338 u111 111),Z2219,Z2219⟩,⟨(R Z3074 u64 64),(R (R (R Z7396 u64 64) u111 111) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z903,Z4502,Z903,Z903⟩,⟨(R u32 Z1612 32),Z5541,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2456,Z6734,Z2456,Z2456⟩,⟨Z3390,(R (R Z7666 u64 64) u128 128),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R (R Z7740 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R Z4585 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1720,Z5657,Z1720,Z1720⟩,⟨(R (R Z2505 u111 111) u128 128),Z6773,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z192 1),Z3730,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1128,(R (R Z4943 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1928,Z5800,Z1928,Z1928⟩,⟨(R Z2718 u120 120),Z6980,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4057 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1300,(R (R (R Z5047 u15 15) u79 79) u120 120),Z1300,Z1300⟩,⟨Z2061,Z6121,Z2061,Z2061⟩,⟨(R u57 Z2916 57),(R (R Z7151 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z662 14),Z4209,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R Z1498 u125 125),Z5282,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2274,(R (R Z6490 u64 64) u128 128),Z2274,Z2274⟩,⟨(R Z3182 u64 64),Z7461,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R (R (R Z7795 u64 64) u111 111) u128 128),(R u65 Z34 65)⟩,⟨Z1018,(R Z4677 u120 120),Z1018,Z1018⟩,⟨Z1787,(R Z5689 u120 120),Z1787,Z1787⟩,⟨Z2600,(R (R Z6817 u64 64) u128 128),Z2600,Z2600⟩⟩,⟨⟨Z251,Z3782,Z251,Z251⟩,⟨Z1161,(R (R Z4976 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1966,Z5846,Z1966,Z1966⟩,⟨(R u117 Z2745 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4086 u15 15) u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1335,Z5071,Z1335,Z1335⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6210,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R Z7247 u64 64) u128 128),(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R Z4275 u106 106),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z5366,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R Z6626 u64 64) u128 128),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3237,(R (R Z7530 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3620,(R (R Z7822 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1076,Z4722,Z1076,Z1076⟩,⟨(R u4 Z1827 4),Z5719,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2646,(R (R Z6862 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨Z311,Z3832,Z311,Z311⟩,⟨Z1189,(R (R Z5006 u15 15) u79 79),Z1189,Z1189⟩,⟨Z1998,Z5962,Z1998,Z1998⟩,⟨(R u117 Z2784 117),Z7072,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4109 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5174 u120 120),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2189,Z6286,Z2189,Z2189⟩,⟨(R u121 Z2979 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4406 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1555 32),(R Z5408 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u109 Z2377 109),(R Z6690 u111 111),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3353,(R (R Z7642 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3689,(R (R Z7851 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1107,(R (R Z4923 u15 15) u79 79),Z1107,Z1107⟩,⟨(R u68 Z1863 68),(R Z5755 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,(R (R Z6916 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z351 4),Z3875,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,(R (R Z5024 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2033,Z6034,Z2033,Z2033⟩,⟨(R u53 Z2822 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4146,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1429 91),(R Z5231 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6370,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3092,(R (R Z7422 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z914,Z4528,Z914,Z914⟩,⟨(R u32 Z1620 32),(R Z5550 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2463,Z6739,Z2463,Z2463⟩,⟨Z3417,Z7674,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R (R Z7753 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R Z4605 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1735,Z5661,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6778 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3754,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1134,(R (R (R Z4948 u15 15) u79 79) u120 120),Z1134,Z1134⟩,⟨Z1942,Z5806,Z1942,Z1942⟩,⟨(R u53 Z2726 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4068 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1313,(R (R (R Z5051 u15 15) u79 79) u120 120),Z1313,Z1313⟩,⟨Z2078,Z6142,Z2078,Z2078⟩,⟨(R u57 Z2921 57),(R Z7167 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4214 u106 106),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u32 Z1502 32),Z5293,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2285,Z6518,Z2285,Z2285⟩,⟨Z3204,Z7472,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3586,Z7801,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),Z4686,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1802,(R Z5694 u120 120),Z1802,Z1802⟩,⟨Z2607,Z6825,Z2607,Z2607⟩⟩,⟨⟨(R Z275 u78 78),Z3789,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1165,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1165,Z1165⟩,⟨Z1972,Z5855,Z1972,Z1972⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7052 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4094 u15 15) u79 79),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1339,Z5086,Z1339,Z1339⟩,⟨Z2141,(R (R Z6230 u64 64) u128 128),Z2141,Z2141⟩,⟨(R u57 Z2949 57),Z7270,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4294,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1518,(R Z5380 u106 106),Z1518,Z1518⟩,⟨Z2348,(R Z6642 u111 111),Z2348,Z2348⟩,⟨(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R Z7566 u64 64) u128 128),(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3642,(R (R Z7832 u64 64) u128 128),(R u4 Z149 4)⟩,⟨Z1087,(R (R Z4909 u15 15) u79 79),Z1087,Z1087⟩,⟨(R u4 Z1834 4),Z5724,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2661 u123 123),Z6874,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R Z329 u79 79),Z3841,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1197 32),(R (R Z5010 u15 15) u79 79),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2009,Z5978,Z2009,Z2009⟩,⟨(R u117 Z2788 117),Z7078,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4115 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5182,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2198,Z6302,Z2198,Z2198⟩,⟨(R u57 Z3001 57),(R (R Z7352 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z879,(R Z4474 u106 106),Z879,Z879⟩,⟨(R u91 Z1590 91),(R Z5414 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2406,(R (R Z6710 u64 64) u128 128),Z2406,Z2406⟩,⟨Z3372,Z7654,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3696,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1115,(R (R Z4928 u15 15) u79 79),Z1115,Z1115⟩,⟨(R u53 Z1887 53),(R Z5774 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2684,Z6940,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z365 68),Z3879,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1254 57),(R (R Z5028 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2042,Z6074,Z2042,Z2042⟩,⟨(R u117 Z2846 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u109 Z644 109),Z4154,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1446 u96 96),Z5256,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2242,Z6422,Z2242,Z2242⟩,⟨(R (R Z3099 u123 123) u128 128),Z7430,(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨Z940,Z4551,Z940,Z940⟩,⟨(R (R u32 Z1630 32) u64 64),Z5556,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2475 u64 64),Z6744,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3427,(R (R Z7684 u64 64) u128 128),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,(R (R Z7704 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u91 Z961 91),(R Z4566 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1689 65),Z5570,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,(R (R Z6763 u64 64) u128 128),Z2493,Z2493⟩⟩,⟨⟨(R u68 Z173 68),Z3715,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1120,(R (R Z4934 u15 15) u79 79),Z1120,Z1120⟩,⟨(R u117 Z1907 117),(R (R Z5779 u106 106) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2706,Z6965,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z373 68),Z3884,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5040 u15 15) u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2052,(R Z6090 u111 111),Z2052,Z2052⟩,⟨(R Z2880 u64 64),Z7133,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4173 u120 120),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1474,Z5267,Z1474,Z1474⟩,⟨Z2254,Z6454,Z2254,Z2254⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7444,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3528,(R (R (R Z7767 u64 64) u111 111) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),Z4619,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1761,(R Z5669 u106 106),Z1761,Z1761⟩,⟨Z2560,Z6787,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z219 65),Z3761,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,(R (R Z4968 u15 15) u79 79),Z1151,Z1151⟩,⟨Z1954,(R Z5812 u120 120),Z1954,Z1954⟩,⟨(R u53 Z2736 53),(R Z7013 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4078 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1325,(R (R Z5056 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2083,(R Z6158 u111 111),Z2083,Z2083⟩,⟨(R u57 Z2929 57),Z7173,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4238 u120 120),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1507,(R Z5308 u120 120),Z1507,Z1507⟩,⟨(R Z2292 u106 106),Z6546,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3209 u125 125),(R (R (R Z7487 u64 64) u111 111) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3596,(R (R Z7807 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),Z4702,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1814,Z5701,Z1814,Z1814⟩,⟨Z2613,Z6840,Z2613,Z2613⟩⟩,⟨⟨Z281,Z3823,Z281,Z281⟩,⟨Z1178,(R (R (R Z4998 u15 15) u79 79) u120 120),Z1178,Z1178⟩,⟨Z1977,Z5862,Z1977,Z1977⟩,⟨(R u53 Z2757 53),Z7062,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4102 u15 15) u79 79),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1372 91),(R (R Z5153 u106 106) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2154,Z6250,Z2154,Z2154⟩,⟨(R u57 Z2954 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4374,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1544,(R Z5399 u120 120),Z1544,Z1544⟩,⟨(R u14 Z2363 14),Z6666,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3331,(R (R Z7596 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3651,(R (R (R Z7841 u64 64) u111 111) u128 128),(R u4 Z154 4)⟩,⟨Z1098,(R (R Z4915 u15 15) u79 79),Z1098,Z1098⟩,⟨(R u68 Z1851 68),Z5740,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2668,(R (R Z6883 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u4 Z335 4),Z3861,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1211,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1211,Z1211⟩,⟨(R Z2025 u111 111),Z6006,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2808 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4120 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1410,(R Z5189 u120 120),Z1410,Z1410⟩,⟨Z2213,Z6326,Z2213,Z2213⟩,⟨Z3052,(R (R Z7391 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z897,Z4494,Z897,Z897⟩,⟨(R u32 Z1608 32),(R Z5528 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2426 u15 15),(R (R Z6730 u64 64) u128 128),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3385,(R (R Z7659 u64 64) u128 128),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R (R Z7729 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z4578 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1700 65),(R Z5582 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2502 u111 111),Z6770,(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨(R u1 Z180 1),Z3726,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1125,(R (R Z4940 u15 15) u79 79),Z1125,Z1125⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5785 u106 106) u120 120),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R Z2715 u120 120),Z6976,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z384,(R (R Z4052 u15 15) u79 79),Z384,Z384⟩,⟨(R u121 Z1280 121),(R (R Z5044 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2057,Z6110,Z2057,Z2057⟩,⟨(R Z2884 u64 64),Z7146,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u14 Z659 14),Z4190,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1487,(R Z5276 u106 106),Z1487,Z1487⟩,⟨Z2267,Z6474,Z2267,Z2267⟩,⟨(R Z3179 u64 64),(R (R Z7452 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R (R Z7786 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z4671,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1765,Z5678,Z1765,Z1765⟩,⟨Z2583,Z6800,Z2583,Z2583⟩⟩,⟨⟨(R u14 Z242 14),Z3776,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1157,(R (R Z4973 u15 15) u79 79),Z1157,Z1157⟩,⟨Z1963,Z5841,Z1963,Z1963⟩,⟨(R u117 Z2741 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u14 Z453 14),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1330,Z5064,Z1330,Z1330⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6186,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2942 121),Z7195,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z677 14),Z4258,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u32 Z1511 32),Z5338,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u109 Z2328 109),Z6577,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3233 u64 64),Z7510,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3616,(R (R Z7814 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),Z4708,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1818,(R Z5708 u106 106),Z1818,Z1818⟩,⟨Z2637,(R (R Z6855 u64 64) u128 128),Z2637,Z2637⟩⟩,⟨⟨Z304,Z3829,Z304,Z304⟩,⟨Z1182,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1182,Z1182⟩,⟨Z1984,(R Z5869 u120 120),Z1984,Z1984⟩,⟨(R u53 Z2761 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4106 u15 15) u79 79) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1379 91),Z5163,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2160,Z6274,Z2160,Z2160⟩,⟨(R u121 Z2974 121),Z7301,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4397,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1551 u78 78),(R Z5404 u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u14 Z2367 14),Z6682,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3341,(R (R (R Z7631 u64 64) u111 111) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3675,(R (R (R Z7847 u64 64) u111 111) u128 128),(R u68 Z161 68)⟩,⟨Z1103,(R (R Z4919 u15 15) u79 79),Z1103,Z1103⟩,⟨(R u68 Z1859 68),(R Z5747 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2673,Z6893,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z345 4),Z3868,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z5020 u15 15) u79 79) u106 106),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2029 u111 111),Z6022,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2818 53),Z7112,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4134,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1422 91),(R Z5204 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2224,Z6342,Z2224,Z2224⟩,⟨(R Z3075 u64 64),(R (R Z7397 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z908,Z4506,Z908,Z908⟩,⟨(R u32 Z1614 32),(R Z5542 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2458,Z6736,Z2458,Z2458⟩,⟨Z3412,Z7667,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,Z7742,(R u1 Z16 1)⟩,⟨(R u4 Z984 4),(R Z4587 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1726,Z5658,Z1726,Z1726⟩,⟨(R Z2506 u128 128),Z6774,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3732,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1129,(R (R Z4945 u15 15) u79 79),Z1129,Z1129⟩,⟨Z1935,Z5801,Z1935,Z1935⟩,⟨(R u53 Z2721 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4058 u15 15) u79 79),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1302,(R (R Z5048 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2065,Z6122,Z2065,Z2065⟩,⟨(R u57 Z2917 57),(R (R Z7157 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4210,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1499 u125 125),Z5283,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2275,Z6494,Z2275,Z2275⟩,⟨Z3183,Z7466,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R (R Z7796 u64 64) u128 128),Z35⟩,⟨Z1023,(R Z4678 u120 120),Z1023,Z1023⟩,⟨Z1788,Z5691,Z1788,Z1788⟩,⟨Z2601,Z6819,Z2601,Z2601⟩⟩,⟨⟨Z258,Z3784,Z258,Z258⟩,⟨Z1162,(R (R Z4977 u15 15) u79 79),Z1162,Z1162⟩,⟨Z1968,(R Z5848 u120 120),Z1968,Z1968⟩,⟨(R u117 Z2747 117),Z7038,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4087 u15 15) u79 79),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1336,Z5072,Z1336,Z1336⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6214,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2946,Z7251,Z2946,Z2946⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),Z4286,(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨(R u32 Z1515 32),(R Z5376 u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6630,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z7540,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3621,(R (R Z7826 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1077,(R (R Z4904 u15 15) u79 79),Z1077,Z1077⟩,⟨(R u4 Z1828 4),Z5720,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,(R (R Z6868 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z317,Z3833,Z317,Z317⟩,⟨(R u32 Z1191 32),(R (R Z5007 u15 15) u79 79),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2000,Z5966,Z2000,Z2000⟩,⟨(R u117 Z2785 117),Z7073,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4110 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5176,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2191,(R (R Z6290 u64 64) u128 128),Z2191,Z2191⟩,⟨(R u121 Z2981 121),(R (R Z7331 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z859,Z4410,Z859,Z859⟩,⟨(R u32 Z1557 32),Z5409,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u109 Z2382 109),Z6694,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3355,Z7643,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3690,(R (R (R Z7852 u64 64) u111 111) u128 128),(R u68 Z165 68)⟩,⟨Z1110,(R (R Z4925 u15 15) u79 79),Z1110,Z1110⟩,⟨(R u68 Z1864 68),(R Z5756 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2678,Z6917,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z352 4),Z3876,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5025 u15 15) u79 79) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2038,Z6038,Z2038,Z2038⟩,⟨(R u117 Z2843 117),Z7118,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z595,(R Z4149 u106 106),Z595,Z595⟩,⟨(R u91 Z1430 91),Z5247,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2239 u123 123),Z6377,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3093,Z7424,Z3093,Z3093⟩⟩,⟨⟨Z916,(R Z4538 u120 120),Z916,Z916⟩,⟨(R u32 Z1623 32),Z5552,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2467,Z6740,Z2467,Z2467⟩,⟨Z3422,(R Z7675 u111 111),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R Z7756 u111 111),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),Z4610,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1738,Z5662,Z1738,Z1738⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6781,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3756,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1135,(R (R Z4949 u15 15) u79 79),Z1135,Z1135⟩,⟨Z1945,Z5808,Z1945,Z1945⟩,⟨(R u53 Z2728 53),Z7005,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4073 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1314,(R (R (R Z5052 u15 15) u79 79) u120 120),Z1314,Z1314⟩,⟨(R Z2079 u120 120),Z6145,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2922 57),Z7168,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4216 u106 106),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5294 u120 120),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2287,(R (R Z6529 u64 64) u128 128),Z2287,Z2287⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7473 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3589,(R (R Z7802 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1039 53),Z4690,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1803,Z5695,Z1803,Z1803⟩,⟨Z2608,(R (R Z6828 u64 64) u128 128),Z2608,Z2608⟩⟩,⟨⟨(R Z276 u78 78),Z3799,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1172,(R (R Z4993 u15 15) u79 79),Z1172,Z1172⟩,⟨Z1973,Z5856,Z1973,Z1973⟩,⟨Z2753,Z7053,Z2753,Z2753⟩⟩,⟨⟨Z493,(R (R Z4095 u15 15) u79 79),Z493,Z493⟩,⟨Z1340,(R Z5105 u106 106),Z1340,Z1340⟩,⟨Z2145,Z6234,Z2145,Z2145⟩,⟨(R u57 Z2950 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4298 u120 120),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u14 Z1519 14),(R Z5381 u106 106),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2359,(R (R Z6650 u64 64) u128 128),Z2359,Z2359⟩,⟨Z3317,Z7574,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3644,Z7835,(R u4 Z150 4)⟩,⟨Z1088,(R (R Z4910 u15 15) u79 79),Z1088,Z1088⟩,⟨(R u4 Z1836 4),Z5732,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2663 u123 123),(R (R Z6877 u64 64) u128 128),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z330,Z3854,Z330,Z330⟩,⟨(R u32 Z1200 32),(R (R Z5011 u15 15) u79 79),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2010,Z5982,Z2010,Z2010⟩,⟨(R u117 Z2789 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4116 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,(R Z5183 u120 120),Z1394,Z1394⟩,⟨Z2200,Z6306,Z2200,Z2200⟩,⟨(R u57 Z3002 57),Z7358,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z882,Z4477,Z882,Z882⟩,⟨(R u91 Z1592 91),Z5521,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2407,Z6715,Z2407,Z2407⟩,⟨Z3373,Z7655,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3707,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1116,(R (R Z4930 u15 15) u79 79),Z1116,Z1116⟩,⟨(R Z1893 u45 45),(R (R Z5775 u106 106) u120 120),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2692,(R (R Z6945 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R u68 Z366 68),Z3880,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5036 u15 15) u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2044,Z6077,Z2044,Z2044⟩,⟨(R u117 Z2847 117),Z7128,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u109 Z645 109),Z4162,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1447,(R Z5258 u106 106),Z1447,Z1447⟩,⟨Z2243,Z6425,Z2243,Z2243⟩,⟨(R (R Z3100 u123 123) u128 128),(R (R Z7433 u64 64) u128 128),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4553 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5557,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R Z2477 u64 64),(R Z6745 u111 111),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3428,(R (R (R Z7686 u64 64) u111 111) u128 128),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3455,(R (R Z7711 u64 64) u128 128),(R u1 Z6 1)⟩,⟨Z966,(R Z4570 u106 106),Z966,Z966⟩,⟨(R u65 Z1692 65),Z5571,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,Z6764,Z2495,Z2495⟩⟩,⟨⟨(R u68 Z174 68),Z3716,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1122,(R (R Z4935 u15 15) u79 79),Z1122,Z1122⟩,⟨(R u117 Z1909 117),(R Z5780 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2707,Z6967,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z377 68),Z3886,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5041 u15 15) u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2053,(R (R Z6098 u64 64) u128 128),Z2053,Z2053⟩,⟨(R Z2881 u64 64),Z7135,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4174 u120 120),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1476,(R Z5270 u106 106),Z1476,Z1476⟩,⟨Z2256,Z6462,Z2256,Z2256⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7445,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3530,(R (R Z7768 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z4652,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1762 u106 106),Z5673,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2576,Z6788,Z2576,Z2576⟩⟩,⟨⟨Z225,Z3762,Z225,Z225⟩,⟨Z1152,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1152,Z1152⟩,⟨Z1957,(R Z5813 u120 120),Z1957,Z1957⟩,⟨(R u117 Z2737 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4079 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1326,Z5057,Z1326,Z1326⟩,⟨(R u57 Z2086 57),Z6162,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2932 121),Z7181,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4240 u120 120),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u14 Z1508 14),(R Z5309 u120 120),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2293,Z6550,Z2293,Z2293⟩,⟨Z3211,(R (R Z7488 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z7810,Z88⟩,⟨(R u117 Z1059 117),Z4704,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1815,(R Z5702 u120 120),Z1815,Z1815⟩,⟨Z2623,Z6843,Z2623,Z2623⟩⟩,⟨⟨Z291,Z3826,Z291,Z291⟩,⟨Z1179,(R (R Z4999 u15 15) u79 79),Z1179,Z1179⟩,⟨Z1979,(R Z5864 u120 120),Z1979,Z1979⟩,⟨(R u53 Z2758 53),Z7063,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4103 u15 15) u79 79),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1373 91),(R Z5154 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2157,Z6254,Z2157,Z2157⟩,⟨(R u57 Z2955 57),Z7295,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4378,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5401,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u14 Z2364 14),(R (R Z6670 u64 64) u128 128),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3333,Z7601,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3663,(R (R Z7842 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1100,(R (R Z4916 u15 15) u79 79),Z1100,Z1100⟩,⟨(R u68 Z1853 68),Z5742,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2670,Z6886,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z339 4),Z3862,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1229 u96 96),(R (R (R (R Z5017 u15 15) u79 79) u106 106) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2026,Z6010,Z2026,Z2026⟩,⟨(R u53 Z2809 53),Z7097,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4122,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1412 32),Z5191,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2215,Z6330,Z2215,Z2215⟩,⟨Z3072,(R Z7392 u111 111),Z3072,Z3072⟩⟩,⟨⟨Z899,(R Z4497 u120 120),Z899,Z899⟩,⟨(R u32 Z1609 32),Z5530,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2454,Z6732,Z2454,Z2454⟩,⟨Z3386,Z7661,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3489,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R Z4579 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1706,Z5586,Z1706,Z1706⟩,⟨(R (R Z2503 u111 111) u128 128),Z6771,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z181 1),Z3727,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1126,(R (R Z4941 u15 15) u79 79),Z1126,Z1126⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5796,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2716,Z6978,Z2716,Z2716⟩⟩,⟨⟨Z387,(R (R Z4054 u15 15) u79 79),Z387,Z387⟩,⟨Z1288,(R (R Z5045 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2058,Z6114,Z2058,Z2058⟩,⟨(R Z2885 u64 64),Z7148,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u14 Z660 14),Z4198,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R Z1495 u125 125),Z5278,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2268,Z6478,Z2268,Z2268⟩,⟨(R Z3180 u64 64),Z7456,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R (R Z7790 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),Z4674,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1770,Z5687,Z1770,Z1770⟩,⟨Z2585,(R (R Z6805 u64 64) u128 128),Z2585,Z2585⟩⟩,⟨⟨(R u14 Z243 14),Z3778,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1158,(R (R Z4974 u15 15) u79 79),Z1158,Z1158⟩,⟨Z1964,Z5842,Z1964,Z1964⟩,⟨(R u117 Z2742 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u14 Z459 14),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1331,Z5066,Z1331,Z1331⟩,⟨(R u121 Z2123 121),Z6194,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R (R Z7201 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z758,Z4266,Z758,Z758⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5356,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u109 Z2330 109),Z6578,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3234 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3617,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4713 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1822 4),(R Z5710 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2639,Z6859,Z2639,Z2639⟩⟩,⟨⟨(R Z306 u15 15),Z3830,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u32 Z1184 32),(R (R Z5003 u15 15) u79 79),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1986,Z5954,Z1986,Z1986⟩,⟨(R u53 Z2762 53),Z7070,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4107 u15 15) u79 79) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1381 91),Z5164,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2161,Z6278,Z2161,Z2161⟩,⟨(R u121 Z2976 121),Z7302,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4398,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5405,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u14 Z2368 14),(R (R Z6685 u64 64) u128 128),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3351,Z7633,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3677,(R (R Z7848 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1104,(R (R Z4920 u15 15) u79 79),Z1104,Z1104⟩,⟨(R u68 Z1860 68),(R Z5748 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2674,(R (R Z6900 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u4 Z346 4),Z3873,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5022 u15 15) u79 79),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2030,(R (R Z6026 u64 64) u128 128),Z2030,Z2030⟩,⟨(R u53 Z2820 53),Z7114,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4141,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1423 91),(R Z5225 u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2230,(R (R Z6346 u64 64) u128 128),Z2230,Z2230⟩,⟨Z3076,(R (R Z7410 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z911,(R Z4513 u106 106),Z911,Z911⟩,⟨(R u32 Z1617 32),(R Z5544 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2459,Z6737,Z2459,Z2459⟩,⟨Z3413,(R Z7670 u111 111),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3500,(R (R Z7747 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z986 4),Z4596,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1729,(R Z5659 u120 120),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6775,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3750,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1130,(R (R Z4946 u15 15) u79 79),Z1130,Z1130⟩,⟨Z1937,Z5802,Z1937,Z1937⟩,⟨(R u53 Z2722 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4060 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1305,(R (R Z5049 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2071,Z6126,Z2071,Z2071⟩,⟨(R u57 Z2918 57),(R (R Z7162 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4211,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1500,Z5284,Z1500,Z1500⟩,⟨Z2276,Z6509,Z2276,Z2276⟩,⟨(R Z3184 u64 64),(R (R Z7467 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3568,Z7797,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),Z4682,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1789,Z5692,Z1789,Z1789⟩,⟨Z2602,Z6821,Z2602,Z2602⟩⟩,⟨⟨Z264,Z3786,Z264,Z264⟩,⟨Z1163,(R (R Z4978 u15 15) u79 79),Z1163,Z1163⟩,⟨Z1970,(R Z5849 u120 120),Z1970,Z1970⟩,⟨(R u117 Z2748 117),Z7042,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4088 u15 15) u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1337,Z5081,Z1337,Z1337⟩,⟨Z2138,Z6218,Z2138,Z2138⟩,⟨(R u57 Z2947 57),(R (R Z7256 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4290,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R (R Z5378 u106 106) u120 120),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6634,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z7545 u64 64) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3633,(R (R Z7829 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1081,(R (R Z4905 u15 15) u79 79),Z1081,Z1081⟩,⟨(R u4 Z1831 4),Z5722,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,(R Z6871 u111 111),Z2658,Z2658⟩⟩,⟨⟨Z323,Z3837,Z323,Z323⟩,⟨Z1192,(R (R (R Z5008 u15 15) u79 79) u120 120),Z1192,Z1192⟩,⟨Z2001,Z5970,Z2001,Z2001⟩,⟨(R u117 Z2786 117),Z7076,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4113 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5177,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2194,Z6294,Z2194,Z2194⟩,⟨(R Z2998 u106 106),Z7339,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z864,Z4414,Z864,Z864⟩,⟨(R u32 Z1562 32),(R Z5412 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2388,(R (R Z6698 u64 64) u128 128),Z2388,Z2388⟩,⟨Z3357,Z7647,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3691,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1113,(R (R Z4926 u15 15) u79 79),Z1113,Z1113⟩,⟨Z1871,(R Z5758 u106 106),Z1871,Z1871⟩,⟨Z2681,(R (R Z6931 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z353 4),Z3877,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1245 57),(R (R Z5026 u15 15) u79 79),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2040,Z6042,Z2040,Z2040⟩,⟨(R u117 Z2844 117),Z7123,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z599,(R Z4150 u106 106),Z599,Z599⟩,⟨Z1435,(R Z5248 u106 106),Z1435,Z1435⟩,⟨(R (R Z2240 u111 111) u123 123),Z6386,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3094,Z7428,Z3094,Z3094⟩⟩,⟨⟨Z917,Z4542,Z917,Z917⟩,⟨(R (R u32 Z1628 32) u64 64),Z5553,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2469,Z6742,Z2469,Z2469⟩,⟨Z3424,(R (R Z7677 u64 64) u128 128),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R (R Z7758 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z4612,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1744,(R Z5663 u106 106),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6782,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3757,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1137,(R (R Z4950 u15 15) u79 79),Z1137,Z1137⟩,⟨Z1947,Z5809,Z1947,Z1947⟩,⟨(R u53 Z2729 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4074 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1315,(R (R (R Z5053 u15 15) u79 79) u120 120),Z1315,Z1315⟩,⟨(R Z2080 u120 120),Z6146,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2926 57),(R (R Z7169 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z668 14),Z4218,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u32 Z1504 32),Z5296,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2289 u106 106),(R (R Z6530 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7478 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3591,Z7803,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1044,Z4692,Z1044,Z1044⟩,⟨Z1805,(R Z5698 u120 120),Z1805,Z1805⟩,⟨Z2609,Z6829,Z2609,Z2609⟩⟩,⟨⟨Z277,Z3801,Z277,Z277⟩,⟨Z1174,(R (R Z4995 u15 15) u79 79),Z1174,Z1174⟩,⟨Z1974,(R Z5858 u120 120),Z1974,Z1974⟩,⟨(R u53 Z2754 53),Z7056,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4096 u15 15) u79 79),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1368 91),Z5108,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2147,Z6238,Z2147,Z2147⟩,⟨(R u57 Z2951 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4302,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1531,Z5383,Z1531,Z1531⟩,⟨Z2360,Z6654,Z2360,Z2360⟩,⟨Z3319,Z7576,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3645,(R (R Z7836 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1090,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1090,Z1090⟩,⟨(R u4 Z1837 4),(R Z5734 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2665 u123 123),(R Z6878 u111 111),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R Z332 u79 79),Z3858,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u32 Z1202 32),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2013,Z5986,Z2013,Z2013⟩,⟨(R Z2805 u120 120),Z7085,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4117 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1405 32),Z5184,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2207,Z6310,Z2207,Z2207⟩,⟨(R u57 Z3010 57),(R (R Z7361 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z885,Z4488,Z885,Z885⟩,⟨(R u91 Z1597 91),(R Z5522 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2409,Z6716,Z2409,Z2409⟩,⟨Z3375,Z7656,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3710,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1117,(R (R Z4931 u15 15) u79 79),Z1117,Z1117⟩,⟨(R u117 Z1900 117),(R Z5776 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2694,(R (R Z6958 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z367 68),Z3881,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R (R Z5037 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2046,Z6078,Z2046,Z2046⟩,⟨(R u117 Z2848 117),Z7129,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4165,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1469,Z5261,Z1469,Z1469⟩,⟨Z2245,Z6430,Z2245,Z2245⟩,⟨(R (R Z3101 u123 123) u128 128),Z7434,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R Z942 u27 27),(R Z4562 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1659,Z5566,Z1659,Z1659⟩,⟨(R Z2478 u64 64),(R (R Z6747 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3430,(R (R Z7687 u64 64) u128 128),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3456,(R (R Z7722 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z970,(R (R Z4573 u106 106) u120 120),Z970,Z970⟩,⟨(R u65 Z1694 65),Z5572,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,Z6767,Z2498,Z2498⟩⟩,⟨⟨Z175,Z3719,Z175,Z175⟩,⟨Z1123,(R (R Z4936 u15 15) u79 79),Z1123,Z1123⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5782 u106 106),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R Z2713 u120 120),(R (R Z6970 u64 64) u128 128),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z3899 u15 15) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5042 u15 15) u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2055,Z6102,Z2055,Z2055⟩,⟨Z2882,(R (R Z7136 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u14 Z657 14),Z4182,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1479,(R Z5271 u106 106),Z1479,Z1479⟩,⟨Z2258,Z6466,Z2258,Z2258⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7448,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,(R (R Z7775 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z4656,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1763 u106 106),Z5675,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2581,Z6789,Z2581,Z2581⟩⟩,⟨⟨Z228,Z3763,Z228,Z228⟩,⟨Z1153,(R (R Z4970 u15 15) u79 79),Z1153,Z1153⟩,⟨Z1959,Z5838,Z1959,Z1959⟩,⟨(R u117 Z2738 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z436,(R (R Z4080 u15 15) u79 79),Z436,Z436⟩,⟨Z1327,Z5062,Z1327,Z1327⟩,⟨(R u57 Z2091 57),(R (R Z6166 u64 64) u128 128),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2933 121),(R (R Z7187 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z675 14),Z4242,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1509,Z5333,Z1509,Z1509⟩,⟨(R Z2294 u106 106),Z6554,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3231,(R (R Z7500 u64 64) u128 128),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3614,(R (R Z7811 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),Z4706,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1816,(R Z5703 u120 120),Z1816,Z1816⟩,⟨Z2634,Z6844,Z2634,Z2634⟩⟩,⟨⟨(R Z302 u15 15),Z3827,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1180,(R (R Z5000 u15 15) u79 79),Z1180,Z1180⟩,⟨Z1981,Z5866,Z1981,Z1981⟩,⟨(R u53 Z2759 53),Z7064,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4104 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1375 91),(R Z5156 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2158,Z6266,Z2158,Z2158⟩,⟨(R u57 Z2956 57),Z7297,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4382 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5402,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2365,Z6674,Z2365,Z2365⟩,⟨Z3337,(R (R Z7604 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3671,(R Z7843 u111 111),(R u4 Z158 4)⟩,⟨Z1101,(R (R (R Z4917 u15 15) u79 79) u120 120),Z1101,Z1101⟩,⟨(R u68 Z1854 68),Z5744,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2671,Z6887,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z340 4),Z3863,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z5018 u15 15) u79 79) u106 106),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2027 u111 111),Z6014,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2810 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4124,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1413 32),(R Z5198 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2217,Z6334,Z2217,Z2217⟩,⟨(R Z3073 u64 64),(R (R Z7394 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z901,(R Z4498 u120 120),Z901,Z901⟩,⟨(R u32 Z1611 32),Z5535,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2455,Z6733,Z2455,Z2455⟩,⟨Z3388,Z7663,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3491,(R (R Z7732 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R Z4582 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1712,Z5656,Z1712,Z1712⟩,⟨(R (R Z2504 u111 111) u128 128),Z6772,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z186 1),Z3729,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1127,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1127,Z1127⟩,⟨Z1924,(R Z5798 u120 120),Z1924,Z1924⟩,⟨(R Z2717 u120 120),(R Z6979 u111 111),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4056 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,(R (R Z5046 u15 15) u79 79),Z1296,Z1296⟩,⟨Z2060,Z6118,Z2060,Z2060⟩,⟨(R u57 Z2914 57),(R Z7149 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z661 14),Z4206,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R Z1496 u125 125),Z5280,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2273,(R Z6482 u111 111),Z2273,Z2273⟩,⟨(R Z3181 u64 64),(R (R Z7460 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,(R (R Z7793 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),Z4676,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1782,Z5688,Z1782,Z1782⟩,⟨Z2599,Z6808,Z2599,Z2599⟩⟩,⟨⟨(R u14 Z248 14),Z3780,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1160,(R (R (R Z4975 u15 15) u79 79) u120 120),Z1160,Z1160⟩,⟨Z1965,(R Z5843 u120 120),Z1965,Z1965⟩,⟨(R u117 Z2744 117),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z464,(R (R Z4085 u15 15) u79 79),Z464,Z464⟩,⟨Z1334,Z5070,Z1334,Z1334⟩,⟨(R u121 Z2125 121),Z6206,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),(R (R Z7237 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R Z4274 u106 106),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨(R u32 Z1513 32),(R Z5359 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z6598 u64 64) u128 128),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R Z3235 u64 64),(R (R Z7521 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3619,(R (R Z7817 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4714 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1825 4),Z5718,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2645,(R Z6860 u111 111),Z2645,Z2645⟩⟩,⟨⟨Z310,Z3831,Z310,Z310⟩,⟨Z1186,(R (R Z5005 u15 15) u79 79),Z1186,Z1186⟩,⟨Z1995,Z5958,Z1995,Z1995⟩,⟨(R u53 Z2763 53),Z7071,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4108 u15 15) u79 79) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1384 91),Z5172,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2162,(R Z6282 u111 111),Z2162,Z2162⟩,⟨(R u121 Z2977 121),Z7303,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4402,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1553,Z5407,Z1553,Z1553⟩,⟨(R u109 Z2376 109),(R (R Z6686 u64 64) u128 128),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3352,Z7638,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3684,(R (R (R Z7850 u64 64) u111 111) u128 128),(R u68 Z163 68)⟩,⟨Z1105,(R (R Z4921 u15 15) u79 79),Z1105,Z1105⟩,⟨(R u68 Z1862 68),(R Z5754 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2675,Z6910,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z347 4),Z3874,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5023 u15 15) u79 79),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2032,Z6030,Z2032,Z2032⟩,⟨(R u53 Z2821 53),Z7116,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4142,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1424 91),Z5228,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6354,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R Z3078 u64 64),Z7413,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z913,Z4517,Z913,Z913⟩,⟨(R u32 Z1618 32),(R (R Z5547 u106 106) u120 120),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2461,Z6738,Z2461,Z2461⟩,⟨Z3415,(R (R Z7672 u64 64) u128 128),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,Z7748,(R u1 Z18 1)⟩,⟨(R u4 Z987 4),Z4604,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1734,Z5660,Z1734,Z1734⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6776 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3753,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1132,(R (R Z4947 u15 15) u79 79),Z1132,Z1132⟩,⟨Z1939,Z5805,Z1939,Z1939⟩,⟨(R u53 Z2725 53),Z6995,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4066 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1311,(R (R Z5050 u15 15) u79 79),Z1311,Z1311⟩,⟨(R Z2077 u120 120),Z6130,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2920 57),(R (R Z7166 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z665 14),Z4212,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u32 Z1501 32),Z5292,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2278,Z6514,Z2278,Z2278⟩,⟨Z3203,Z7468,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3570,(R Z7800 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),Z4683,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1790,Z5693,Z1790,Z1790⟩,⟨Z2606,Z6823,Z2606,Z2606⟩⟩,⟨⟨Z270,Z3787,Z270,Z270⟩,⟨Z1164,(R (R Z4991 u15 15) u79 79),Z1164,Z1164⟩,⟨Z1971,Z5852,Z1971,Z1971⟩,⟨(R u117 Z2751 117),Z7046,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4093 u15 15) u79 79),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1338,(R Z5084 u120 120),Z1338,Z1338⟩,⟨Z2140,(R Z6222 u111 111),Z2140,Z2140⟩,⟨(R u57 Z2948 57),Z7266,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4291,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u14 Z1517 14),(R Z5379 u106 106),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z6638,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R (R Z7551 u64 64) u128 128),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3635,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u4 Z144 4)⟩,⟨Z1082,(R (R Z4907 u15 15) u79 79),Z1082,Z1082⟩,⟨(R u4 Z1833 4),Z5723,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2660 u123 123),(R (R Z6873 u64 64) u128 128),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R Z328 u79 79),Z3840,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u32 Z1196 32),(R (R Z5009 u15 15) u79 79),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2007,Z5974,Z2007,Z2007⟩,⟨(R u117 Z2787 117),Z7077,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4114 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5179 u120 120),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2196,Z6298,Z2196,Z2196⟩,⟨(R u57 Z3000 57),(R (R Z7342 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z873,(R Z4473 u106 106),Z873,Z873⟩,⟨Z1568,(R Z5413 u120 120),Z1568,Z1568⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R (R Z6706 u64 64) u111 111) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3359,(R (R Z7651 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3692,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1114,Z1114⟩,⟨(R u53 Z1874 53),(R Z5759 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2683,Z6934,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z361 68),Z3878,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),(R (R Z5027 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2041,Z6054,Z2041,Z2041⟩,⟨(R u117 Z2845 117),Z7126,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z4153,(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨Z1436,Z5251,Z1436,Z1436⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z6398 u64 64) u128 128),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3098,Z7429,Z3098,Z3098⟩⟩,⟨⟨(R Z938 u27 27),Z4546,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5555 u120 120),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2472,Z6743,Z2472,Z2472⟩,⟨Z3425,(R (R Z7681 u64 64) u128 128),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R (R Z7762 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),Z4613,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1750,(R Z5665 u106 106),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6783,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3758,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1146,(R (R Z4951 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1948,Z5810,Z1948,Z1948⟩,⟨(R u53 Z2732 53),Z7009,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4076 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,(R (R Z5054 u15 15) u79 79),Z1317,Z1317⟩,⟨(R Z2081 u120 120),Z6150,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2927 57),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4230,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1505,Z5297,Z1505,Z1505⟩,⟨(R Z2290 u106 106),Z6538,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7482 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3593,(R Z7805 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4694 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1808,Z5699,Z1808,Z1808⟩,⟨Z2610,(R (R Z6838 u64 64) u128 128),Z2610,Z2610⟩⟩,⟨⟨(R Z279 u78 78),Z3806,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1176,(R (R Z4996 u15 15) u79 79),Z1176,Z1176⟩,⟨Z1975,Z5860,Z1975,Z1975⟩,⟨(R u53 Z2755 53),Z7058,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4098 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1369 91),Z5131,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2149,Z6242,Z2149,Z2149⟩,⟨(R u57 Z2952 57),(R (R Z7289 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4303,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1533,Z5397,Z1533,Z1533⟩,⟨(R u14 Z2361 14),Z6658,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3323,(R (R Z7577 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3647,(R Z7837 u111 111),(R u4 Z152 4)⟩,⟨Z1093,(R (R Z4912 u15 15) u79 79),Z1093,Z1093⟩,⟨(R u4 Z1838 4),Z5735,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,(R (R Z6880 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R Z333 u79 79),Z3859,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1205,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1205,Z1205⟩,⟨Z2016,Z5990,Z2016,Z2016⟩,⟨Z2806,Z7087,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4118 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1406 32),Z5186,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2210,Z6318,Z2210,Z2210⟩,⟨(R u57 Z3011 57),Z7373,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z887,Z4489,Z887,Z887⟩,⟨(R (R Z1603 u79 79) u96 96),Z5523,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2418,Z6719,Z2418,Z2418⟩,⟨Z3382,(R Z7657 u111 111),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3712,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1118,(R (R Z4932 u15 15) u79 79),Z1118,Z1118⟩,⟨(R u117 Z1903 117),(R Z5777 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2700,Z6961,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z371 68),Z3882,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z5038 u15 15) u79 79) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2047,Z6082,Z2047,Z2047⟩,⟨(R Z2857 u120 120),Z7131,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u14 Z653 14),Z4166,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1470,Z5265,Z1470,Z1470⟩,⟨Z2248,(R (R Z6446 u64 64) u128 128),Z2248,Z2248⟩,⟨(R Z3102 u123 123),Z7439,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨(R u91 Z954 91),(R Z4564 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u1 Z1663 1),Z5567,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2480 u64 64),Z6748,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3441,(R (R Z7696 u64 64) u128 128),Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33036 ok33036)
