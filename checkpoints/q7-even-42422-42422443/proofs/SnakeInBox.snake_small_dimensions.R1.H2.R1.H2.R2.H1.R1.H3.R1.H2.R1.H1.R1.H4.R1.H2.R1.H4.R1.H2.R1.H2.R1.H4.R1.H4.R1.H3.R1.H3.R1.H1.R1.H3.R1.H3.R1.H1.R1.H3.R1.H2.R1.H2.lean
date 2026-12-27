import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s43157 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326231) (lf 7969849224932702535736) (lf 90117)) (node (lf 15369281699) (lf 1035941172919189582) (lf 15369281699) (lf 15369281699)) (node (lf 11953940561512800755716) (lf 1135019264605519936) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 778321) (lf 140751447810128) (lf 778321) (lf 778321))) (node (node (lf 1384601) (lf 3457357) (lf 1153049062720471132) (lf 1384601)) (node (lf 33538393350181) (lf 139649520484396) (lf 33538393350181) (lf 33538393350181)) (node (lf 42336231399437) (lf 9372063008604333998182) (lf 42336231399437) (lf 42336231399437)) (node (lf 893003) (lf 8117243010447808053262) (lf 893003) (lf 893003))) (node (node (lf 5436219409) (lf 3506557) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688745) (lf 126459138850916) (lf 62125695688745) (lf 62125695688745)) (node (lf 5436465225) (lf 1022424877619511318) (lf 5436465225) (lf 5436465225)) (node (lf 13577312604388730732592) (lf 1153042460818767892) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10404368998033136959498) (lf 17046757502) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1126004373065261210) (lf 918828887084367916) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401673) (lf 140749300326448) (lf 5973401673) (lf 5973401673)) (node (lf 1139548160517701820) (lf 8191147092427720228900) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597573) (lf 3260711) (lf 8191291220809935880252) (lf 1597573)) (node (lf 127005338427555) (lf 1117010364392734806) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768159698950) (lf 1117018059967332416) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930162274341) (lf 140754334580840) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 11476787339) (lf 3473755) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 117660227125306) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 1022431474018287628) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859787) (lf 7010555459613533536270) (lf 1859787) (lf 1859787))) (node (node (lf 10403094675) (lf 11543830572) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 774706001621647390) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107586627) (lf 1022425977399590938) (lf 6107586627) (lf 6107586627)) (node (lf 16779067602) (lf 6936768487716607623190) (lf 16779067602) (lf 16779067602))) (node (node (lf 2080563215) (lf 94566925991980) (lf 2080563215) (lf 2080563215)) (node (lf 35738356244527) (lf 1144008871808729132) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909840411) (lf 855787289937690684) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881521099197104318) (lf 8560226090190170095654) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1220741) (lf 3227961) (lf 8191327250706466537534) (lf 1220741)) (node (lf 11879653543) (lf 1117019159478976517) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 9150611993433217990732) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777063) (lf 7969786150348663422988) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046280383705464964) (lf 3424615) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994343) (lf 16912449600) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 1022424877082640398) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315497005) (lf 8117504219226196017166) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256777027746147745798) (lf 13825531982) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819161239) (lf 1116979577060065310) (lf 12819161239) (lf 12819161239)) (node (lf 14832672917) (lf 1022435873675477028) (lf 14832672917) (lf 14832672917)) (node (lf 13872496543862660726840) (lf 1153030366324899862) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 122606218076303) (lf 1035923580867362862) (lf 122606218076303) (lf 122606218076303)) (node (lf 140200551866543) (lf 927837188266770478) (lf 140200551866543) (lf 140200551866543)) (node (lf 6376087631) (lf 140752723607612) (lf 6376087631) (lf 6376087631)) (node (lf 3514795) (lf 7674701315354766327856) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335889) (lf 3408193) (lf 8117540284307098763344) (lf 335889)) (node (lf 3154468875) (lf 10604118046) (lf 3154468875) (lf 3154468875)) (node (lf 1663051) (lf 9150611998930776129622) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 1153035863212032012) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198828687) (lf 3359091) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458762415) (lf 136353267253326) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609573945487) (lf 1022424877485293588) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523735119) (lf 1153012774004375572) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825410069) (lf 15436144742) (lf 3825410069) (lf 3825410069)) (node (lf 16711622809) (lf 9298185920734395400222) (lf 16711622809) (lf 16711622809)) (node (lf 122610110882003) (lf 1022439172344627238) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089211) (lf 1153022670011826202) (lf 2089211) (lf 2089211))) (node (node (lf 532497) (lf 136347495432197) (lf 532497) (lf 532497)) (node (lf 4362543153) (lf 1144016568389730362) (lf 4362543153) (lf 4362543153)) (node (lf 69825364418591) (lf 140752723673156) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211535) (lf 8191291214212866113584) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286727) (lf 3178785) (lf 8191291218610912624696) (lf 286727)) (node (lf 15369347237) (lf 1117005966212005966) (lf 15369347237) (lf 15369347237)) (node (lf 13758963909) (lf 1144027563506122816) (lf 13758963909) (lf 13758963909)) (node (lf 1585318752055656528) (lf 1022438076188426328) (lf 1585318752055656528) (lf 1585318752055656528))) (node (node (lf 1138699) (lf 3440975) (lf 1138699) (lf 1138699)) (node (lf 33538124849165) (lf 113261375242286) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140365) (lf 1022398488668962828) (lf 51132727140365) (lf 51132727140365)) (node (lf 811051) (lf 6936669404126758780942) (lf 811051) (lf 811051))) (node (node (lf 11879456909) (lf 3408255) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605713) (lf 139653278580836) (lf 35737416605713) (lf 35737416605713)) (node (lf 7583965261) (lf 1022438071759241238) (lf 7583965261) (lf 7583965261)) (node (lf 958547) (lf 6936669408524805292054) (lf 958547) (lf 958547))) (node (node (lf 102815008776331) (lf 927828393717252126) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548349) (lf 94565516705836) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 846777891659677752) (lf 8120901657) (lf 8120901657)) (node (lf 14093884496544902529118) (lf 8191237164420267802660) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1204363) (lf 3457325) (lf 8560262131081817030716) (lf 1204363)) (node (lf 1384489) (lf 126452763508826) (lf 1384489) (lf 1384489)) (node (lf 127008023109831) (lf 1144040757645852736) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678058756990325784612) (lf 5682263784414951669772) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 12483166266) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629901) (lf 1044959917515800588) (lf 130306960629901) (lf 130306960629901)) (node (lf 1663147) (lf 1153018271159943182) (lf 1663147) (lf 1663147))) (node (node (lf 14161240211) (lf 12483354682) (lf 14161240211) (lf 14161240211)) (node (lf 3959840787) (lf 9371720695450234617886) (lf 3959840787) (lf 3959840787)) (node (lf 1728659) (lf 1022439171539320858) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 1153018271696814102) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375596047) (lf 1116987274514333740) (lf 6375596047) (lf 6375596047)) (node (lf 69823350956079) (lf 963865983540789294) (lf 69823350956079) (lf 69823350956079)) (node (lf 104576584816600607743361050) (lf 891816086956720188) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304291885304) (lf 7969822198936891752496) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 122887) (lf 3391803) (lf 1153042463637340222) (lf 122887)) (node (lf 12416524453) (lf 1135043454465704056) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 8486466157483194499150) (lf 7047159881) (lf 7047159881)) (node (lf 1044962122311188646) (lf 1153018271025725452) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 43433863667727) (lf 3391851) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770711055) (lf 13690945612) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104534031) (lf 1022438071222370318) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980484301) (lf 1153042460416114702) (lf 16980484301) (lf 16980484301))) (node (node (lf 14429659287) (lf 14362402902) (lf 14429659287) (lf 14429659287)) (node (lf 104465954029718) (lf 8486430102297896402974) (lf 104465954029718) (lf 104465954029718)) (node (lf 120960373522580) (lf 140752723410980) (lf 120960373522580) (lf 120960373522580)) (node (lf 141303956054201) (lf 1153035863883120662) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 122608365592727) (lf 102263507386426) (lf 122608365592727) (lf 122608365592727)) (node (lf 17114325151) (lf 9298122879135705120814) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 1022431477373730878) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 8560145030894435418160) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869320014184452) (lf 3195205) (lf 8191345275000580702288) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 95669054717996) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 1035953265466703962) (lf 6107553867) (lf 6107553867)) (node (lf 136904835915977) (lf 1153049057351761932) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7600842271574581174406) (lf 3375481) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131403384938639) (lf 125358687682646) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439662223) (lf 1022435872601735188) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040911055) (lf 7969786154746709934100) (lf 16040911055) (lf 16040911055))) (node (node (lf 5973155865) (lf 1106032) (lf 5973155865) (lf 5973155865)) (node (lf 34638710399019) (lf 1144001175227334686) (lf 34638710399019) (lf 34638710399019)) (node (lf 122610110881943) (lf 846773493613166640) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020088513050675347548) (lf 1153025968546758682) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2885984291) (lf 927853682350473292) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 7896134307331279798330) (lf 5033730115) (lf 5033730115)) (node (lf 140202699579551) (lf 1022438074980466758) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326223) (lf 8191327243009885143088) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548875) (lf 3178789) (lf 1153043562746331192) (lf 548875)) (node (lf 88859811084653856798556166) (lf 117656670388310) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 1144031961552699456) (lf 47834058006599) (lf 47834058006599)) (node (lf 811075) (lf 1022439175968505948) (lf 811075) (lf 811075))) (node (node (lf 1812062219) (lf 3424599) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 126455514972206) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 1022408384273760268) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941731) (lf 8559982882616152113166) (lf 1941731) (lf 1941731))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 91880723694654925561987088) (lf 139653412798566) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912791199944) (lf 140754333909014) (lf 114912791199944) (lf 114912791199944)) (node (lf 974899) (lf 8117261029244364079126) (lf 974899) (lf 974899))) (node (node (lf 102265185853578) (lf 1026907585385365534) (lf 102265185853578) (lf 102265185853578)) (node (lf 68723839311917) (lf 918828889500385324) (lf 68723839311917) (lf 68723839311917)) (node (lf 14564384921) (lf 1022425979412856888) (lf 14564384921) (lf 14564384921)) (node (lf 115457101795695841518534718) (lf 8191345250811324891172) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3457327) (lf 1153043563014766652) (lf 1597587)) (node (lf 7046766631) (lf 139647037456474) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489772093574) (lf 1144050653250650176) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8707908163813707907236) (lf 1153003977374351372) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 13690830912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 1022399588314824718) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389533805) (lf 8191201123528620867598) (lf 8389533805) (lf 8389533805))) (node (node (lf 151734014066692) (lf 1105984) (lf 151734014066692) (lf 151734014066692)) (node (lf 12684927125) (lf 783713204097630238) (lf 12684927125) (lf 12684927125)) (node (lf 14564352197) (lf 1022408385884373028) (lf 14564352197) (lf 14564352197)) (node (lf 8523800663) (lf 1153022669743390742) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636696870927) (lf 95666571837486) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705567) (lf 1135002771931004974) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369947) (lf 972880880249536572) (lf 8389369947) (lf 8389369947)) (node (lf 17249042680) (lf 7010609521500759752752) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 1171591) (lf 3522875) (lf 1153035866970128452) (lf 1171591)) (node (lf 15637881001) (lf 102265185058846) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 1144027563506221134) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755045) (lf 8191201122429109239820) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81605370723245044590043142) (lf 3285391) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 91277957943850287122137102) (lf 136353133035596) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465358) (lf 140754333843470) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 6789077440436839301140) (lf 1957999) (lf 1957999))) (node (node (lf 14429708439) (lf 1106010) (lf 14429708439) (lf 14429708439)) (node (lf 66524816023577) (lf 8412679154799943008286) (lf 66524816023577) (lf 66524816023577)) (node (lf 52232775721031) (lf 846767996055027750) (lf 52232775721031) (lf 52232775721031)) (node (lf 140754200232120) (lf 1153049058022850582) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 999903581552459926) (lf 117656670355520) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356260913) (lf 9371981913024715604014) (lf 35738356260913) (lf 35738356260913)) (node (lf 8523603999) (lf 140752723623998) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 8560172052492199690288) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646727) (lf 3342661) (lf 1153043564356943952) (lf 1646727)) (node (lf 12550791339) (lf 113261241024556) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 1035953266137808996) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129425608) (lf 1153002877996924942) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 139279) (lf 3473785) (lf 139279) (lf 139279)) (node (lf 8781442908838841073806) (lf 138552827412566) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8191291231262545068174) (lf 140752723279892) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 7969822183543728963604) (lf 16040714415) (lf 16040714415))) (node (node (lf 12416393365) (lf 16644104312) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665754) (lf 7895990184446622285868) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 118211661586583) (lf 1022424879364341808) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852565098911132447113276) (lf 1153035864151556122) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11476967587) (lf 1035940073407561804) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 102262098313274) (lf 13624729795) (lf 13624729795)) (node (lf 139652943757470) (lf 972891875365814352) (lf 139652943757470) (lf 139652943757470)) (node (lf 3277077) (lf 8560280138883256778800) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 1153029269363392572) (lf 77978150488493595035746308)) (node (lf 96218610196643) (lf 1035945570965700694) (lf 96218610196643) (lf 96218610196643)) (node (lf 56630687948871) (lf 138546787336256) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859779) (lf 1044959923018727518) (lf 1859779) (lf 1859779))) (node (node (lf 10403029131) (lf 3342681) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292621) (lf 139649654702126) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 1022420478901846028) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958115) (lf 7305658328797149446158) (lf 1958115) (lf 1958115))) (node (node (lf 3422740499) (lf 10603446279) (lf 3422740499) (lf 3422740499)) (node (lf 97318524526737) (lf 138555109113976) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912791167120) (lf 1022418280818081818) (lf 114912791167120) (lf 114912791167120)) (node (lf 111830139851395718072385586) (lf 8191093041535610290198) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080595991) (lf 1144001175697211422) (lf 2080595991) (lf 2080595991)) (node (lf 139100906021037) (lf 1026915280557473836) (lf 139100906021037) (lf 139100906021037)) (node (lf 1117012018962432152) (lf 1022439173552586808) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 140203773386943) (lf 1153022670817132582) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 172037) (lf 3260721) (lf 8191291221909447508030) (lf 172037)) (node (lf 3825606697) (lf 1117018059967332357) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 963882476483821644) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 6789194529629104635916) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552835723) (lf 3424613) (lf 112711552835723) (lf 112711552835723)) (node (lf 1433647) (lf 15301640256) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 1022413881966198798) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315693645) (lf 1153025967741452302) (lf 7315693645) (lf 7315693645))) (node (node (lf 1253525) (lf 13691314252) (lf 1253525) (lf 1253525)) (node (lf 12617810068) (lf 7896044219945569435678) (lf 12617810068) (lf 12617810068)) (node (lf 14161584277) (lf 1022421580024102948) (lf 14161584277) (lf 14161584277)) (node (lf 66527500640313) (lf 8117423158830949711894) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 87421577519247) (lf 963865983540641799) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 918829989012013102) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 1022439173821022268) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 8117414165925346115632) (lf 3260675) (lf 3260675)))) (node (node (node (lf 57349) (lf 3162431) (lf 1153035867104346182) (lf 57349)) (node (lf 3959791659) (lf 117658348077086) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 9371981930616901648462) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642341) (lf 8191237151226128269324) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113810124972175) (lf 3457393) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015240155303) (lf 13825163342) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609573945543) (lf 1022408384810631188) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584210991) (lf 1153006176934510612) (lf 7584210991) (lf 7584210991))) (node (node (lf 204823) (lf 15301927012) (lf 204823) (lf 204823)) (node (lf 11511308769138242289688) (lf 1134993975838195742) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 52232641372183) (lf 1022425978204897318) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040507) (lf 7969786158045244817434) (lf 1040507) (lf 1040507))) (node (node (lf 253977) (lf 126452763508800) (lf 253977) (lf 253977)) (node (lf 4362592305) (lf 963872580610555962) (lf 4362592305) (lf 4362592305)) (node (lf 52232909873183) (lf 1022435875822960708) (lf 52232909873183) (lf 52232909873183)) (node (lf 3260685) (lf 8191246178216592326704) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646725) (lf 3293511) (lf 1153042465382170712) (lf 1646725)) (node (lf 1417261) (lf 126455380754476) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 9298276031209849946212) (lf 13893197963) (lf 13893197963)) (node (lf 1117020816129196200) (lf 6789077437138304417806) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3288473613) (lf 3391869) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 917594) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 1022408384944848918) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992432) (lf 1153029266679037972) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50031738740763) (lf 16912539772) (lf 50031738740763) (lf 50031738740763)) (node (lf 105016045559963) (lf 9297942734051098345516) (lf 105016045559963) (lf 105016045559963)) (node (lf 972895731106496662) (lf 999895880944042032) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139104127525053) (lf 1153043560733065242) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88255274378863047984037892) (lf 963883578881130574) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 1026932871938015296) (lf 1613893) (lf 1613893)) (node (lf 6376104025) (lf 1022438075651555408) (lf 6376104025) (lf 6376104025)) (node (lf 3211543) (lf 7674692312553558081592) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 155653) (lf 3162395) (lf 8560145035292481929272) (lf 155653)) (node (lf 11611218085) (lf 1035941170838618119) (lf 11611218085) (lf 11611218085)) (node (lf 13758931139) (lf 963883575726948416) (lf 13758931139) (lf 13758931139)) (node (lf 761945) (lf 140752723771472) (lf 761945) (lf 761945))) (node (node (lf 1646745) (lf 3490125) (lf 1153049062854688862) (lf 1646745)) (node (lf 26941055082509) (lf 102266258800686) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458688525) (lf 138001326563388) (lf 51132458688525) (lf 51132458688525)) (node (lf 892971) (lf 8191029986742780477454) (lf 892971) (lf 892971))) (node (node (lf 9731956877) (lf 3539325) (lf 9731956877) (lf 9731956877)) (node (lf 35737416622097) (lf 15301738596) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843434569) (lf 1022425977131155478) (lf 62127843434569) (lf 62127843434569)) (node (lf 974965) (lf 1153043560330412052) (lf 974965) (lf 974965))) (node (node (lf 10404369013426501148690) (lf 783713205506916382) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9224227824150619963546) (lf 927836086473326636) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901719) (lf 140752723509296) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 1153018272636338212) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1138823) (lf 3309863) (lf 1153035866433257532) (lf 1138823)) (node (lf 15503515811) (lf 1135024762768031830) (lf 15503515811) (lf 15503515811)) (node (lf 118211393151171) (lf 1144039658134208576) (lf 118211393151171) (lf 118211393151171)) (node (lf 64328208785445) (lf 6493893502061884063756) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 13624270987) (lf 3490139) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 12482986042) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 1022435872064864268) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 7674638246268285353998) (lf 1859755) (lf 1859755))) (node (node (lf 14161191059) (lf 11678031918) (lf 14161191059) (lf 14161191059)) (node (lf 97318457376912) (lf 7895981169550786134046) (lf 97318457376912) (lf 97318457376912)) (node (lf 6107586579) (lf 1022431474957811738) (lf 6107586579) (lf 6107586579)) (node (lf 8389599349) (lf 7010555464011580047382) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228112407) (lf 918828890909671468) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244511) (lf 837765195719196718) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608357357961290) (lf 1022421581634715708) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1148555359906676926) (lf 1153035864956862502) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1351813) (lf 3277113) (lf 8560262132181328658494) (lf 1351813)) (node (lf 12416524455) (lf 1117019160351539302) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 1035940071998275660) (lf 7047028805) (lf 7047028805)) (node (lf 128108608413863) (lf 8117360102938608271372) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918828891447050372) (lf 3457383) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189316623) (lf 17046683712) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784527) (lf 1022425976594284558) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484325) (lf 1153035863346249742) (lf 16980484325) (lf 16980484325))) (node (node (lf 10256777031044749778950) (lf 14362001413) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12752191654) (lf 1134993975837982750) (lf 12752191654) (lf 12752191654)) (node (lf 120960776290500) (lf 1022438072698765348) (lf 120960776290500) (lf 120960776290500)) (node (lf 13872496542763149099064) (lf 8117504223624242528278) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 122608365592731) (lf 95666438012974) (lf 122608365592731) (lf 122608365592731)) (node (lf 140200551866527) (lf 9371873826633658515502) (lf 140200551866527) (lf 140200551866527)) (node (lf 8523604059) (lf 140750105829436) (lf 8523604059) (lf 8523604059)) (node (lf 3547567) (lf 7969849220534656024624) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598033) (lf 3522881) (lf 8191327260602071187536) (lf 598033)) (node (lf 3959775267) (lf 136350046027806) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 9371981935014948159574) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642281) (lf 1153040261258608652) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 6420178585566483398790) (lf 3424627) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221903) (lf 138552290541646) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967695) (lf 1130511268542185492) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735087) (lf 6789194534027151147028) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972893717) (lf 917509) (lf 5972893717) (lf 5972893717)) (node (lf 16711622825) (lf 9150620975343705309214) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748167) (lf 1044959919260631078) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056379) (lf 1153024869035114522) (lf 2056379) (lf 2056379))) (node (node (lf 1297071879068254224) (lf 136348368306240) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 11806208975238779568176) (lf 7600977394952135344186) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 69825364353055) (lf 140754334285892) (lf 69825364353055) (lf 69825364353055)) (node (lf 3244303) (lf 8560226095687728234544) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548871) (lf 3211553) (lf 1153035866164822072) (lf 548871)) (node (lf 8412490009117514285188) (lf 1135020364721520718) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369609413) (lf 117653784674368) (lf 15369609413) (lf 15369609413)) (node (lf 1859683) (lf 1022439175700070488) (lf 1859683) (lf 1859683))) (node (node (lf 1006739467) (lf 3457359) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723149) (lf 117659421818926) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132458639373) (lf 1022399588180606988) (lf 51132458639373) (lf 51132458639373)) (node (lf 614443) (lf 7010456380421731205134) (lf 614443) (lf 614443))) (node (node (lf 14026940557) (lf 3441023) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446957) (lf 15435956326) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583965257) (lf 1022439171270885398) (lf 7583965257) (lf 7583965257)) (node (lf 958515) (lf 7010456384819777716246) (lf 958515) (lf 958515))) (node (node (lf 837756402512576650) (lf 963857190736281630) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738222026797) (lf 1116987273641459756) (lf 35738222026797) (lf 35738222026797)) (node (lf 12691900403601495359512) (lf 1022420481854636088) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544902529086) (lf 8117504231320823922724) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335435) (lf 3522861) (lf 1153040264479834172) (lf 1335435)) (node (lf 2751782949) (lf 8926396506) (lf 2751782949) (lf 2751782949)) (node (lf 7896134315035445444742) (lf 138546787516480) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108474179749) (lf 6051198665889813790732) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 130304812884109) (lf 136351925076026) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132676) (lf 140752723214348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023323630321834) (lf 7674674275065304383502) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 945840594210685075) (lf 524293) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12685090981) (lf 783713200876404766) (lf 12685090981) (lf 12685090981)) (node (lf 14430134467) (lf 1044959918455324698) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 7674674279463350894614) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375858207) (lf 1135001673023848492) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956063) (lf 95663551938606) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825607806998102042) (lf 1022425979681292348) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304291885304) (lf 8117396151526836600880) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 188423) (lf 3440955) (lf 1153043563148984382) (lf 188423)) (node (lf 15637749925) (lf 1144050653250650119) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 963883577471844430) (lf 13490512069) (lf 13490512069)) (node (lf 1071983720075411622) (lf 7010591487311040937996) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81604190059559036492267526) (lf 3441003) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61027123585039) (lf 125358016593996) (lf 61027123585039) (lf 61027123585039)) (node (lf 52232104501263) (lf 1022439170734014478) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484269) (lf 1153043559927758862) (lf 16980484269) (lf 16980484269))) (node (node (lf 10671546515) (lf 737285) (lf 10671546515) (lf 10671546515)) (node (lf 12752044182) (lf 927828392173748254) (lf 12752044182) (lf 12752044182)) (node (lf 120960776175764) (lf 140754334023716) (lf 120960776175764) (lf 120960776175764)) (node (lf 136904835801273) (lf 1153042460952985622) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 122608365592719) (lf 1026922978548154426) (lf 122608365592719) (lf 122608365592719)) (node (lf 140200551768223) (lf 9371909855430677545006) (lf 140200551768223) (lf 140200551768223)) (node (lf 6376054815) (lf 1022435875420307518) (lf 6376054815) (lf 6376054815)) (node (lf 3227913) (lf 1153025970023153712) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187975) (lf 3227973) (lf 8560280156475442823248) (lf 1187975)) (node (lf 12550774955) (lf 102266124582956) (lf 12550774955) (lf 12550774955)) (node (lf 5302214667) (lf 126451354222682) (lf 5302214667) (lf 5302214667)) (node (lf 136904835915945) (lf 5534689832924518449166) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7600842271574514024582) (lf 3408249) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458745999) (lf 126458199326806) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532684431) (lf 1022438071625023508) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 1153018271562596372) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893333) (lf 16643981317) (lf 10268893333) (lf 10268893333)) (node (lf 34638710399003) (lf 9372062969021915398174) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311441649815) (lf 1022420481317765168) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675347516) (lf 1153030366593335322) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2886000675) (lf 963882479369502796) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 927843785336537146) (lf 5033746499) (lf 5033746499)) (node (lf 140202699514015) (lf 1022439174492110918) (lf 140202699514015) (lf 140202699514015)) (node (lf 3178773) (lf 8560262124484747264048) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 7674701321951836094524) (lf 286739)) (node (lf 10847144904496058220550) (lf 117656804606038) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630151028807) (lf 125351037190208) (lf 56630151028807) (lf 56630151028807)) (node (lf 811043) (lf 1044959922884509788) (lf 811043) (lf 811043))) (node (node (lf 2885902347) (lf 3473751) (lf 2885902347) (lf 2885902347)) (node (lf 90673421238057828838834188) (lf 11677859886) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301387) (lf 1022413881831981068) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056429) (lf 1153006176531857422) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 1105925) (lf 1543675923) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 16643981424) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 941365585509941392) (lf 1022407285701640218) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 811091) (lf 8191048005539336503318) (lf 811091) (lf 811091))) (node (node (lf 102264984453258) (lf 86870344990750) (lf 102264984453258) (lf 102264984453258)) (node (lf 1423205656265465900) (lf 963864884297777196) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 136903762043033) (lf 1022431476971077688) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304358887647) (lf 1153049058962374692) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597603) (lf 3522863) (lf 1153049060572987452) (lf 1597603)) (node (lf 3288670245) (lf 1035953267547095140) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489704943750) (lf 1144052852273938496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1044961022799544484) (lf 1153006176397639692) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 9887797121270329483268) (lf 3514795) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709976289488486540) (lf 13825065024) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 1022401787338113038) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 1153024868229808142) (lf 7584194637) (lf 7584194637))) (node (node (lf 151734215417860) (lf 13690830853) (lf 151734215417860) (lf 151734215417860)) (node (lf 12617973924) (lf 9371729702649489375262) (lf 12617973924) (lf 12617973924)) (node (lf 14564352149) (lf 1022413883442593828) (lf 14564352149) (lf 14564352149)) (node (lf 7986798679) (lf 8191201127926667378710) (lf 7986798679) (lf 7986798679))) (node (node (lf 52231030431771) (lf 918829990421299246) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216607263) (lf 1144009971319963694) (lf 69823216607263) (lf 69823216607263)) (node (lf 68725718605901) (lf 1022435875286089788) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162371) (lf 7231970450385677025328) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1237127) (lf 3195197) (lf 1153042464039993412) (lf 1237127)) (node (lf 1400875) (lf 10603724830) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 9150611994532729618510) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498665) (lf 1153024868095590412) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 96216999387275) (lf 3375473) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524510375) (lf 138552156323916) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644899552838074382) (lf 1022399588717477908) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211047) (lf 6936651393026784149524) (lf 7584211047) (lf 7584211047))) (node (node (lf 7895918115861830975622) (lf 15301640197) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1405158271937216536) (lf 963857189192777758) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 52232775720983) (lf 1022420480646676518) (lf 52232775720983) (lf 52232775720983)) (node (lf 136904768684216) (lf 6789194537325686030362) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 999903581552459918) (lf 8926216256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592317) (lf 1135002771931398190) (lf 4362592317) (lf 4362592317)) (node (lf 52232909938767) (lf 140754334236734) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178765) (lf 1153029268558086192) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187973) (lf 3162439) (lf 1153049061915164752) (lf 1187973)) (node (lf 11745452171) (lf 117659287601196) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 9150621013826612281444) (lf 13758980291) (lf 13758980291)) (node (lf 1117020816129425576) (lf 5682272792713718054926) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3288473615) (lf 3187075) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 139652339056726) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781587041621250719886) (lf 140754333892628) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1144045712428351662) (lf 8117396136133673811988) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14563877013) (lf 16912449541) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550600218) (lf 783720899202629676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122609976533143) (lf 1022431476434206768) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224653533) (lf 8191327230915257237530) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1017906985415508131) (lf 112159112429644) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14161600707) (lf 8486529196882861523002) (lf 14161600707) (lf 14161600707)) (node (lf 139652943691934) (lf 1022435876628267088) (lf 139652943691934) (lf 139652943691934)) (node (lf 3293461) (lf 1153042462697816112) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1153030368875036732) (lf 1138821)) (node (lf 11745435815) (lf 1035945571099918422) (lf 11745435815) (lf 11745435815)) (node (lf 98530627489893313900199942) (lf 139646433181760) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859747) (lf 140752723886174) (lf 1859747) (lf 1859747))) (node (node (lf 11476770955) (lf 3359067) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059301) (lf 12482773050) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301381) (lf 1022421578413490188) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056431) (lf 8191102044336818536462) (lf 2056431) (lf 2056431))) (node (node (lf 3422773267) (lf 10604306462) (lf 3422773267) (lf 3422773267)) (node (lf 797232803100295312) (lf 139654620758136) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912656949392) (lf 846761398985261082) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056419) (lf 1153011674626949142) (lf 2056419) (lf 2056419))) (node (node (lf 2080595983) (lf 1144001175831429150) (lf 2080595983) (lf 2080595983)) (node (lf 16980091053) (lf 1035922479812231212) (lf 16980091053) (lf 16980091053)) (node (lf 52233044189211) (lf 1044959920468590648) (lf 52233044189211) (lf 52233044189211)) (node (lf 1153061709118554334) (lf 1153024869840420902) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 303109) (lf 3309873) (lf 8560226103384309628990) (lf 303109)) (node (lf 7046832169) (lf 1117018060839911524) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 1144026463994593356) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798918) (lf 7010555458514021908492) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552868493) (lf 3457381) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189349415) (lf 15435874368) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232238784587) (lf 1022418280012775438) (lf 52232238784587) (lf 52232238784587)) (node (lf 7315693613) (lf 1153029266276384782) (lf 7315693613) (lf 7315693613))) (node (node (lf 1237015) (lf 13825064965) (lf 1237015) (lf 1237015)) (node (lf 12819308711) (lf 837756398149779486) (lf 12819308711) (lf 12819308711)) (node (lf 14832836805) (lf 1022424878559035428) (lf 14832836805) (lf 14832836805)) (node (lf 13872496543863466164312) (lf 8191210135125922136086) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014032031895) (lf 95666437832750) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819325087) (lf 7896134300734210031662) (lf 12819325087) (lf 12819325087)) (node (lf 16913244364) (lf 1044938474623098940) (lf 16913244364) (lf 16913244364)) (node (lf 3293443) (lf 8191201142220318539824) (lf 3293443) (lf 3293443)))) (node (node (node (lf 139271) (lf 3309887) (lf 1153042464174211142) (lf 139271)) (node (lf 3020251147) (lf 10603937822) (lf 3020251147) (lf 3020251147)) (node (lf 15638077641) (lf 117655261102166) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227529) (lf 1153029266142167052) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 96217938911371) (lf 3482023) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524477583) (lf 125358150811726) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967751) (lf 1022413882368851988) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735143) (lf 7231862348601457147924) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410071) (lf 15435874309) (lf 3825410071) (lf 3825410071)) (node (lf 11511308769138242289688) (lf 1144001175227154462) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 103367511432038939215151174) (lf 1022431475763118118) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007707) (lf 8191147086930162090010) (lf 1007707) (lf 1007707))) (node (node (lf 4362330129) (lf 126452897726528) (lf 4362330129) (lf 4362330129)) (node (lf 35738222010417) (lf 102260621705274) (lf 35738222010417) (lf 35738222010417)) (node (lf 69825364451359) (lf 1022438074846249028) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293453) (lf 1153030368069730352) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1253521) (lf 3342663) (lf 1153043564893814872) (lf 1253521)) (node (lf 26941055131661) (lf 11543642156) (lf 26941055131661) (lf 26941055131661)) (node (lf 927853687049044106) (lf 9372063007504822370404) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1117020815994978472) (lf 6936651389728249266190) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 5435957261) (lf 3416479) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622125) (lf 16643981402) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 1022418280549646358) (lf 1712209) (lf 1712209)) (node (lf 111225344864161882050265136) (lf 1153030366190682132) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 50031738707987) (lf 17046683653) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399583387) (lf 9371729710346070769708) (lf 103916399583387) (lf 103916399583387)) (node (lf 999917878962077846) (lf 1022439173015715888) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1153060609606910172) (lf 1153049058291286042) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10773348921001831055364) (lf 113258623877198) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 11953832472922519257092) (lf 1035940071326974016) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 778333) (lf 990906275485941840) (lf 778333) (lf 778333)) (node (lf 3227927) (lf 7969840217733447778360) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 90119) (lf 3244315) (lf 1153025970560024632) (lf 90119)) (node (lf 125905692598437) (lf 113258624057422) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840311491) (lf 1035941170838618176) (lf 125907840311491) (lf 125907840311491)) (node (lf 761937) (lf 140751448006736) (lf 761937) (lf 761937))) (node (node (lf 1646761) (lf 3359055) (lf 1646761) (lf 1646761)) (node (lf 33538393350157) (lf 11677466670) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132727140421) (lf 127558583541864) (lf 51132727140421) (lf 51132727140421)) (node (lf 909387) (lf 1153003977508569102) (lf 909387) (lf 909387))) (node (node (lf 11879456911) (lf 3359103) (lf 11879456911) (lf 11879456911)) (node (lf 62126769446959) (lf 136354743648356) (lf 62126769446959) (lf 62126769446959)) (node (lf 7583965263) (lf 1022431474689376278) (lf 7583965263) (lf 7583965263)) (node (lf 1007733) (lf 1153049057888632852) (lf 1007733) (lf 1007733))) (node (node (lf 10404369013426501148682) (lf 86870344597534) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1126003273486385306) (lf 963864884029161516) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 5973401625) (lf 140749300523056) (lf 5973401625) (lf 5973401625)) (node (lf 69826975096895) (lf 8191201135623248773156) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1204359) (lf 3375405) (lf 8117540273311982485564) (lf 1204359)) (node (lf 15503581351) (lf 1144031962157006934) (lf 15503581351) (lf 15503581351)) (node (lf 127007486173379) (lf 126451354222656) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280644) (lf 7674485122781442850828) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476885643) (lf 3539291) (lf 11476885643) (lf 11476885643)) (node (lf 130304812916909) (lf 125356808634426) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793800333) (lf 1022438071088152588) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056395) (lf 8191147080333092323342) (lf 2056395) (lf 2056395))) (node (node (lf 10403111059) (lf 11678048302) (lf 10403111059) (lf 10403111059)) (node (lf 97318323159184) (lf 774706003366477854) (lf 97318323159184) (lf 97318323159184)) (node (lf 1761491) (lf 1022435873004388378) (lf 1761491) (lf 1761491)) (node (lf 8121131109) (lf 7674638250666331865110) (lf 8121131109) (lf 8121131109))) (node (node (lf 6375596055) (lf 1026915281966759980) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956091) (lf 918829986595995694) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608357357961242) (lf 882808887701962812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304359002361) (lf 1153043561538371622) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1613957) (lf 3309881) (lf 1153040264614051902) (lf 1613957)) (node (lf 15637749927) (lf 1135033558861054054) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 9150621000632472748108) (lf 5973352521) (lf 5973352521)) (node (lf 1071984270166999238) (lf 8191147079233580695564) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 918828891648401540) (lf 3211625) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637904994319) (lf 113263388508236) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232104534087) (lf 1022431474152505358) (lf 52232104534087) (lf 52232104534087)) (node (lf 15906676941) (lf 8117540248023215046670) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256777031044682629126) (lf 14362386518) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12752191638) (lf 918821192918990878) (lf 12752191638) (lf 12752191638)) (node (lf 120960776290452) (lf 1022439172210409508) (lf 120960776290452) (lf 120960776290452)) (node (lf 141303956185305) (lf 8191291199919214952470) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 105014031999119) (lf 1116988374025961518) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 963865983809404974) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 140754334220348) (lf 6376087583) (lf 6376087583)) (node (lf 3383707) (lf 8117423173124600873008) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598041) (lf 3547567) (lf 8560262142076933308496) (lf 598041)) (node (lf 3959775243) (lf 138549069316126) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 1144031961552912470) (lf 6107537483) (lf 6107537483)) (node (lf 108807751456828358694338600) (lf 1153042460281896972) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7600770206283894702214) (lf 3473779) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 96218744414351) (lf 139651802185806) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 1022425976996937748) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 7010555462912068419604) (lf 7449731119) (lf 7449731119))) (node (node (lf 466969) (lf 1089648) (lf 466969) (lf 466969)) (node (lf 1531963) (lf 9371981904228622581790) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 140752723427366) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 7969849208440028119066) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 136347495432199) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 918836584605384762) (lf 1597507) (lf 1597507)) (node (lf 140202699579599) (lf 1022431477910601798) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260687) (lf 1153035865627951152) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 155659) (lf 3244321) (lf 8191327247407931654200) (lf 155659)) (node (lf 1368103) (lf 1144027563976278094) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 117655261069376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827491) (lf 1044959922616074328) (lf 827491) (lf 827491))) (node (node (lf 1812045835) (lf 3490127) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 11677679662) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947140) (lf 1022401787203895308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133264657432618) (lf 8117261024846317568014) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14027202705) (lf 3473791) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446953) (lf 136354877866086) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858317001) (lf 1044959918186889238) (lf 114912858317001) (lf 114912858317001)) (node (lf 974947) (lf 7674539171474529533974) (lf 974947) (lf 974947))) (node (node (lf 86871821664394) (lf 86870344810526) (lf 86871821664394) (lf 86871821664394)) (node (lf 68723839311931) (lf 1135001672419377196) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564384969) (lf 1022421581366280248) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902398014) (lf 1153035864822644772) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597579) (lf 3359023) (lf 8191345264005464424508) (lf 1597579)) (node (lf 3288670247) (lf 136348368306266) (lf 3288670247) (lf 3288670247)) (node (lf 8486430125394151096454) (lf 139646433361984) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1062977070778040516) (lf 7231790286609372577804) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 9887652990688889487364) (lf 3408225) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 138550948364346) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 140754333827084) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 8191183109130111352846) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 1089600) (lf 1220629) (lf 1220629)) (node (lf 12685090965) (lf 7600842271570151194654) (lf 12685090965) (lf 12685090965)) (node (lf 14430134419) (lf 140752723329050) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 8117396137233185439766) (lf 8121147479) (lf 8121147479))) (node (node (lf 17044242358287) (lf 837765197128482862) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638576082975) (lf 1026916379263500334) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810525) (lf 936852083230507068) (lf 1810525) (lf 1810525)) (node (lf 17249059068) (lf 8560118009296671146032) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 319495) (lf 3473723) (lf 1153049060707205182) (lf 319495)) (node (lf 12416589993) (lf 94568603549726) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 9371909873022863589454) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 7674674273965792755724) (lf 1908841) (lf 1908841))) (node (node (lf 81605370651179753903570950) (lf 3457387) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169894) (lf 126457528238156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028197523471) (lf 1044959917650018318) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906480301) (lf 1153049057485979662) (lf 15906480301) (lf 15906480301))) (node (node (lf 118208171532435) (lf 1089626) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 9371873817837565493278) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 1022413883576811558) (lf 1761367) (lf 1761367)) (node (lf 140754200363224) (lf 8560289131788860375062) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 855771350710796430) (lf 102263507779642) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1144019321196232862) (lf 95665028546606) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 8523604047) (lf 1022439173955239998) (lf 8523604047) (lf 8523604047)) (node (lf 3260681) (lf 7674728336952530599984) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253511) (lf 3260741) (lf 1153042464845299792) (lf 1253511)) (node (lf 11611234443) (lf 11543248940) (lf 11611234443) (lf 11611234443)) (node (lf 6107521091) (lf 139646433362010) (lf 6107521091) (lf 6107521091)) (node (lf 136904835899593) (lf 5682263785514463297550) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 14362214486) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131406606491791) (lf 1022439171136667668) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114718415) (lf 7010591491709087449108) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416393367) (lf 16644087928) (lf 12416393367) (lf 12416393367)) (node (lf 34638576115739) (lf 7527055302971760164908) (lf 34638576115739) (lf 34638576115739)) (node (lf 122609976631495) (lf 855780692867924016) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020088513050675216444) (lf 8117504225823265783834) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3422871587) (lf 112159112249420) (lf 3422871587) (lf 3422871587)) (node (lf 13356277955) (lf 963872580879171642) (lf 13356277955) (lf 13356277955)) (node (lf 139652943757518) (lf 1044959921408114758) (lf 139652943757518) (lf 139652943757518)) (node (lf 3195157) (lf 1153040263674527792) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548883) (lf 3227941) (lf 7969849227131725791292) (lf 548883)) (node (lf 10847144907794660253702) (lf 1026938371710943318) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 56630687899719) (lf 126450683035712) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876195) (lf 140752723869788) (lf 1876195) (lf 1876195))) (node (node (lf 5033385995) (lf 3490135) (lf 5033385995) (lf 5033385995)) (node (lf 97318390292645) (lf 136351119769646) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1022418279878557708) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 7010501416418004992014) (lf 1941707) (lf 1941707))) (node (node (lf 1812111379) (lf 10603446277) (lf 1812111379) (lf 1812111379)) (node (lf 91882494649641645491159056) (lf 16912449648) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 941365585509941392) (lf 1022408385213284378) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 811059) (lf 8559982887014198624278) (lf 811059) (lf 811059))) (node (node (lf 837756402512576650) (lf 1116979577932939294) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12685107373) (lf 963864885774172204) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 1022435875017654328) (lf 16711885001) (lf 16711885001)) (node (lf 141304358887615) (lf 8191147093527231856678) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 7969930293024530235454) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1035953267681312868) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 8412643151291691417676) (lf 1646665) (lf 1646665)) (node (lf 1062975421309026468) (lf 8191093036038052151308) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 95117487743115) (lf 3375461) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 14362001472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 1022407284896333838) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194605) (lf 8117423154432903200782) (lf 7584194605) (lf 7584194605))) (node (node (lf 10268876947) (lf 13691297868) (lf 10268876947) (lf 10268876947)) (node (lf 12617973908) (lf 837756396404949022) (lf 12617973908) (lf 12617973908)) (node (lf 14832787653) (lf 1022418281489170468) (lf 14832787653) (lf 14832787653)) (node (lf 2039929) (lf 1153024868766679062) (lf 2039929) (lf 2039929))) (node (node (lf 34636696838159) (lf 927837189676056622) (lf 34636696838159) (lf 34636696838159)) (node (lf 11732417495893935505438) (lf 7600977388355065577518) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8389369933) (lf 990895278759051324) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 7674692308155511570480) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1368199) (lf 3277117) (lf 1153043563551637572) (lf 1368199)) (node (lf 3154485291) (lf 112160789856286) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 1035941171509903438) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642343) (lf 8117423153333391573004) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 113809185431691) (lf 3408241) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015240155307) (lf 139651667968076) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609573945547) (lf 1022401787740766228) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523751535) (lf 1153003977911222292) (lf 8523751535) (lf 8523751535))) (node (node (lf 1253401) (lf 15301910628) (lf 1253401) (lf 1253401)) (node (lf 1405189058732695576) (lf 9371909846634584522782) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 48934106488855) (lf 1022421580158320678) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058409375531192) (lf 7010555466210603302938) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 999903581552427150) (lf 125353251864640) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738356228145) (lf 1144009971320356910) (lf 35738356228145) (lf 35738356228145)) (node (lf 69825364451415) (lf 1022425980218163268) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 7674737344151785357360) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253509) (lf 3211591) (lf 8191345279398627213400) (lf 1253509)) (node (lf 12550758563) (lf 11543461932) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 9298194966416557129828) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 6124994650483552600078) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957263) (lf 3219847) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 15301640282) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297806) (lf 1022401787874983958) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129454063665) (lf 1153022669609173012) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14564139161) (lf 16912523388) (lf 14564139161) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 8412499018511429255212) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 999917878962176198) (lf 1022435874480783408) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 141304224653501) (lf 1153042461221421082) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1351717) (lf 1117004866700378188) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 927853678659469376) (lf 14161633475) (lf 14161633475)) (node (lf 1144036915261587614) (lf 972891876976427088) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3326229) (lf 1153043562209460272) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 7969930291925018607676) (lf 1204357)) (node (lf 127005338443943) (lf 117656670568534) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217785703672605851654) (lf 1035953265466703936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 140754334498910) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3391835) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 112162668904506) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724033677) (lf 1022424876948422668) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 1153012773601722382) (lf 1958091) (lf 1958091))) (node (node (lf 5570256915) (lf 11543085061) (lf 5570256915) (lf 5570256915)) (node (lf 97318457409704) (lf 139654889193596) (lf 97318457409704) (lf 97318457409704)) (node (lf 1728595) (lf 1022421579353014298) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 7010510428015306260502) (lf 2056403) (lf 2056403))) (node (node (lf 4228112411) (lf 783720902088310828) (lf 4228112411) (lf 4228112411)) (node (lf 138551150198956) (lf 9150620983040286703660) (lf 138551150198956) (lf 138551150198956)) (node (lf 51133398278171) (lf 140752723574840) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153061709118554302) (lf 8191210143922015158310) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 565253) (lf 3178809) (lf 1153035866567475262) (lf 565253)) (node (lf 7046897705) (lf 1135032459349426276) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 8486529206778466173004) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798886) (lf 7231916387398939181068) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 774698310208405636) (lf 3359079) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994347) (lf 917568) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535523139599) (lf 846754801915494414) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389501005) (lf 1153030365788028942) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256524826167014998022) (lf 13825515598) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819308695) (lf 837756399626174494) (lf 12819308695) (lf 12819308695)) (node (lf 14832836757) (lf 1022425978070679588) (lf 14832836757) (lf 14832836757)) (node (lf 13872496543863466164280) (lf 1153025968278323222) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122606218076311) (lf 1026916381478387758) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325179) (lf 8412643134799017001006) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 1044959920737026108) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 8560136023695180660784) (lf 3326211) (lf 3326211)))) (node (node (node (lf 204807) (lf 3350935) (lf 1153043563685855302) (lf 204807)) (node (lf 3154468899) (lf 125354929586206) (lf 3154468899) (lf 3154468899)) (node (lf 15638143177) (lf 1135024762163773526) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227497) (lf 1153030365653811212) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 113810124955787) (lf 3506545) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403519221927) (lf 126457662455886) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858267791) (lf 1022418280415428628) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927759) (lf 8117306064141126238228) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972893719) (lf 15436128358) (lf 5972893719) (lf 5972893719)) (node (lf 2039993) (lf 8486529181489698734110) (lf 2039993) (lf 2039993)) (node (lf 103367511432038939215151126) (lf 1022435873809694758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007675) (lf 8560081968405024210970) (lf 1007675) (lf 1007675))) (node (node (lf 532511) (lf 8926396480) (lf 532511) (lf 532511)) (node (lf 4362575929) (lf 102262098100282) (lf 4362575929) (lf 4362575929)) (node (lf 69825364418639) (lf 1022439174357893188) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326221) (lf 7969930285327948841008) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1384593) (lf 3375437) (lf 8560289170271767347292) (lf 1384593)) (node (lf 24741897609229) (lf 136350985551916) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 1135033558256975974) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 7010438366023221690382) (lf 909421) (lf 909421))) (node (node (lf 401425) (lf 3441021) (lf 401425) (lf 401425)) (node (lf 62125695688749) (lf 16912449626) (lf 62125695688749) (lf 62125695688749)) (node (lf 5436465229) (lf 846759199962005526) (lf 5436465229) (lf 5436465229)) (node (lf 13577312605488510795824) (lf 8117504222524730900500) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50031738707979) (lf 17046741118) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911211163) (lf 7896044227642150830124) (lf 105015911211163) (lf 105015911211163)) (node (lf 999917328870719638) (lf 1044959919931719728) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153060609606910140) (lf 7231916400593078714404) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10773348923201055662084) (lf 113258758094926) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 97926681079912863791333380) (lf 112157702848576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376071249) (lf 1022439175163199568) (lf 6376071249) (lf 6376071249)) (node (lf 3277079) (lf 1153024871048380472) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155655) (lf 3277083) (lf 8117504242315940200504) (lf 155655)) (node (lf 15369314469) (lf 113258758275150) (lf 15369314469) (lf 15369314469)) (node (lf 15369543875) (lf 113257214492736) (lf 15369543875) (lf 15369543875)) (node (lf 729169) (lf 140754334384208) (lf 729169) (lf 729169))) (node (node (lf 7379454317793767374980) (lf 3408207) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 59926672416781) (lf 112161863598126) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 1022395190134030348) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 6493947546356924235790) (lf 909355) (lf 909355))) (node (node (lf 14026940559) (lf 3383707) (lf 14026940559) (lf 14026940559)) (node (lf 35737416605737) (lf 138553766936676) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843434513) (lf 1022435872735952918) (lf 62127843434513) (lf 62127843434513)) (node (lf 958563) (lf 6493947550754970746902) (lf 958563) (lf 958563))) (node (node (lf 102815008776339) (lf 927828393583034398) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126004372998013082) (lf 94564040310828) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8120901705) (lf 140754334122032) (lf 8120901705) (lf 8120901705)) (node (lf 69826438225983) (lf 1153024869706203172) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597575) (lf 3391789) (lf 8191327249606954909756) (lf 1597575)) (node (lf 8486285992611741450374) (lf 125353251864666) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044291) (lf 1117019159478976576) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280612) (lf 1152999579327774732) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624369291) (lf 3244381) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 126456320278586) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 1022439170599796748) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056363) (lf 8560081961807954444302) (lf 2056363) (lf 2056363))) (node (node (lf 14161207443) (lf 12483338298) (lf 14161207443) (lf 14161207443)) (node (lf 3959840803) (lf 9297933719155262193694) (lf 3959840803) (lf 3959840803)) (node (lf 1728707) (lf 1022438072027676698) (lf 1728707) (lf 1728707)) (node (lf 8389566565) (lf 8191147084731138834454) (lf 8389566565) (lf 8389566565))) (node (node (lf 4228112399) (lf 94566926385196) (lf 4228112399) (lf 4228112399)) (node (lf 35738356146207) (lf 927837185984954414) (lf 35738356146207) (lf 35738356146207)) (node (lf 104576584825608357357895706) (lf 1022424880169648188) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304291885304) (lf 7674674293757002055728) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1105927) (lf 3359035) (lf 8191345265104976052286) (lf 1105927)) (node (lf 11879653541) (lf 138547391594608) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 963883575995449422) (lf 7047094345) (lf 7047094345)) (node (lf 1071984270166999206) (lf 8560081960708442816524) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1171471) (lf 3359083) (lf 1171471) (lf 1171471)) (node (lf 34637770743823) (lf 117661435084876) (lf 34637770743823) (lf 34637770743823)) (node (lf 43435743043599) (lf 1022435872199081998) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906676909) (lf 1153040261392826382) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671562903) (lf 14362001415) (lf 10671562903) (lf 10671562903)) (node (lf 12349390998) (lf 927828390697353246) (lf 12349390998) (lf 12349390998)) (node (lf 118761350267028) (lf 1044959919126413348) (lf 118761350267028) (lf 118761350267028)) (node (lf 141303956185273) (lf 8560226081394077073430) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122606218043535) (lf 1116988373152940039) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 963865985285799982) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 1022424880303865918) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 8191210149419573297200) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598057) (lf 3178821) (lf 1153040265822011472) (lf 598057)) (node (lf 11745468587) (lf 139648580960286) (lf 11745468587) (lf 11745468587)) (node (lf 5302214723) (lf 9372081014206750490710) (lf 5302214723) (lf 5302214723)) (node (lf 136904835916005) (lf 1153043559793541132) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105872015) (lf 14362034262) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439694991) (lf 1022431474555158548) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718439) (lf 7674638249566820237332) (lf 17114718439) (lf 17114718439))) (node (node (lf 729113) (lf 917511) (lf 729113) (lf 729113)) (node (lf 34638710399027) (lf 1134993975838375966) (lf 34638710399027) (lf 34638710399027)) (node (lf 122610110881991) (lf 1022418282294476848) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727329366109) (lf 8191210137324945391642) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2617548835) (lf 139646903238720) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 918836586081779770) (lf 4765294659) (lf 4765294659)) (node (lf 122609976598687) (lf 1022435875957178438) (lf 122609976598687) (lf 122609976598687)) (node (lf 3293455) (lf 8117540266714912718896) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 286731) (lf 3277089) (lf 1153042463234687032) (lf 286731)) (node (lf 10846892702916925472774) (lf 1144027564110495822) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1630279) (lf 1135024762163740736) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 140752723837016) (lf 843875) (lf 843875))) (node (node (lf 2885787659) (lf 3359063) (lf 2885787659) (lf 2885787659)) (node (lf 90673421184014633310388236) (lf 125356003328046) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827885064449117683724) (lf 1022407284762116108) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958125) (lf 8191048001141289992206) (lf 1958125) (lf 1958125))) (node (node (lf 936845489248256140) (lf 3506559) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 62126769446929) (lf 138553901154406) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912858316945) (lf 140752723296278) (lf 114912858316945) (lf 114912858316945)) (node (lf 974931) (lf 7969687076654419230742) (lf 974931) (lf 974931))) (node (node (lf 102265185853586) (lf 86870479028254) (lf 102265185853586) (lf 102265185853586)) (node (lf 68723570860077) (lf 1144008871808335916) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711885015) (lf 1022424879901212728) (lf 16711885015) (lf 16711885015)) (node (lf 14093884496544365527102) (lf 1153040262869221412) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335443) (lf 3408175) (lf 1153042463503122492) (lf 1335443)) (node (lf 3825541159) (lf 139646903238746) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 1135043453861691456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1062977070778040484) (lf 1153002877862707212) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 9887797105876965343236) (lf 3473761) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709976289488486564) (lf 139650460008506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 1022398488803180558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194661) (lf 1153022669206519822) (lf 7584194661) (lf 7584194661))) (node (node (lf 1243006692703223812) (lf 524295) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416491669) (lf 7895990176750040891422) (lf 12416491669) (lf 12416491669)) (node (lf 14832836819) (lf 140754333941786) (lf 14832836819) (lf 14832836819)) (node (lf 8523800679) (lf 8191183113528157863958) (lf 8523800679) (lf 8523800679))) (node (node (lf 52228882915351) (lf 95666437619758) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823216705583) (lf 1116988373153087534) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241869901) (lf 1022431477239513148) (lf 6241869901) (lf 6241869901)) (node (lf 17249059064) (lf 1153022671488221232) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 581639) (lf 3506491) (lf 1153030369411907652) (lf 581639)) (node (lf 15637815465) (lf 95668115193886) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 113257214591054) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243941) (lf 1153022669072302092) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81605370723237347941498886) (lf 3506539) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 13691125836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 140752723230734) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413527748780) (lf 5682272796012252938260) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14429642899) (lf 737287) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023593) (lf 963857187716382750) (lf 66524816023593) (lf 66524816023593)) (node (lf 48934106587207) (lf 1022418281623388198) (lf 48934106587207) (lf 48934106587207)) (node (lf 140754200363192) (lf 1153043560464629782) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 999886538786652302) (lf 1116994971095728186) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356260921) (lf 8486529190285791756334) (lf 35738356260921) (lf 35738356260921)) (node (lf 6375989279) (lf 1044959920871243838) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 8117450194722365145136) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384583) (lf 3293509) (lf 8560289163674697580624) (lf 1384583)) (node (lf 11745452195) (lf 112161729380396) (lf 11745452195) (lf 11745452195)) (node (lf 6107521035) (lf 1144052852273938522) (lf 6107521035) (lf 6107521035)) (node (lf 136904835899561) (lf 6936642382528994508814) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1140973581) (lf 3449251) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 136353804124246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297862) (lf 1044959918052671508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718383) (lf 7674674278363839266836) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563877015) (lf 16643981319) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 7600842279266732589100) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122609976631447) (lf 1022421580829409328) (lf 122609976631447) (lf 122609976631447)) (node (lf 14020088513050138345532) (lf 8191291202118238208026) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11208532131) (lf 1026932874152804428) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 963872582355566650) (lf 13624713411) (lf 13624713411)) (node (lf 122609909481630) (lf 140752723689542) (lf 122609909481630) (lf 122609909481630)) (node (lf 3227925) (lf 8191345257408394657840) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548899) (lf 3260709) (lf 1153025970828460092) (lf 548899)) (node (lf 10847144907794593103878) (lf 1026938371845161046) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630151012419) (lf 7516930112) (lf 56630151012419) (lf 56630151012419)) (node (lf 1892579) (lf 140754334482524) (lf 1892579) (lf 1892579))) (node (node (lf 9597722763) (lf 3277145) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511147) (lf 138550143057966) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 846753702403866636) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941675) (lf 8191093037137563779086) (lf 1941675) (lf 1941675))) (node (node (lf 1812127763) (lf 10604290078) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526761) (lf 17046683760) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912791199888) (lf 1022413882771505178) (lf 114912791199888) (lf 114912791199888)) (node (lf 679987) (lf 1153006177068728342) (lf 679987) (lf 679987))) (node (node (lf 1302559) (lf 1134993976442454046) (lf 1302559) (lf 1302559)) (node (lf 16980091067) (lf 94565516918828) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 1022438074040942648) (lf 16711884953) (lf 16711884953)) (node (lf 141304358756543) (lf 1153018272770555942) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 106501) (lf 3244337) (lf 8117504245614475083838) (lf 106501)) (node (lf 7046766629) (lf 125353251962980) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 9371873843126332932172) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 1153011673955860492) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787531) (lf 3391845) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709976289488437388) (lf 737344) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 1022408384407977998) (lf 1695823) (lf 1695823)) (node (lf 8389501029) (lf 8191210130727875624974) (lf 8389501029) (lf 8389501029))) (node (node (lf 1220755) (lf 13690830855) (lf 1220755) (lf 1220755)) (node (lf 12349374612) (lf 7600896314765679738910) (lf 12349374612) (lf 12349374612)) (node (lf 14832787605) (lf 1022420480512458788) (lf 14832787605) (lf 14832787605)) (node (lf 66528306077785) (lf 7969849206241004863510) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 52228882882575) (lf 963865983540641797) (lf 52228882882575) (lf 52228882882575)) (node (lf 11732696719620923932702) (lf 8412634127599762243630) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1567320846287716428) (lf 999902478013808700) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3227907) (lf 7969840213335401267248) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1630343) (lf 3309885) (lf 1153049061109858372) (lf 1630343)) (node (lf 3020251171) (lf 113260301500446) (lf 3020251171) (lf 3020251171)) (node (lf 15638012101) (lf 9298194954321929224270) (lf 15638012101) (lf 15638012101)) (node (lf 66527500754985) (lf 1153025967607234572) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 96217938927759) (lf 3441009) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510351) (lf 117661569302606) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300559) (lf 1022407285298987028) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 6493947549655459119124) (lf 7584211023) (lf 7584211023))) (node (node (lf 1677910037) (lf 15301640199) (lf 1677910037) (lf 1677910037)) (node (lf 1405189058262794264) (lf 1026907583170691102) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 52232641470535) (lf 1022424878693253158) (lf 52232641470535) (lf 52232641470535)) (node (lf 1024123) (lf 7674638252865355120666) (lf 1024123) (lf 1024123))) (node (node (lf 8191210140077751713934) (lf 125353386082368) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592313) (lf 918836583665762362) (lf 4362592313) (lf 4362592313)) (node (lf 69825364451407) (lf 1022431477776384068) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 7969885249331675054128) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384581) (lf 3260743) (lf 8560280160873489334360) (lf 1384581)) (node (lf 12550758539) (lf 125355869110316) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 9371981942711529554020) (lf 13893198019) (lf 13893198019)) (node (lf 9150634525732254580904) (lf 6493929531958414721038) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 139277) (lf 3375485) (lf 139277) (lf 139277)) (node (lf 8781505959233624260750) (lf 15435874394) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125265038) (lf 1022407285433204758) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510992464) (lf 1153024868632461332) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269787) (lf 16912449543) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 9150368781461153497132) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 999917878962176150) (lf 1022438073504071728) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 141304224522429) (lf 8560289133987883630618) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10773096719422698307588) (lf 1135019265209892940) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8338874188302428700867) (lf 112156226453568) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144036915261587614) (lf 990906273875329104) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3162391) (lf 1153049059767681072) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 8117504244514963456060) (lf 1335429)) (node (lf 11745419427) (lf 1117010364258517078) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 125351842578496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 140753059471464) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403045515) (lf 3440987) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511141) (lf 113262180548666) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960662733) (lf 1022425976460066828) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958059) (lf 6936768483318561112078) (lf 1958059) (lf 1958059))) (node (node (lf 10134659219) (lf 11543814188) (lf 10134659219) (lf 10134659219)) (node (lf 797232803100295312) (lf 6862963501421172195358) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107619411) (lf 1022424877887946778) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 1153012774138593302) (lf 1859795) (lf 1859795))) (node (node (lf 6375596059) (lf 837764097616855084) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 1135001672419770412) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 140754334187576) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153061709118423230) (lf 8191291208715307974694) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1155205) (lf 3211577) (lf 8117540274411494113342) (lf 1155205)) (node (lf 11342766245) (lf 126452763590758) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 1026932872743518284) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563297027211302) (lf 7674638245168773726220) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 918813498284261508) (lf 3408231) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189349391) (lf 16643981376) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232238784583) (lf 1022421578547707918) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389500973) (lf 7969930266636251168782) (lf 8389500973) (lf 8389500973))) (node (node (lf 84023517438318590189256710) (lf 13825064967) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416508055) (lf 9297996769550045495326) (lf 12416508055) (lf 12416508055)) (node (lf 14564237461) (lf 1022431475628900388) (lf 14564237461) (lf 14564237461)) (node (lf 13872496543863466033208) (lf 1153029266813255702) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014032031887) (lf 1035923580733145134) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911243935) (lf 8486430111093989425198) (lf 105015911243935) (lf 105015911243935)) (node (lf 6376087639) (lf 140750105632828) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 1153024870511509552) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204817) (lf 3375425) (lf 1153049061244076102) (lf 204817)) (node (lf 3959808043) (lf 126454441230366) (lf 3959808043) (lf 3959808043)) (node (lf 8560262142083443769540) (lf 1144031961552732246) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738633) (lf 8117504218126684389388) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113811198697611) (lf 3539313) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015240155279) (lf 13825343566) (lf 105015240155279) (lf 105015240155279)) (node (lf 131406606508239) (lf 846758100450377748) (lf 131406606508239) (lf 131406606508239)) (node (lf 7449927727) (lf 8191093040436098662420) (lf 7449927727) (lf 7449927727))) (node (node (lf 204821) (lf 15435874311) (lf 204821) (lf 204821)) (node (lf 16711622825) (lf 9150611968144450551838) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038389123694614) (lf 1022438072832983078) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072827) (lf 1153018271965249562) (lf 2072827) (lf 2072827))) (node (node (lf 532505) (lf 9060614208) (lf 532505) (lf 532505)) (node (lf 4362575921) (lf 1116994970222854202) (lf 4362575921) (lf 4362575921)) (node (lf 52232641437727) (lf 1044959921273897028) (lf 52232641437727) (lf 52232641437727)) (node (lf 3162383) (lf 8117504237917893689392) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646737) (lf 3391821) (lf 1153043565162250332) (lf 1646737)) (node (lf 33538124898317) (lf 138550008840236) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388921869) (lf 9298276032309361573990) (lf 44535388921869) (lf 44535388921869)) (node (lf 893027) (lf 7305586271203111387150) (lf 893027) (lf 893027))) (node (node (lf 663569) (lf 3473789) (lf 663569) (lf 663569)) (node (lf 35737416622121) (lf 17046683738) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843434573) (lf 1022421579084578838) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488242360368) (lf 1153035863748902932) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10404224882845061103626) (lf 17046683655) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1126004373065261226) (lf 837764094731173932) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1777753) (lf 1130531061630828592) (lf 1777753) (lf 1777753)) (node (lf 1153060609606779068) (lf 8117360116132747804708) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 11611185315) (lf 1026933973664432206) (lf 11611185315) (lf 11611185315)) (node (lf 11953940559313576148996) (lf 1117004865827602496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 778329) (lf 1044959922079203408) (lf 778329) (lf 778329)) (node (lf 3293463) (lf 7674701319752812838968) (lf 3293463) (lf 3293463)))))))
set_option maxRecDepth 524288 in
private def p43157 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17242e68c468fab17ec70b4185830a1f528f8c415220947be21784f8a3db014c02a834a91c723bc4718718a3d720243efc8f30fbd47a6473880ca3cf1cbc36d84f509e616f42078791228e18ea88cc7330ab6446431d51e591ea1f528f1c1c9068d47860298055068d477e3ea88f50ff1477640987c8a3b7014417b51d98fc620564738814a3af041c043508ba1160f8a8eac175010d06462c78576831f0644014818ea3a70a8c1ce51cb86e6472c2d551d186960d0c092816d02a5473e11981f6a39b1afc1c8876ea2c71d843779162a397214443288a4a3931d84373879c912323bc44848c98dae13fc34688c9099d2236459888ca12b1b542ea87312129471e0868086a38b219442848c391b6230a482c2fb059d211e48288470f171d643c5871106dd470e23e84630a2213440d39036a38342fc47b51bf8df20be417751b58d261a3c1e487a2a18b1d741d18179236a0dc434590c4a37b147c2df85a2a3771d740bc85c50b4d46e6086851b236f021419251b58746423a8d9c8fb115946c647b8885920e221288dc60f223546be39786db0f1146b608280e4a357106431d5145916245128d4c64f0df1469e23884aaa34b115c043480391e6200a8d1c80f0f9b1f3403451a1901a21064738840a33f092c33c48c9919223ec4434845915221128cec51f0ab9466e0a38086a3331b543e251978daa1e22466c8cd0d191efe3df88f8a32b13fc37e51318eb6119435e9130a32711cc355519181c213d28c7c40b09551f163ad88b10f8a45128c6c26b06fd462e2928576a3131d8c1e086ef0f451f1644d87890f8a1c0c47b8768a30f241c44d51458eb6169c2d2868522891e3e3ac878ea30b10a484351838dc21e3a85dd0bb110922c63ab890512121f143df88f7113a460a3e0c7c1116142863b190a0a307169c2d286810e121da28c0c277031245fe1dd9140a2fb16ec83f437f8ec60dfa8bdc76307760e028b2c6bf22ca1e228bcc5270a5200d28bbc76307861e8a190d10b10590c76190807d063945d63b183bd0f4545ce0a8834aa2e3226c3e2916f91a61bf210cc21905ed45b623c8477006945ae3ac872f0db61e2a31fc60f0c7d45a630b86e90852192a8b3c47122694596419876ea2c70f043ce5161878e1e728afc245047e18ba8aec6170c36089a84ad0950f11456e248911110fa1c4c463c7c5118e1a328acc68d11ee241c46348a38f82228a8abc6bd0b6645562eb875922a61da447b87c51136241485a51538bae11a437087590e061c243c485170b45454647d889c88e711d423980348a2f145c44e514f806206328a6c72107eb029c1fa81290069452e16c8322a293193c31e5147a242242a8a2c70f0f11450e30c861b006945063b18386a27f1cc42ee87889103236c440513d8df244ee47c88fb11a944e684488d2a26f1ad488e86f9105a241c46951358d9a43b2899c4650eb244c648487bf113a24143e288f70b661da438485a2a25f1b54896c7590f1544ae18586fca2531854361862ea24f038413883bf05e5449613882f2a24705441a24833a21624123e1c7c3106544263ac82552211448647788c0a23f097c166511d84aa0bf41665093a1261a3288dc4190c7d446646188db1125445e0848322a2130ea417d879122120b3288ac68d1142236c466437f87760dfa889c6830d161bf415f84d08f131d643c451118b46124444d890710f9443e12f83050599443644d910b920e23da418c8db1061442641888db1219441e1ea8352a20b0d6403488430f9b23443e651038e42049c1a2510187da10b2320c0550c820b7411340bd807e0a8c05e50ff8fda061647a880a830706140068182a1fb03dc0f1412382461c8287dc5610e4143e60208171010d43de0f7820aa1eb01541338269044d43ce30a8619081943c63628674a1df112c22684aaa1db1d8c13586aaa1d71ba4874c4710d55438613390e0a1cf015412180868003003c000823503ed15b62b68720a1cb1134871c4d90a31438637582f0a1bf015c2288086a1bb0a8c19250db8252063286cc61721af1d8439050d5854e4332869c6cd055d43461bc818aa19f116c3a38678a19b00fc05e481391ea204a865c00f000207dc35d81faa1930044002800100d2106c3e3887391e621ca863c757108e213c3e287c111ee228c2d285a70e121a043b850c58e2e16a2861c75f0d861df2425c45b010d19fe33f877111ee1f1442388e106de1a2438c467f8cfe1a0c38c836f11c623bc42550c18de213e285fc907108d42f68588608a177241c45545178f7e2422288c51100fe145a0ebc15103ad42e60a885768c5b185431650b78ff6239c3f150b58eb21b8423487890e1e168a431c7c310c542ce0bc8376a163422445550af880a00d2856c209215718542058634a1531d8c1bf50a38eee1eb2424c75921461f1447b909d10921efc484878d0f1e1c0c33e876aa13b0dc4385909ca14f2424852c8fb1091428e3ac8847120a0dc4388878ca14309c41bf509f89fa182284ec3730d061daa84dc4570cf142663ac889b113a1f143df88f712121da433e8788a12f05e412f85a50e2e0dda84ac68d1212424e47d88c8a1231c8c35e876aa11f1d6c0bc8372a11b0bec37183a907c61e2c845c85f2113241c48250878c2e1bac112864aa10b171c2318419099d19ce03d8081064919c633880850ce5) (q (ReplayFast.packedGroup 6 0x44343b4525d820e03a292dc88b11414966364877ca4af1b242dc877aa4ab159c2cc52538f821822922c51f0b66485e23285a2a41b068c7425209849e19d2901c4690b4547d635b8770a3df160c39d51e784be0dda8e8c24f0cf1473e376879aa39b2224448855aa397041407444f18d3a13c28e1c3ed085d46f645185a2a35712dc8e151658eb2479a8adc75b22b545860e1818ca26f00dc90b51338eba472a84ac7592129232623188c8a2271b9488951118eb6444288ec75722c9425e1d690968cff1d5c33f4bd380a22f4a88cc02323dd442e3079118a2131d5c9065107a3da474286ec2fd226d42763ab909ca11b1d6484650b58e6646aa859c6e32211421611c9106920f1ac489948fb8bae42d247ac75d216523ce36e908491df183c92248ed8ec245821c3c763070d239e02591f491cb183c90448e180aa480a46dc759221523663ad91bc91a300ec8e748cf8eae4732466c6d9223908661378218917b026486848b7821243721b9c75d06e5189630686248c77183c31d41f9807607e20fdc03b03f507de01d81f687fb00f41fe43fb807a0fea1ffc03d07fd02c601b80b0815b00dc05640af806e02ba059c037016505060258140827f012c09f4145809605120a1c04b028504f6025813c8197012406540cf8092033a066c0490199034602480d0842301341084213809a084a107c04d041d085e0268216826700e40994401807a10020fec03b03f908560268214826300e4098412f807204ba20ec04f0839107e027841e8837013c20d4421809e10823c6c7590f1918f6307863c904f23ec413487f91f621fa459c8fb116d1f4648387d0911f241c45e4877920e223a3dcc8d10f7121b6468886c90432344410481791a2205a3ecc8d10fb120e646888388fcb23443f2486b91a221da3dbc8e70f6d2196473886a903f239c40f47fb91ce1fea3f7c8e70fdd20ae432882a912b22cc44a48839166220a465c8db119922e646d88d8915323bc476487191de22e242ec85d10e1226642e889890f7217443d485b9152216a42bc8a910ad20ee454883a904722a44114819915220623dac8f50f6921a647a886890a723d442947b391e61eca42cc8f310b1206e479881a8e33239438c47d191c21c62346c8cf0d191f3e465868c80d31f4403447c98f9e01a23e3c7c900d11ef63e3806880331ef400c47b98f7200623ddc7bb00311ede3db80188f6b1ed400c485190a221944888790a2931b4c3079148a487176c1d8817906e21c5c3ac83730d161c443438791113b242447d889d0b55460e3ac918286df1d741b743778eba0dda1b8c75d06e10dd63ae83748ed31d5c3b447718eae1dc23b7c7570edd42463ab90908f231d643c845a78eb6169a2d5c75b0b55168e3ad85a28b4b1d6c2d245a98eb616a2313c60d0c4d18a63068628a35b0144921515f80a246b2320c2410c8102f608480bca2bb18548af510180ae4402893c6f1224d44fe370913ea1ef08fc87b50cf84a2433a113c055044d10be02b842e8867015c219442d80ae10b2215c057085510c602b84308f3f1d843cf479d8ec21e723d0c7610f411e6e3b0879a8f471d843d1420b8086082a3bfc75f0efd030e01f80c2817f00fc05f41f38c3607ca1fbc61907ed039e02880e681d70144075464b8c2e192a0a9c05302a503a602880e881c7014407140e580a20392060c03f0181031601f80c48c5f185431746338c2a18ca324c6170c91191e30b86468c8b185c322440d808a10321c0c76307010e0e3b18382870b1d8c1c246318c2a18c231ac6150c691e063af87808efb1d7c3be477b8ebe1dea879c05522b938de02290f298570a141408e368f671ecc00c4bd381c602845d8c0a30d552e7e766819b1ef52e367fb8fed0e723eba5bccb9f16f22ec417e8b8c96f30c141858b78973f30ac5e982fb173d49462178619249f0fcc390524d8e4204ac924452d8a5614b401a524ba046181c81552498d461a840549142a3c7478c1a152479ffa0f847df52458db618f2921c0a301c90b4e16a82d306854906028805505e148fe1dd9172a47b118c27e84d0a4670f84808457b86c248ca0a4c1490af548ee2c78750a3df00b423c91eea47314942a3523782de05b43a845358a6a1c8291ac47109e915ee2c9857aa4670d7c0435231804600940c6522f95820774532414786c2051c1a2522da11222d28d9c25f075e48b247cd1b311f148b637188478eae211a915c7270d6e1dae3ab876a9053236c41452298082010c19c476d8eae1db2913c2970d55442e28f85d50b49211e3b5910b108d222e46d888aa44b17543c452239206218c1f145638ac61c82908c2fb24214886418884ca43f0104021921c905b241c416521d86ba0cda90dc61f1c3d48661158d62a3f747ec034438785ae0b7c1c3521780d247ec059521580e601dc18d5213808201142a385490afe16b4304521184aa0b3244dc89b120e22ac30448c1918223bc444520f8b1e15d245dc8db117548362d885c322c9482e3b0876305be0f32904c6db0c751f2e47387cb00d1477603491dd03ed481e45c88ef11f948160b68086a4070b6411352018ace15ac0ea47f791e61fda8ffc5b122a947a68f487fa8fdb23d43f651fd8b76385a8fdd1e50f9147e60b29104a3ef20ec45487e6a3eb044c09f4c4d8b7e17042e18c4ca3e7317c2e38c50988f) (ReplayFast.packedGroup 6 0x1d3ca0154058dde0b7c3d05403a3a21464218906720e641642cc804f087a05d4339900b04f208f489b54019c92077430085ff1fca3fb422c93b91d52041c9ffd1cf0a312cb65dd85cb16594ff6191824d049e1d5291ac6ed24694fee347869d09614fe63669320a7ef21743fa53f5a0e24fce37a9082a7e3021403e8518a78b4f149f7c1dd060a1e7c93693ed8792293a9f5c64f07f94fa63a58678a78b49b48e7854d278a14449f0847d1fea17fc7f684590a3203b4083810b1d5239240ee81df011602bc3eb87d30ff61f7c06684cb1fb615ac0a18f28a78b49b48e792d127894f9e0fc864f04254eae35893aaa78b4f147fa93e38c023f929e2c1e103be077418e8279278a0c8c0428229049a093c12382411f4a180480590731f1a3e8c1ee803b009a408c15193e31cc2039c0168089085a02b482c87d727cb10f43e54fa584f207840ef907120223e94284850b07ba013489b90310546399a9e2c109020a4f8c8388e671d961414284808b278a03329f1c54d0c0217ec2ff8e611d8641b4833808b015a1f5c3e987fb0fbe033426590590ad63d24473853d1dfd4f860868519010a0c8a9efc6eb044a191a9eec6950d520aba9edc6cb0f014f6624a84a30d554f5e11a803b0096056c3e653d584a211743a5867a82c7058c089855502814f4e2988720a7a3044c097462b8c5619ea9e7c06500c6019c0fb88190fe61f6c9e6c12f2797003405653c980ca018c0078013015a4d7409753c7822a04ba9e2cc2f01614f0e26c857308554f0604c80bea77f02940c653bd84264eee40d8810a773022c06680af185f47943f04bff97fe16d461753b7825e4db409f53b5a3ca02ba067c08b019d4e469c887e2900b045c0c0813f0ff6201210ac82304294ece04b810301c91e2e84490bf0f152186430885f214a42243c553b18eba4ec4465884d121a1e2a9d8c70d0e2a4ebe89693ada14e0dba9d5d13d0ed14dae8b6936aa7530924105530b8b62170c98553a7834205649c981170fc61fec09f51a5808a4692671c039007a338a9d2c8a90e794b8e2ea92e2a747170c5e253a18e5a160c2df855aa73f409c300901ca73b45e42a3539b853a43329ccd2070c494e5e388836ea72b045c09e5393812203329c8c7fb02794e3e1168214a71b11146ff538b83ce084a9c4cde71aba18e47065387820a0b7c9058bd2a70b1cbc8b5914711c94e0e12f82cea387112c8e153818e5e45ac946937f9152242a9bec1e703ed4dee150820aa6f31afc3b753778ec61c829bac26b07054dce419876ea6e31ba49b7c2230c954db63f687f8a6d71ba43555369813206329b3c09f03194d9608180c4a6c708dc3e653618e461db29a0c3bd26824d0a9afc3bd07014d763ec87f0a6b72aa49748a7aa6b301ec191535787724d561389140912f1f3444b5283a5061df29a9c7290f19225e44b858aa6a31b2c1cc877ca69f08941a5534d8d7a1dba9a5c12502a54d2638786850b454d1e1ae8334a13b05e41d1909c97cf2fac27e8be6a68b1bb49a1c3bd0f394d0634f9140a13b0e3484e533f8d961df299ec35d24754cee0fa83f90c694c5e3949316a66b229445191c5121e4cd299cc6e90852191299bc45d0cf54cd61d8878f0f1a1a1c3888376a6670ecc998c6e30f1d23b637788eca65f1cac471532d875a097c47a532b86ba1d42994c3ad04be22948e288f4a64f0d74199532584ce0aca991c26705e54c8613386aaa63f05e41ba531d8a4a1c825c8c6bd17212e6635b86bf17314c6e1048338a633077455e53178ed220cc3c6531588e24b5637492d4a627025c01a53118d7e1da2987d09922894c36104862e97231afc5c8530b91621e32984c64d0c8d4c1e10486349e6f06640ce8f368fa31f4447b53058e26232a8d1d1a303c54c0e3e587e2a6030324372923ca5ff1c8c93452fd8d520aca97dc4710bdd4be6377879ca29b01fc20650ed8f2a453487652f78a4a15d297ac4030a854bce03d851aa5e30de40c752ef85521aaa976c2090d8e18d2975c3970f014ba61c5825906e54b9e37886aaa5cb228c487878ca5c71ca439192cca5c31adc3938768a5bf028407552dd84d642a296dc27525b309dc8bc52d78136433296ac42909dd4b4e3339264a5a31b9c3cd52cf8d7e0e443b552cda132168c34086850ed220cc3c452cb915a22ac3df90890ed219f43c452c9a112168c3428788a58f1934962c40f0c894b0e45185a4a58315fc39d52bf90661daa95ec6eb0c894aee08382f2a5730fb421552b78b6a49a427e9253a4a6240295ac1a11d914ace373844f08ba1912958c6e70c961914122867aa55f14942a152ad83323cf2069c27301a60bca955c87510d20ff2954c9010ed14a9e8a885a2a54b0fec951c85d00d14a86361877aa53f2f4c279529da16a1cec94dc88f11d14a6613882f6a52f0d3419952958d8618b2949c09f01c54a463df88eaa51f094433a528d8e4a194439e528b84a219e2944c7c91046083a943c55b1122227a942c2310f9521461d8885124854a0e3488720a503027c075527f8f9220ec18a527d84120cca93dc86907f549e60a092778fee1ef28c7c6c5231d49d6364877aa4e7027c8af5271813e0392937c5af08ca2362936c6ef0f3549ae2d79216a4d316d4933c6bd0ed14996362840b0c59498e886876c91e713f447952618e46497e35e85b3248a))) (q (ReplayFast.packedGroup 6 0x2a6438587090b5e11947ef85110dda1cdc42688a106de49ac1cf85bd0f451cde4408829091a4cec14642078e4a2a3c39b87770736081c5348a850c6a18bc1fc864d152616e454386c10a120c2ca3887011106237239bc5b9150e2a342d6870515322a4c54287370b7a17042e28a89149e1bb4a25c3c90f451cde28486b308ca1c2493588a1230e22e4a2588ab14d2182418587370e011c1638287030e122a342e1926b1146243c8cb8a92a8e716bc54654718b5a1234a37c465151951b636a86b30a121bdaa2fc25906dd1c1638289090e062a4c36a945e8e0b2a1c8a88705151951ae1858a84a8cf096453454658c9a0be437c47058f7e42942e1870928ce2a5c38286c90f020e243859465150a2a0c1d2836f04b251a61cd8a68a8cf1f1454954658b861c0c3848a930daa1e2448491510e0a49ac54386c925d54b9632692648e0b16b42d185b908ca2a1a103c723152e1c9454786c30e061c2492b90c30ef62a1c1cb85ad150a2a342328a83040e2a642e183a525ca168a103c725151e08245348723152e430c1cb8a8304b21b0c5469257150e1194360877b0b5a0e2438587070e0a1c24103839f06de213442788cb11461b442d185bd0f35081e3918a970e4a2a3c861832b040e08048e4822706855186478889328c22a2c39685830e761cfc3268655069a2a4437383c90c8a1e8c1a290d9081e16f409d851d0abd51862f4946128ce1cf432a9464a8cf17a439594659522518e1e4883aa8c30d341e49122a8bf1e24a2ec5c31519512e45d88811172123424883f901564c1c54786590e4a1c04a258626a8b71b543948659287a44b296cd42525b20e12856c6cd21595166486890b11764a5e45486270e7a07d494b5457a7462432a2ac40b0d8a18d41988548a88b0cc42a548b3916623529d2d3a512151f1635887c50e4651143b447c58f8a2a52a29c5250b31514632c8624a89f22cc47549078daa170c4838788a89707d4a23c2f9056d19be36284ab096618b4085866f0cda021aa21c2b7056607fc1368034a74722e437c47c58f8a1d943c18bbd8f5a4caa5bac35d06891f165ba87c515060e9454247c596ea0e7c35886d5151a170c2d887c50ede05dc5dbc38907012eb689c878896eb51142bf858f28964e8c36a878f121e1f04a2694430d621e0c3b787690c120e2439384fb0a0a2edca278b750a7e2a3c93286c50e8a12ac83f84710bd92dd61c4854908162ef45d684710722511c5ba544f87122a3c29992650e960cd25dbcbb70a664d1aa26c5090b6a1822a25d4430d6216b43b4872728952eb619a874b24ca2eb2a25c52f0ec651245474bb78ec62edca24c6150e41510e358944528861dba9d1c5c92745511e36684ab08162a3aa22c5b11519510e541838d150951062058548a87f1b1c986543da2721bdaa1dc3c902a550e6288851b020e13e2a1bc06500ce0d5ca10812ea86b0b24107543381e20f740cd81e2a863049c390542f812e040c86680bf2766038ca16c4710de24fe23f4c87b0fd150ae137822128531bac17744b58d1e1a7425744ad896a1a54256542789521264355542584ea0e12a11c12f06a6508642287f2a7ef10dc1f3812f27ee0feaa0fc2e927f1507631c8210a8331b1c317541781ee00dc0af81330fe21f643e68005015d50363fb881b027a083c0cb82b901c5502e01b80fb0f794ffe07b80370096044c9fac7c70fda04ba9f6c6970d5212c29f4c45b0a353e9622e93e889ef21ec40044f189e213da41dc6e70f450c4e3e4883b0625023e04781dd1f4a4fb47fa53ef8c0e41ea7d2cfa5010a01fc9e2c8ed06453e9604793c525a2502c9f790710c0e41ec597859921064fd4040807b02ea3fd4191832520221bbc11e87a105b23e929f7c08f27de3fd408693fea7db0c141ec904b11da4fb2a05c08f03ba4f1496891cf24da1e7c218905d28164f847fa830527d9502e0f090710a12181c285860520f641fca058ff5063a09e429d940d20aa399c1f380b30fbb0fec42e87dca8174fd43a59232965f19e4596c0810b31023e9e2808f060a23b48e7879f07922cb42e78b2d0b8e2cbaa02c52f0e4150061e4879e811f023c282940111da505aa00c08f096e4f1496884312802146408681071fb6132c7545401811e141425b93c51fca41640f085ff0bf6132c7618105280a039c191831d28160224114824f048e090413c8e61015a41cc7c68fa327ce1f5a047d3c5280211f428486b311da50647f28e011c0a077c0f085ff0bf60c74833940b20da09e4730853d0a763bfc828879b09021b4437e88d52126023c056941b8fae1fbc0995419a39e1442a0bc07f010a0c8c7f285ff08b23fb2a0ac10d0a35504603d8598a8034f14a0086010bfe17ec476940ba816504403f808508b20c8c7f25411a822020403d83231fe63f94a09c4a10a35502e7f690671c1e502aa08c599239e50347f2940f82161462a06c1090646093c126874ea81704243b0831d06464f8414c80850dda500e9ec851aa8030784a019400a6b302049ac5409827a004c107540791da0c72a01d40303ba18042ff940927723b0ca038ec6a81339847319407821a11649ff54038ec20414a02831d06460934a018e4f19560f743008e531cc20a9414b93e109ae1bb435553e7902a207c0f393e6a8070414a028323049a093c04293c525a2077c30085ff239e) (q (ReplayFast.packedGroup 6 0x537e553864f15495376229810b093a146aa6dd43d235d536630a861700e201bc33a54d79b360f846be54d59b2e0f846bb54138216504aa69c175010e093412482b0a9a3042c28954cf8b1e17b2a66c44d09f1532e0af823127fd532630a8617251d531e6ce83e11b05531630a86170ce9530e6f58e0b0aaa342aa60c2450ce952fe09094bd8132450aa5dc6150c2e52de04180810ce9522622d924f821a1462842c6ed29113a7636a87292259271e02589c71d09292e3e4884521092796363862c938f013c75e8cd1199e15c40268e9d009e3af46688ccf138e27940b6816f249e3abc76386430e723b324f2c9c7297652dc0268e9d009e3af40298cd1067e494475786431d9a1ce42cc8ec6938f52eca5b804d1d3a013c75e805319a20d0475c9251044a47244e38a4b07522792a5dd4b7009a3a740278ebd19a2333c2b894bca96f013474e804f1d7a113ca5b804d1d3a52ec0278ebd08a23b342278ec70e7225baa5ec053067e1d3c3219250a9770cfc75754b99d520f8475745718ae21c82927c083249e10baa5bc33f0ea152d608490cca96709041278648a743147c9d054b184ea42a2a28c635049618b25dac5090a0a2ed27c2c72528a139467288f8505063eeaa57c109021a12baa56c51f0b5510162028a92a957185c98e54a98fca201aa53c3970ef951c61ee873e91e31cc428f88f0a6bf4afc3c450b58a3e52a2478c5b125991f1630790b4880b2a349af88f1080a1f1454c86ed1512174ca38535f91e216f4a5348f1880a14743e28a99040e23c454a935f15121b5c28294ab152e1e94542935114d20c7435a830b1fca1bf428888d50d9245443bd85ad240552ae35894a98b6244363b4910d240551c62928a8aa6bf1f1454c949d253b1bb42f5917691e31f1454c935f152e2a14a548a8b0e5a160c94e88f1151251c4a5348f1950a101428e82070dae1414a5585af150e5254364948b0e760e644788a69117251f2a55c89b24054a7639682070dda1b9c544929d152152a62928404a94f1f148ba8a98a6bf1cd4202851d0f8a2a6410387650d6216c43b488f7230e480c54486ed26be2a2c2f287b1239d4d7e10386b10b621da447e889129464d7c9d054a5a59e44eca3e54a38e5a16c42c194998ed24a46948873aa6bf103c32686550c8a2a42202c405152e1ac4a4c8a8b151a1f1454c94a30a3e081c2df85b10ed223dc8c385a502ee4d7aa51c3890f8a2a642028a970d622a34a4c8a8b0a3e081c3b1876b11ee461c2df85b10b4a05dc39086a329430ef48a044058ec62a14202935114d20c74185946b9b061c82202c39729322a2c3e28a990f4a2a542c18a85151a16fc2028a69063a0c2c0ee8a4f078652842f58a890a0a51ac30485ad0b5e1e043648a86a9433f1c1e98fbaa9331f1454c94990bd25272202c6cb0809527e28284690dae1ac42d8876911fe23dc445918709a2066c2d3549d949e526e0ee8a84a9331f1454c83bd0f461a649bb54978c761cec207857f0ae952563268659292951ae35a85050dae22bc45c946b0df952569328a8ea53b1b5c30786552539524e37687a2a92323fc45c86f6a91f10a42ba52258e624892a37c463099d517632c873a8f8b1f143978a910e62521454547c5950a1b54a2e878912121efc3e28a97121a22e44408397291e2a1c28486b30dfa0be41858a690d9609ac1598781015616b4a378490a91f1b54a2e878912121efc3e28a97072e5236364948b8b721e02a43c50508d2133aa42c61728c314949bb50eb8c2e43aaa27d44f0c4d511e3eb80aca7bb03e418880ad23ca20d2986d44f0e75101639a8207150a1ebc986840503ea082454786af0c4e22eca3044058f02521c20253078e764a6c31d4405880a2a3c357930d0f0216b43af8923124a518445c86f70e021a1436886d30dae0be4a238a9115124f7415782b7150e185c134826d094202eca458035084a13bc27985eb01c510169868781260e1014a309485117219f435986ff150e0be425282b6880b4c1c30a875f12462494282850915122a1c3768471080a1aac134826d006a522e0918338a90b4c343c0948528c14c363268659261952262f587a2a90f14242dc8a86a90b0fe445c88810b5a1bdc380868505f2123415b84a5150d518610394612675511e44088b909221c040559446a9071cf4a40c8a911ad51fe185828ca8fb1ad418586f8a61b4c34547547b918e2092a3cc8cb0e3151de9bf912ca8eb1b541d293b08e0b106489f85dd121a222c26742078e0a2a643b08207152e1c8c3938a95151e18545498a85151a16c4a3b8a8728ea16fc98e8a8aa8ef1ac4856926525a629a43268a91119e0c2c369913ca8eb081c54b8727151a16c454986b1150a2a3c384926b08ca142445088a31102240424688cf07f24bb453454698b62480c415c8a312021dba103c7051532081c34786c90d961b0c5438a69151e2a4c3928509152a1e943cd8a85063a0c2c7f294710a21081e3828a99040e2a543d2877b0efa20aca3454718bd64cee0ee8a4e90572a1413c870515321e949958a9306160c746c187378a5e435a103c7051532248c4928725151e1854103878107120e5c1cd8a93063a2a145418a6906161ad412c90d70a522a3439b8a8724ca102c326863503ea08041468473105612ac46f84fb0e011cde549850908fa096435a830b0e0a) (ReplayFast.packedGroup 6 0x56ce1d282590f1556c62f291ceab5f0e6c9ed55ad85ae0b8c35555ab837a4d2aad4c555027d18ae22b862aab4f05bc2b48152ab4b079c02687c70f92204c411884503ee083c17d8352ab47013421e86390f9256864118212ab3f00ec0ae804b08924d8aacec56f024e054aacdc22b03ce07eaaccc4e924e1565e292858f0a8d4db69b6812eab2b028416b80e6ab27112c27492b8909704344255591807a11043e6558f8122032aac6ca6714a20ebc527558b9b1a0f5c6d1445faa1a0774a70435588be04dc1aa5589855e0ad408480beab0f1d2419a445f87364d1c22f55858aaa3432ac1c3d907a635aaabed57d1ad60f846c5558181ee02caabfcca10c0e328aabec3dd07be359a6c6c3dd07a636321aac6cb07361e042dc8354aaef38342ff8e18aae30d743a954bd813e450a9d3c0f1274d214e69286071a450d7ea9894bc86ab1b2c1cd877d08be1e043d287350d46185430b82790eca0d7c157835d2ae2092c3a2867508b65584aad816507ba0d5441f8853072555c6365839b08be1e043a994ef8a7a0cd21afd4ef06be091c19954ef8d46185430b95772ae20d7419a853d0ea6482422d807f29de0c8c1dc90a8a9df063ca7781bd2a7555de1509326aae31a8cab8835d066a55f429e924900a655daabec105064655ee16f82db068555e6028806b05ee0c8aabbc6990d421c7c038805100ae01ac28d84f30af217b4a9d557581e23312ab6c71f07f2151aab5c48701f602caab2c161025d558e0ab9557822604f2aa9c6551839554645c88a0988b193c622554baaa6377c21f8dfea433555c90c8d4690ab059c0af8ce888bf0e6c13c876508be5424aa5956b2ada558c0b2956507ba55446be8d2b047203f41c9885510a620e440583112866078c15c8ccd032e55ce081956f812e038aa95d52b03c555b61cd845f2ad60a84199556baa96542422f86cb07361a8c15a82b3048e55aaaa5c39b0d461b2cab6954b056a091c159554b8d960e6cab6807d2a961e02ab6c6cb07361e04ab6806b2a9601ac01280230d960e6c35182b32462064c85483bf064555b6365839b2a12117c351957104f255bcab981092ad955ce365839b0f02552c365839b08be5424351957104f255b2ab8c043007e0ad2ab6c3350242450c044956d2ae253ac6de55718eca0f741c988550fb2554465480f7015955be35182b3297e0cd2ab5d56b2adb53ac6cd556b8736542422f82790eca53ac6de8d2b07ba36f430a861b06660e4c9bd885519521f64ab4c0f72acf023405655659b7a35ac1f09550aac7362c6b38d9b07be5542ab0cd950c0e364aa45c6cb0736522aaafc5b9081955760de818e88bf185430b867108bd556e6d786071b65556625080beaaaf08dc1188d30aaab00f401d8d3aaaa7111c2218dd6a3bb079c8ee55518c2a185caa7cabf157255363288abaaa9716e49e0551daa3a1f1aaa4c0f701fe3282a9ec7cb0f8e1f5c9e6c7ed279954763f68132a89f2b343288aca88bf1b2c1cd87810b721b2c1cd87810d46513c15a951d055e09343be83390a82042419186992a624f0405f90f9012e14f43d7845f078e144417b84b7067e53ac6f68d0d1a56333407893a70aaa3832a27c6cb07361df43c0871f03ea0924197953d289e5374a0984590a8d54fe01c803d19c1513e1a686a30c2a185c159810d0f5e0c8ca758dbd289e0f4c1e38dceaa7b0cbc12481f5069a0e6c30a861704f254fc150953d01fe53ac6778dbd1952057ca2783d31b9e0cf46868113025e1fc43ec80ad01163334aa2c10505be0c8aa27cabf15722aec55e87250d5e1caca27928caa7f0cbc12480432a3a1b2c1cd877d0d321c7c3518279056654fc02a833b067e552485480970f5e450c3d1812b0382063aa9fc7651a9a54f4aa2953f29d633baa9fc04d29d6057c01c80ff1bda54fc21c88570f91552634c86170c36089c19d9322aa63008c03580beaa3b1b2c1cd87812a3a54c2aa3cdff0c0e3832a8ec0570d46185c30c844d085e504c15a82b30086092408694d32a3a021aaa2d4eb1ac5550e0268049196d550604b80e6aa6354f4a98860129f653ac70c5531aa7a181ca984d4d9a9a35f41168d629a9b08ec1188d4caa7f35f46de83df072553ee22794faaa7b53ac6ff553baa7637cc2ff8dfcaa77181c3008e0aaa7333a43038ce6aa6f232c4268374aa6b53ac70f55339ac635f41618cccaa6353ac706552f9bf254b637a8d76a8b71abca2d54eb8c2a185ca7555178b363422613c64f184d53aea7595132a2d54ae40487f7027954a639a9508aa4f1c7c2a1552590da1ff2a91c5fb1c315486027804b1a05547e2dc851aaa3b05b4a8dc71f0c2e18642bc857709b210b2a8cce1f1c1e1ce46ce55178c2a185ca8acb0b0ca22c0aa89c6550cb22c02a88ce132a1f18146ff550da6322982a85c6170c36089c1e38344aa13185430b8670aa0f1e5c3d74e09aa0e181c3028e08aa0f37e43018df2aa0b13849d955039a92378470f861f157154062df94ff8a3e1692a7ec6150c2e4a3c90494c6a9f7185c30c8567085d53e68f280aca9ef248c4928086a9eb383c3038e02a9e7126c229840ca9e309141a154bf808252faa77c6170c360d141a383c5044d53b61e48344a9d7185430b94e9960a2c4c3278b0ca9cf17ac2f494e588b2504428c54e380d2217420054e18c2a185c52f864f14b9)))) (q (q (ReplayFast.packedGroup 6 0x50a61129428ade3093c1924bd586160bec5ea4fa987ae3ea263bc65518ed5bbe094818c9f530f647d456ed856657f499156eb821a0c925bdc30516f55ba6177915f05ed5b9e0179140adcb087c17656e3a8a219e4316515da2ba089ab70c3d31f6d5b7e35a8290a9e318bc31a845721364a2ca7856dd820a0c92857c201215d5b6e461863ea3231bc48c856d984e20efc8a056d78756176c3c752a7a44a147c2ea92a712115b5604c80c2ada751f4b68c8c711a55b3e0ff96bead9b05b40a956cb844a4f7c1a1864d069a1cf2a32c6eb05de519432356c98c9a1be2b63c30528ad5b1694080eb01420e12b61c11f02a55b0632c964aad7f09bc10f81f2ad7b1adc3938626ac971b64b2556bb844607cab5cc6cd09655ade3578659117622e47c284850ded50960179424a74b4e9474e55378eba54daa2bc6d50d5e3a7432c9456a37f1bac9ef82250c9a46fab4dc8f70d0e5a6ab5ac5db02f21e3c3c686870d0a1c3c89956b3a10e4f7cb58c451085546a618291a8805f00ac017818ca8f70bf412a947b0521520ea4186f8ad5f00ac1349588ad5b4dfc74e52bfa57e44b2af4c1592bd1500e0859402ad57185c390536b8c2e4daa8b2c60f22c9456e232915aacd3093cb3455e3886e578ab19c15b2c65568e11895a2aaf301bcabc53e7847a4f9aa34c5c128d1508e0b09422a4a3015c92848c98d662322888c4652221425e3ae9096acef1124b3b566581de5992b27c6b12c9d592e358964aa72306b49c855b3871656cab54d0f30e41058e21d8162ac771ca4b1d5623822e588aaf8c0f72be1574604895d0a7ff05649ff543382ca50ca382c6e10e093e961288fa4965f1174597549f8b9e527a428c5db10a1437636c90dcad4f05849e355d381ea574aae5c4432b9556a60ae95a886bf00fc1af558b869a562a9dcc0ef27715076118941ca51b1cac94653018b9e4c02b4ac1092d295a262709688acff1144b3f5641872e59029cec137273957e60b595f88c57092c315537d84564df27c2c6af1f0956660e09598ad4b0d741a147c58dba1f129e1c44d2785033e07780cea6f7091c9bd4b918d622e425ccc6b1173123be39788ee91cf055c47348e58e5e2392470c24111c122de12688b69507101454155c1812e5702acac1052b29271e02489c6aa83040caa056a38792421295cc44b257144062259100a1ef010c87b56a18de2038417b569f8cce1eba756c1a1034a3ab2b4ec3bd21515a6e85f836ead330e6c3be56978cfa1a0c9d751d5849a4752060c40d005a0302b4ac24705420c92b49c44502021ef2b48c10b01895a3e22684d9086114e629c8720ad1b06e4938568b810a01fc1915689838e4972b43c62d04155a16042807f06495a0e118861f03ce07e2b40c10501ce56545d842e984e60ba45d8567f8c8610b2b3ec10709c259ee0e09270acf31bc42795677847a59d60b487caace700f443287cb00160feab38c1092c7959be0829292acdb1a7c35484f8a79704bc13c93caacd713642f753c9a7924f3ab34d415215619eab33c10b09424f02b32c48b2771598e9588670acc3066cac7565f820e039a425c24f1095597605380a50d55587e085961eacb7159c2f7565989c2041c28956578d7a11942d9848cacab1bbc1e5879caca704145e9565188c61232b27c30b259e593689d86fcac970c1437c5649889a10b29c8d5cf022e4e42a08c7df0fee0334006813c85eb01fca0842ed85ea1a7c17656478db20b3ab22c66727bd590e3618780ac8342a4b1fc6970f0158e6b1c84aaac7b0264866563b8e464d7ab1cc6cd219a12b2885c4190ca2442a9b6c11326d958de0ab93d0ac6b15cc0a94215842a21e2b19c3572aae04f2b18c42b2bba10bab16c08b2c5958be33890ab8d8a42aab16c0ef015d58ae0f3820eac5300f421f87ccac4f0f9c21b83faac4b113c04355d38122574ab11c03701fe05640cc804b056d54160e39504ac43113426e842aac3f127405f555982165562094c1290e410ade3e687fd02790ab61568697056d587602793f4ac37137428c56198a9a05029cec029004a0074017939caa4b13dc20f416387ce058ca9283feac2f56dc1ff561588a210bab09c45d0b31584625280beac1f1274289560d811a02bab05c5e5292558261288086aaaf21143ff536d82ae4db4aab56078d2a13e2b02c48727ed580e04580ef019946860f191a106b158060ba90e6abff113c21555fd812e040c05f55fb83725712afcc11f038a054aafbc24b21bd57c68f288692be157d629987209337266c4cc80868f431bb43d055f388b21662af8c48b07f6004405753e5809e4f92af7c01d004a021aaecc01b0046021aa10c1bd2bb14f368f293cc8fbb50840994015802a003424587dd015d57b624580aeabd701ec03f9452abd3012c0cc91a287df0fbc20655e788b213642b3842aabcb003405755e3809e0f9c95255e184a219daaefc1a5028957763748646abb7057c9e3409d8136027435555d98ad25712aebc2c90195575640681e2aba7130406655d1835a0b0c06555cf835a4e4aae6d43102a54fd601c93f4ab970f9c31c841cab9306fc94955c7854a0c72ae2c16f2695570e52b8a5b0bae299aae0c103219956fe292857cab7b135c27186aaab77116428d55b9886e0f9c20d83fb2b6f21a443a556f89e211c427793fb0de255baadac7230ed5) (q (ReplayFast.packedGroup 6 0x40161ec9004b0bf0424192585d81865b5413b8384b0b71ee4403817ea5cf09c497357c191465f02c2cc51f0ba6480a903d6bd240e4b82a22d0ab08165112c2bd1fb2ad161561c58a80b0a7044c9fa585188ca232a853c3b1214d5fb630a97ecaf531d6cbd4584f8ebe1c82b73c2752dcd5c5e1c69716ad8f0ea4b6355d181e65742478c5c311e118fe397863ea6431d7c99057718d465dc2876c76321d951663929458ab4b00ecad2584d82be4fd2c25d7af020a0752c24c4590a25519e12f9466b08f13ec25858458a16468ac21d15111b16106361977cb07f1964c1b583d81c24302c1dc6af29031964a2e9481306d60e64568608b06f1b5c28286f6b06b1b4c37b58338cb22c22c18c3f90c9a4a52c17cc230cb230b29dbc113276d60b612f836ea32b1acc8ca57278dae1414b93582b871a2c72c14c64309e1609e9038768b04b0fb420658198b3e6062c11c71324d5608628286fcb03f142435986fcb02f1b5437b4f338dc23ccaa37c4fd28dd4b06932840b0c9a4b042a144098a8615142049816b03b1a74259581b8eba1b8c12f88caa91f179ca4756af83fe5abac0cc75d04b21ad4465545d8e4a517261ac5050a1230d2c00c75f3001605e09c8086addb099cb7656998d965a62c06c6f1301960563789322ad6b160c30450a7a486429cb5a58138d0a16aac08c5c324d5603e32a87c4b01b0384178509f8b9a427ac05c4290af9602637085d70f21601e3758646b00b103c2675803ad2e4afac00c6f1264122ce32c88b2884f109c325536783824d9abffc6b10ed11f4630687d125c1108e21183f6affb014c02881cca58f118c37b92c7099d5b6eb6d8892a8cb09bca3257fb88b6144abfcc25f2fb94c3632c930d1f09529e1cb90a90d2e529a799c4631e655fde32a863aafeb1ca48cb57f391b6145e28b9224afe31b5491257efacba064abf6c6170ce2387abf5d0f7068d5fa61d78e9cafcf0ecc89653af875e1b8c12f93aeafcb0bf437c57e381c21bc48c886a905e55f860cd91a2afbf031c17b48b5a17e22d2beec6e508c6231abadc4692eb55f6e3ce879f0dda17babecc0e103a947a68f48142afaf1a7c15957d5843e0d0ab98c60f2e6118fe36d863e949708e452557d38f624722be8c6af11955f3e30a90f7066521261d28848af9b0d5486b57cba05640cc39c8ffcaf9356cc41257c7a14a1a2484957c58f621e7a7d8c31d1f615b0e0b596c2af870ea4bdc4ea19e46068475057c19202499abdfc7af0efd075e1e281d6af7b0ca419387b3102207dabddc6b522555ee6371912caf6f422474e57b58c2a4ddabd9c6d50d624afabd8c6d52c755ebe0ea81d1013e039abd6c1a91d655eae120831aaf53183c2349730af4f17a43cf57a587921e72bd1c37b0d555e861d18372af3f11c4257579d879217a43d1579b8c0a3f72bccc39925b95c0e28286d72e055e5e0e68797039d5e5653896a314995e4e1e59084af230e5cbbd578facba5caabc6c13b0ab95e2e3738644a6431b2c1aa9320af130c14b7c5787a03a1ddc83057758dde5dd2bc2c8b9115d5e0e1d088d511a642944169708af031b0c31a577f860a5dfabbac5e92ee95dfe36c86fcaefb01140218634aef70f0485057798b7a5c6abbbc6ef2eeb0f2c3d15729879205442f481d4a2e30c1436c9170a59f1afc96782fb04aa5ca447f57738c1e1b7423488caa65f183c9975771877645fc0c491ed030e450abb7cb1111524a34584576da17e1a22bb5c3c5237d5da6a1f8b088d131a2438a836eaecf1934ab857658f661f4abb1c17915fd51961109464aec343dc19b4fabaeaa3eaabafd1fb2c595d7642287da85a3013402482d0aeb71b944655745a7260594ba2575980aa015c32557578d520ac2410c20f10421ff2b84c3050db25cec0cd9382979b1b4cb844b97972e0bec5e6575587ae3f12ba9c1ef068d5d460f78226ae9f1b4c32a872b0c795d361de970cae971b1431657498caa1cac39e54a184d65282ba3c6552c955a76135969cae8b111c981574389fe5942ba0c21f2d495cfe1e2934eae7b0f14891573b8742097c1b957398d7622ec414973905220fe405584acae731aec31257378e5618eab9ac151039d466e0e981d101ae466ab99c60f0dba232ab98c6dd118d5cbe2d4868b06e55c9636b9724ae5b0cec179572b8252064ab94c82905215c9e35786590ded5c9627f86f691673e1445986f6ae470e847d85309906222e416686f9041a4c22a78c20929e15c861a68342ae3f1b9c323571d808600fc156571b8dde0f1c3d1447f88fe1bf2b8cd0a506e55c5e1c58a7eae2b06a4750571388e212c29dad3b50f8d2cfe0948194964f2cfc1c58b26ae230e548a74f338d82232a797c1ff05693ac61ee8ead9d5a3ccc0d48e7a9d5b06940d08eb09cf33ab479781a91cf15c3e135839507095c361ca92dca32b1b5c8ca570b835239dab84c6550df15c1e376917498ff196463f5705877a450434f9174894f125c25386aaa6ab0f049aa570391721bf2b80c09d017d5bfeac4809905695bf608480c4adf71a3c34e84aaac7f58fc1c256f98db21be2857c6c50c5a42bc317514f877242825eac02d229d2e861df90a096f72f545bd8ba0884f015c2138034adef090c11356f5821658f2b79d0f705de0bdc12396dc911f223c469527185de0bb43789270a53f1a7c35186a9253d) (ReplayFast.packedGroup 6 0x1c7c1a183470a92103423e806f162e505cc83814b038a4924a6e94372a5f54bc70954378c2a185c2fd8b111612193c70c5417810a1c6c30b9251068e0d0c1148081079a054cca881112b82505c2fd8e191bd6358431c8b10a82f365c6758ca5286e505acb2c6150c3665841ca83970416091c3d69963a98e2b0acb0d961186160be159820a98631d3c30a8e1f1b8236741ee982f1861658619a86910f5e1d4c29e87810f59657e6a1861f1bb5657622a8544b0af327468f80f702be615acadc00d026165663a8845d241152f609294bcb2af1d44caac45d0ce9654e03e8674b2a31a64351821b05e1653e9328b08b29b116428c594b83ba299aca4c61528c12dae22d98f296d32dac5b4865516c9651e5888b1b0caa2c5aca2c0f73287057c0f151d788b2475a8aac6b122a9650635f95b497572eac17e8b86b27f41b4300907eb27b41e4303906ca247448c7f9591d92ba5dc4a30523f9fca3e341418e60a2470f64824495d929a64f40a883bb22464d3cbba991d02ee25744ba897d247e170c45891aeb27b448cc9dc397229d48fe4ba85b11299448e1dd923f2246090c8799460b2731b1c333862eb26f18143019066b23b0eec0a896d9323964d617d830b13856476039801b323a039c0e65933871a1dbac98c8f311821f12971c51f25c5499e35e87230caa524493356078d1e581ac97cec309964162a4cc723293164b6838905d09823b2ac95c6ed08e213e2c1cc5b1307261de8a887bf24d61c24c85470588c61c12a41c6e130ed4e963739758a747113c22c84ee87ab4644c80983c879f1c8c35886d50e520f549d183cf07a2520a9d1c3d50e461ac436a87291d3a4e9448683db27450f56358872307aa56d21f8c6eb044a0fc499055f7808657dac94c0310855649e2e485c318b5241612a8904b24b014c02b857c940f281c5028034b2470e7419a59218b1e1ec2145c28b0159647e1ef83d9202d64762f381d0ac4b015cb12442388e2100c211591b89fa16d483657df841a5f7ac8cc16d2b55645e3758225269e06e417b59158eb651a4389975ab1af07fcc6b5913871e09641d799118dc6211ac87c397214164360bb97f2b21716cc9335909841a0d22c83c34303760d1ac82c19b1d6d640e5688509162523be8b5914711dd6406226842e8f231cc42f08790a2371ccc88d58ff8e5e1e42c50c525314163f623c80dd09f163ee17e9194afa31834be858f987925e9ac7bc3a11f955b4e35a96d2aedb1d743b588ff11ee5db4c5751598c1a1adc8ac922a8cff1c4c383870d0e2a19fac7ac10b27d163ce30b86150ced4eb61d28847908e63cc38593acb1e744b43818846b1e31ac43b558ef8e160dd2c76c8a3121e22948e298eb874a4e5a1f8c64b0c8e0fc4b5854f18d8e53c2c74c61504e645e486b58e78496082ac72c2752281638e04e80bcb1c33cd40d08eb2b1bf458c18e5813a112461c28f85d53026489288dc6dd22354b3628f85d50e624b32c01c09900695a6e3c187aead2f1c5c3878709071a0e94b4b98032d361daac6ec1d1013e0752c6dd82b155d63660218041066d47ce62691f2b1af0804c4fd0f70c96627c32358d5a896634e34c90d6b1a33edc3bb8fe6a3834704c16455b8ab6467420e84f70279633e20793a0a2171b74885405d8fde1edc02e812eb19b17a43d892d0a1a709ac1ca90d2b1973abc0d08f30a77b079c9de937ca3bb01348ee58c983ba2adac63d13b306d4c7e0bc931f0e2e1692c62d1c124554c1e39684190dba4c1a8f7c72d23dd630e228842caff31b7c31d54978eba5fe288fc72b292d0c8636c911f00920c82c60c6a9095562fe7e9861f1f055eae08282db2f5531462e78c50b17b103cbc558bb8dd210a4c0581b909f162e69ef8aa6ad5b1ca4b5652bf871a0e9495f56adad5a5172983c651260d0f5636a872911fe23f447b88b91152422437c873d07aa3a72bf3c6e32fcd62de07e80f705214b268c392c8a6ff1ca4bfa937f28b94cc61d49330a667174499958b58e622bbac59c3af0f1d4dc6214980b25aa4dc40a7916ca72f1e3c3c68687272d62c635484e505ed62be12f975ab15b175c8c156dbadb6157a5b1c64f16c562ae1c88abeb1531b543c758a785fa591a190c25f071a0c149158321059d629632e93dca607193cc1a511f860a1b643ab86af0c1a0e341d0825f245623fc47b8903106222e446590bf10c6447c9c1977f2f125cec1f1823101ea12f432d939302ca4c0ac51c3c92391425e8c390bf212d62860a8980ab13f1144125867a8c7f013c026863ea9331cac3588655293162763e6884306a5626e37085d70f11621e2349886b13344ec9154c798caa193c63c58978dda13bac4ac4ef3127113c2175891860a4652c47c3f90a8562362c785ee967f597459f530ba6ba58da954c8b1228a4c2c3c788a30e0619f4954588b8756178c8c1560988b65822c44cecb03423d3ac43c6e1254d62162f591ceb1070c2c8ca58818f4a495ac3fc5c930fb1cc48cb587b8a0a1ac430488f90ed15f161e497c4b0f3174c92f58778e521e22c3ac5b125c161ce2299438b0e305442f380e1078a07529fdd3fb0a7612d2c37c389291906462928190b0db1c243b4586b89de13cc07085f0b0d30eac55751dd84564772a04c7fb103e5022c33c08b019561961519670b0c70414191586188aa0114028810523a9))) (q (ReplayFast.packedGroup 6 0x3bcacc599780a6185c30c94bd1a3e0dac55386391baa13a42b98432b32350d4109820f198218e415c81c701d213a46ea5289882a0cf46e3816d00a6013440e8251332234ec0f39435041e330415c82c1038e038c6b8801b012e576464e843525121f1acc8c2510c2a186c021835d010e2dac21a8dd70f8e03ec0809599993a4dec6b8538f846265ec6ef44158c2a185c03f938f046210529c7c0ed00fe013430a86170f8e54fc20ad28f1bbd05066ab804d103a1fe401c871b0c2e34041a581570226558c0a0854d333a35c4116999f1bba566403f80ed332249443e38cc11baa0b0c20a938eab3356640d08cc0b3231c6c30b807f01da041c92899970f8d566607e81990f8e347cb3e8dd72b326642ccfc54d0c2e18642a985591bb2624c6ea599d8342330408282df2b92066468f599b809a08c43e35999809a012c6ab833f1a0165ee30a86171bc265e63a38670a51303ec0778dd719820144425406582ca0d341068065068d0d5e026928880cb01941ab8041045e0134029811f22860224cbc997b251334ecaaa81e7251165ee30a861b26f6327401b91fb2b1565e6106834d32f60d0a032c22f0c2a185c21a920932f234040328063086a377caa5843d021a375428c90e5096e13746ee8cc1036e0344a0487e286af0d3441e8356b32f375ccc8c4391ba965ee07880f7198232740e282df012e03b407159798c2a185c21a953f2412377aa9fc43532f610f4a94d4171ba920f6ca3833486af33840b0953f045e08340268d3b03ce083c40e881b102620f4cbc835306ae6644a9487bd0cbe377acc8c0fd332235c2ccac2a30639664e04b94b4b3230f7407880f71b4e330464e998f812e02f2ac5d43704f202b265cc0f101fa32e26c6cd8d2b16362acc6c6510c9e2c4acc5c199033632c2cbac6f9227663c2cacc6150c2e65643a751dbb2ea015434c86a3077e476ccba59898082186c30c809f024200d2bb1d76314cd661e0e2812aade33744b7859859012078acc1ccf91a1a18e46814c2da97e01acb1e4c1199da329c9ff8d0a96f72dec6088c2cb2fb65f46f25981896e44029c6d38d0892111c6f9538da71a3832cbfc43d08763832a79c6150c3253cacbecdff0c72356a6b2cd651c3d65ee22184491bb165e669d959b1aad65de6ea861f1a7935966b286391bdd65d6cb596d8b2e752fc1c25971849a5baacb7c61f1a8165b670f8de10c3e3522cb5c1870312450acb4d8db1585659e0e18384b2cb185430b845b251d30ce5408aaf071e30cacb1c10932c3576486654378c2a186ca1b59538e92150a33bc6150c2e094433b4daf9932369c2438dae8cef115c33b4d1984160cac1594d179a2e0f8468c595199ea0684659594b848a089a619c38b1865630e6bb8d4305063292c13c235047234cac06c2b1073954b624e840ca9eb1c7c2a4545f9bd218146f254178c2e18642b5842e9a6334c430f8d56a447488c91551f1b2962b0a63bc6170c360d144708346987716c42da8c3a986f071cad34c1bb04e18925c7c103010d2da65b48b8f06ba1eba5d9d52d1c252e3e5b486150c2e2e3c338928f0e96116ca7a4b8f96d2387c58b835d186d2da635186150d22185c5b4867118ee2ecc3a8845d0cea092ca7e91f11836504c1588b8f27cf35246c182831955306e348877b186638542d88c1aa3e347c470186051c2947c629e8336985309148794bb3976618545b4861b0f5a0d543bb8c23b1ce0cca5d9cb6918ee185c30a86710f5a0d545d98745162e47c4611830b185238228f8cb6918ee1eb41aa86170c2a19c45d9874516f6308a6e8c6150c2e320603f9952985331dc5b486a30c2a185c22d8675048a4fc4c0681dd1651308e6ba8c098c0635da5d9cb690c2a185c33887450e3e150c58b861518461abc30b8b690ce21eb41aa8b8f13ce1a443c083890e8a31dc32691e10e3e0fe422b85450cea09141a18347073e047c8a18bb311ae235443890a50c4a1c2c1cb945f17c12ece30b8c290da6185461186af0df260dc17e8c091766037cca84c7b8c2e1864c614c778c2e18545b48671049e482403f845d064a1d441aa87ac96d32c5c5b48c7a986f185c63b4b6996d21eba608cbb305fa2e3a5b4d41716d21d4c39a871b0c2e16542c7925127ce37446cd8d471bda00ec11a8c3732c235f40278d9b0c2e535c0b280fd185247c46084c3795862c5ca0b8b6919021d4c2c7871b0c2e165492893e71ba230dc34c86a132c6146427c94d7064a09048f185f0b2c70434a6b4c37999a37b434c86a10d2213cc6ff84c10a1230dc2dc83370a7e12aacb0d57b06394f9e30a8b089ba32c5c3278617162132063d68c7b8c2e1d3c70f8c7798ee19643278c8098ef185430b8c7718f530c637a8d8296d30d54cb08355162e1ea4cb194c70c2e0d543d48b171c3e505ccb1833732ca4784cb3815116d2010408f9143011236746a4827918620a8c0ed83d71956374405683410fae4f9c6b25967823e01046ce96c3298e30c415183d71ba257e40dd9248b2cb185c30d8345068e2384a6359638f52185430b8c231852193cbf659618f5a1d3aa0bd961282e651e30a861b053e50de123820aa82f658c30a861b282e1ea41aa820b048e185cca394d71585505e19899650086185430d87350ea61eb41aa8777041643dc1238343068e163ca0b81c90be1505e30a8619010a) (q (ReplayFast.packedGroup 6 0x4412967c6711bbd18963278dde8b6f16dc9678afd0c2a2bd435b87270c2e2bdc97088ff117618943278af8a59f16dc6ed813119c21a8c1aa8a752796369c0a08c9d185a0e14551838b156d229e25096908b6f16b435086910b6e229c05584b31a3f2bf42da8ac8914f16dc57e85b5159225440988ce10082327430d8619114e02e409b8034914f32740988ce112a252fc68f95c11982066c52d8a750c2a2bd457e8727193a04c46708951297e2adc1c892cf1b4e2a34b6c839c8b6f16b46ee813119c21a443b283550f02180c3028dd91bae53ec0b984591baa4f3464e95c12d22042c660847d219a03c4aec894b065a08a46c78ab70b6e05941f088a71ae24f94b788ddea79b180c6ec86051bae116434885ad0f0237740988ce100821a8405584b312a2596409b8397065a492455b818f1b1e070c1eb8dc6a753505c2a14ddda752376c2fd8ddca75304c4670853d1bba17fc6ec4d3b80a26622680c7b11bc10d5e30b86193201050614482851a7650dc6b84131828204c46c7812d047208d46b8883d1a7505060a08dd70262363c0b083571a02044c09793a9020231dc6b853a98226012c6eb81311b1e058401c86170c321fac3f887f70f9a10d421c8dd52c3210ba1abc131025a0d5c19b48438c36186401f980286af05046eb80ff00720d5c0988d8f02c24ea466080490f8e479442187f100a604b434c86a30c2a186c30c8043107a35c40978111001a045401a8d1f01323274056827931ce43dc6ef8d5705e21bd41618a92a753210c3f880530262363c0b093a91a76010ca5e93c71a3d4ea642187f1275235c40a08dd701fe0d5c02981311b1e058401c96a7025e347c0038013297a1f1c01f8813193a0a0c0fb53a98262363cb538d1f037255ecb3748438282375c40b8843020203d4af08d711982355c45ec24105b643ca421c1411bae0d5c0988d8f02c200e43e6804f009a01246ea8d571982210c042844f08a243cc6ec8ddf0ea60b6c39c8d710dea2c4a421c0390282375c1ab81311b1e05843e680491982013c6ea86170c3210b4a0b84e91bb217f46ee4357886a111421c95291bb10506098812d066e20f46b88d8f07c2050468f81150262363c1899422828304c46c78161028203dc0788c9d198200fc028967d297a3774680999f034a4eda0a0c1311b1e058401c86170c3605041ee83d707c2369c6e38d71328e61944708d3b193a355c0f3806505720c7413c93cf23b905060988d8f02820c4e30a8617045208f46ef845b0ce905060988d8f02c20c4c0f181411b8e065c1ab87d7108604c40968336908704c40968d8f02c200e430a861b066a0d4ca1188430222001c00681130f9a22f4680953f193a377c056827931cd0d5e09883571b1d0c4e0988d8f025a0c4c69d883d1ae208e44068357908205841a94313901a21040b0823506a505060d581a71bba59f46604131825a1c7c2a483571ae203f40af831302620504b338c9d27524f329e5c7771bc1105604580ac86af0c4c09686150c360d5c64e937b30ca0ce21abc1310282479407b83571982022c20a80ac86af03dc09899651bbe0c4c0a087ed00a2618c04f8d3b046e057c9e6812f04f2044408991431a024854a9f97ab05720d5c6ab538f85be572220ac27932e10c4e68f8141036b1fb4aed41318282204c09680390e3e186c30c8dd7271e06d46ab804d2bc24f2c6b8822d02be562c6e3831305720b0c66080510262105401f8103012e00d4cc380e2882b04c40da8d57279635c4116804d271e00e464e93a930ad04c69e58d71036a355c01c804d0282204caf0822d02be375c9c7958b1b8e0c4c1618cc100a20ae43f6861b0c32572404f8073006a044409843139bae10549c787cb106e1f8c3508691062a0c4c1ef8279275237846d38c9d2b823304b308d1f2daa0de425587770739562e116804d05820f6493f8415882a37829d4c6150c3609e414193a91a754f2e9e58cc132f232740458141102606d46ab95e1009a4e3c6eb91e50072057cac58d3b2c5a08ac3e587e33322069ccbd8dc6b32313f4066597bb33a0cf468059798c3618549bd8d3b036a355c0a088130fda4df413c94b50132576c68f53cb82821fb4028815f279600fc04b9143022204ba9e5c1b51aae050440995e130c64e3c0af87ed23ca32749e58d3b04560414126831b05720d5ac31c051049a05048f286150c36010c105937b04f232749e6956702ae347ca5e8d00abc3375c30a861b020203d407d8d71198232749bd99931a7609e49be41b5a71e375c12190f3036a040407a8d7105b633029c7c435271d06d60da833f1a02055c19d8dc7333200e43e687fd2bc106d612190f305720cec6e3833f1a02185430d98630ffa1f94cbc8d7105b633040da986701a2327425b84c126f6375469d8c7b046e377acbcc6150c2e08ec6ef835d0ce105063fc814130c70cfc19d8d011b8e57860d19562ab33507431c8017083d2dae128874b16d54e3e30a86171bae1114aa58dd90e96578220ac6150c2e1bd4cbc8dde8283355c40e86990c2a186c0a0833d082a1e8c6f0997b1bbe08c49c7820f03ce34ec1ae824904160d543d5538f9b8e0ae416482c1198235c41269862a51306e4949441582be0cf46e3881d0072185430d8415271e4a246ef953f333666440f38d3b00860924105832b2e1a369cccb8cc101e6) (ReplayFast.packedGroup 6 0x14c012806d23c258441978cfa916b07ac1ac81670c2a18640328e0908a6103423e958b008a185cbd588b5015e470c044951b029e450a204c71f0a8a08a490c8d4d065e31dc029810d081122d601b80af2c5a003c6668cb72b46330a1b0c35902ce185430c80651c12114c206847d0e3e1514ac5804500a2041cbd580f7116a08a420441ed83d60d640b386150c3201947048453081a11f438f85452b16011430b80fd0c5207b4083944f2cea0d84ae497ab116b34ec01b87cb0f7a1f5c0578089001a003c0468da71a2a503467a436183d6185c0328e0903da513cb3a871f08a6151469d862901fa0d640b386150c32103423e958b008a0d84bd588b5009e255c4af896f0ca237b245ac0370c2a44dc3e5827905061f5c87b960d1a2507b638f80651c12114c2a281eb0c5203f41ac81670c2a1864206847d2b1607b466097ab06ee22d21b0c75306c24aea660c6150c2e01244ab895f199a193c4b3437788920ddc66648b5806e18543e591370fae09e4141962d21ee32d2314c23b046608e46a3832f1b350dde30a861900ca114c206847d0c2e59d4224910109b212dcb0c8e1883db03f417c81eb06b2059c30a861900ca3824229840d08fa562c6a695432f5600dc0f68d63196e1124baf41edab16382430a861900ca114c206835903d65eacaa182f91a9a03f40b3847d2bc200dc30b962d05861f5c3e987cb0fbe59d4cc080ce83d70d640328e0908a6562c6e398571c1607b4bd5806508a6371c0f58c0883db382c38f85450c2e513c8678347068657e42ba84e12d120f1c66041eb83d6180c6af41eb8d461a6403284531b8e0bc432686150c32103423e822d2bc258b416187d70fa62a3c5418207103e1f7c10798672cc2079c0f581ed034e0ddc45a862886b3382403284531b661c7c2a286150c32103423e958b194603dc69287d71082382403284531b8e35d47058d5d045a433c6d583589c17114c30a8dcb8c2e53026d9c71f00ca382422985450c2a1864206847d2b16328c07b8d2523ca382c01b8e0d1b9659d49c48d5d1b66666a692c0af2c5a02346638d3b1a4936ce65186a30d22185c6d5832d065e0ad46d98d41051229e26e5ce092b16328c7058e0d1bce03dc01b86150c320194229840d08fa1c7c2a2804500aa372c66381071a76349404680af0fae600c2044dcb81ee00dc30b861b2c5a1f5c3e987df3006089c15c9867034e06846e583411a0d600e11482431b564f92705c6150c320194229840d08fa185c880944f09b212dc6638e0b2c3306a49dc52bb8d321a8c30b861b0486089c873833b021a4aea6b8cd7115a1369e0298da6ab1701946f08e08a993066cae950cf88ae53221acc6150c2e433c6ca83e106b21cd433850cf8c2e433c7074cfb8c2e0194229951b238659d4b0c95211bc2600c0328de12b1603c430a861908a6103423e80450d32186c045962d0fae1f4c3e587df04524864ac28055057200d404380cb021a034c0d09827067633eab08c61700ca114ca8d91c32cea548430a8619081a11f438f85451bc2011430d832f2b1658440288107006a43e40448229049a614cc2bc0fd01ee324ac29d6190f8e4794057980399465eae3018ca4aceb65fc6f384491bd958660b381591a0d584666395e18c063322ae4c04f009a35626d5c16702ca36526c8cdab07ba3642ac5c03b006e323aac2c22921e64862abac0ff2ae955ee34c86a12a82038c0e584eeaaab3834ac28decaa7f343421e8d028e8f1ddc3d846778e8e19daa96c541107954a625295fca987014402286a10c2a1a4430c84550a7605d42068b8f096152ee12890f8a89f137488048b38d5e22caa11cdff098237b29dbc157276d4f3e0ab98528fcf208c3f353cd8b36156440253cb887659d2989c38f0ee14b3e38f86150c3265742064c319c3e30c4701514da9e6011434c86a10e3e185c02b91012386492427a85410ae604aa6f0c6150c32114ca964ddf9c2237a42ac8d089bbb0ebc5b44c1b8e4e1adc60d4ddba986376c2a885531a05376e6f385591a0d376630a8619013212948a696109baf014c09288429b8f185430b92089b1f1d143384d018eee16ea670c07b0a31189661780ac8b6f113ca0b43138e3e014c02b857882830144989413182e657ca032cde100ca16dc30a86170262376c2d886031bb205043d28745160e2c3c3128b148283377c30a8617161a2c14cc692ce826305040988ce10a7a3764ab880651bc237743cb8dc71bae377c3a38d8f07ae0c4a0a0cd011bc2377c03287a50281375e9e58dd71bbe01943508691279a37843d281410956640a6efc6150c2e1cd4338873529d6377a9e6c5b70262338435086910a7a376c2558c9c9bab1cd43d74da7823e450a6b8c6150c2e513a6abc5b1163132762d885af15a505061aa87771b4e04c467086a312e22afc53e838b02822aaccb98c9c80cb01943d78de080cb37845b487ad1bba16f430a861700ca2aec55c8abd0db646bc357864f121a377c45c87450dee181c6ec406586aa185c30d8dd51ae20c7415c93cd1b1e0f5c0328dc711c2355a9e6c3550e9265c49e5cdd90c0e375a6eac71f07be0f846d38d8f0eee654a61bc11f186d330638f85f30bda071c2bc431382d252ec6e894d91bba04c467080410c2a185c22d90e510960c4c28c86751baa35c4270824b009e10ec660955501e6))))) (q (q (q (ReplayFast.packedGroup 6 0xb0c3eb87d30f961f7c0ec9866938306dc03281eb0a7e336c11d8de1191200dc29d80fd19d64b3c23e816527ca1f5c2fd962d2c1a33b4657967d19a9115e0db806503d614fc66d8de11912115402286a30d22185c0ba90e719b218e422b8caf00a2475ca69824919ae0a0c53c445780ca07ac29f845502ea01148738cd90c72322429d81b719b64b3c23e86990d46185c063962d05860bc43eb89c1103e021ca0e824903ce335a1b0c1eb00ca185c22b944f06c2348222bccc329f6332a1b0c617289e59f46f541b788ae01940f5853b0a7e4b3c23e8cfb06c2329407b81b71bd2304467f8d26836f01940f5853b08ae3294348853f259e1a84258847d08aa185c880944f29f6505c25b8cc91c2234240db93b8982301940f5853b08ae0d8465280f708aa14fc9678dc71c2633ec0af803908fa10f46088cc92c5a1f5c8f287ef27ca666cb1b823d1abe342419f8d96982301940f5853b08aa115c6e383611c26329467d804500a222f4a5e8d5f299634221b0c06503d61154348853b0a7e4b3c35084570962371c02286170bf63304028944f117a618441e921906c259f4a5e8e191bd610f4608436180ca07ac22a86910a7614fc96786a108ae12c46e38cc1117a618441e92190c2e513c2fd8cfb02be043428c84e11c3234a46538deb01ee10f41b04cc199f6115c03281eb0a7614fc967847d1a4a53ec68c8cc1190e32cc6aec0f719ff576c9ae960c9983019434881eb0a7614fc96786a108ae12c422a8dc7198233ec0af810d08fa01140788cff00a605bc9248087022208a409793f50fe21f64b168ca9087a327a692c5fb19f61a4403281eb0a7614fc96786a108ae12c4086847d08aa1a646658ca72c5a14643eb84f90fde505cb1b8d0a9a3333ec03281eb08aa1a4429d853f259e1a8422b84b11b8e043402294fb284233fc6438ccd198632c421e93ff047a08c465d9601196d33fe67d806503d61154348853b0a7e4b3c35084570962043423e8cff1a324ee425b85189a334db46454cff81e2057c01c806503d6115429d853f259e115c6e3847d0c2e186c0d081a7191654fc6868cff2c5a23848f2999b19f133ee348806503d614ec29f92cf0d42115c258810d08fa11546758c890bf633b428c84b709c232bc9dc81a10336334e669942119a9115e03281eb0a7614fc6f081ed19f661940328de103d614ec22b8d190c0a18046648d271c22576ca7d87eb28be1f7ca644d1980ca378422b957502be33ecc32861b0c2a4dec0f5853b08aa37e469f8cc51a4617ec0248dfd29f6371ca2f8dff046e10f42c5445782be33ecc32810900ca37840f5853b08aa14fc022871f00a2025c45e9143022204ac0b79417010e5724a2f8229049e115c9fa8439087a37fa22bc15f00ca07ac0288045012e450c088812f0fe62114c30845699f7186c30a937b00ca07ac29f833899d310e43e64855887a1f3222bc0651bc2018407f81e106a6364a0f6cceb0c0a339a0f5c06503da115c30b8615241201940f684570c2a185c9478cfb00ca07aca7986150c3207b422b840d094a552423e85410d321a8c30b8d191be633a46518d951aba35d401c8239009a54ec42a84391bce44048e184e90bce331c178914d031e0b0c2024d1980ca07aca7981ed0c9a16b468c8c1b1a4a36ca68cc06503d653cc68c8db38c0e35ca692c06503d653cc30a861903da115c20684a52a9211f430b895712a654ec3038d93194208e442a843b0b023794574910109d215cc2f38cc51a0a068452e4d1980ca07aca7986150c3207b422b840d094a552423e955f0c2e25dc4b9953b0c0e364c650823910aa10ec2c08de515e2440427485730bce331468281a114c933ee032861503da115c6e54a418c0e34fa51cc6150c3635349bd921883db28e452081ec98131a8c30a86910c3634646994a4186ba53aa51cc06503d653ccaa348b5820a4e3a42ac06503d653cc2a088552a721f1c8f280af001a4fd244cc7c723ca5832204c1052cf50ddecad80ae86b3572419f952083db01940f594f32a8e01940f594f32ac201940f594f30a8207b41bb83591b564e3444c80490812181c6509529198922660f580650a8253cc44c8df319d2328c07f8dd90f8e06d4429489983d601942a094f30c0e54e465084a51bb257f442995750b1704549fa41ed8ea6185430b803919d21ce40f64409994654a4663437786ee08ec11e82371ace54b469a43779b3608e411a8d7d2a5a351a1accdab00ca07aca79938d0c2e54ecaa383592a720ddc6ca823d0812379c8e1857327fe341a204c23d01ee00dc027951c86ef01940f594f32a8e0d64a9c953b01ee00dc6d5938d008a181c6c98739047a0ddc2048de5009e1f1c03487ed11321a6435096370b1634142a68053037a52f427985ee8813019430b91c30ae64ffc682437780ca07aca79953b01ee02ac30b885306c2379488084e922990d8608a961c86b301942a081ea83db2904cc68a3883d70d6438f80651c12114c2a2958b008a185c30d81ed19f60d84bd580f703d63024470824121f2021c0b5834486c3043460441eb80ca011470484530c2a186420681eb081233ec1ac81672b16185cbd5803706c2513c66088b506ee47ea1b0d58b1c12185430c806508a610341ac81eb008a33ecbd580370812059cb3a95c906c21f2c3eb88b499f707ac38f8e090a8a) (q (ReplayFast.packedGroup 6 0x144a5f94f483d701941fc99770c7234c20bec051007e025c8a181b7117a0ed430d861526f6016c07681eb03da457c07382b9070e08541b6814b0222019430b8cf519ee33e4681998303ce0f9ca0e8aa702fa20721b6c6170c32592210ac1b7012e03b40f680e7057207ac028803f2286044445e83b50c3618549bd805f00c234346b18d471b4e33bc09787eb103658aa0f6c1eb00a200fc04b9143022206dc45e83b50c3618549bd805b00be018c03080ed00ca00f434c860b096e138426e81ed042a37b46868d631a56351c64283e71b4e1ffc0cf81e719de1e8c6e78b690f0a1e1c09787eb0fe221cc40187b3102e106c04a80932196566c2ab85d51196188c0c1836d0e31085630d81b70c2a4dec1da809700a200fc8a1811103d612dc27084dd03da03b433b819f042919de45e80650d321a8c30b8d151a2633d469095cb03ce1ffc31c88790f46450468e8aa710462da41d7941c842b186c0db861526f60ed404b8051007e450c08881eb096e138426e81ed117a0184076806507f21a643f987ff0f4619dc5b480e30572208469899772b9618e410a48218c2a170c5ab47ff838a0b7c07147f380ca185430b8cf73306556430f951718d119de04b8051007e450c270814b03a105f6032803d0c2a185c0f3861f0f6a05f463441ed836e22f402d80ed00ca00f435186150c2e35846a28d291a1637ac70c81e703da0f9c30f86392b962d746348875038a1ed48a0817d17e50ed622d8dc683db065c0ce80e305be37320f5c1eb032e06640d293b309c234a20f5c1b7012e014401f91430c3618549bd81112ab207b445e805f00c603b403283b501ce12dc27084dd0cee35846ac83e70ab207ac09f46778222017c09e81b700c61ff443586770bf637aa33bc13b00ca0f9c20d95cb0ab2376c70c84591b8d115e1f3841a876b186c0db861526f6025c028803f228622f403082b908ae1ffc1da88231a2a58ac68944578222017c09e43b5836e0b7c15c8097017a22f430d861526f601843ff885b1046115c1da8d392c56355222bcd532c5634da1dac3d306d60ed20f6c1b7117a017c03080ed1a86357c69381e7033207b407382b906c3208409e41ed8276017c0318065096e138426e8ddf1bd204fc1f381eb8ffa21ac20d41b781fa03fc65c98571ae6025c0db95591aed06de07e8cb90b5a03fc6b9806507f21c7c2a181b70bf635ea0dbc45901da3042032c065036e07acc2b8de108ad07ae0f6815f007206dc03281eb0a7614fc9678455008a1a843488cd50cee12c466587f90fe62dac709836103c6535470a817525761d242cc8d5f0a9a666c473843d1a12505c6f443618fe601940f5853b0a7e4b3c23e81ed0cee32946ae8d27008a0d846848053284252f470881a919910d8603281eb0a761fcc5b58e13108a19dc65281ed27fe069421e836096d71fcc03281eb0a76215470a484580ca07ac29d81b70fe635dc348853f259e1a8433b84b1138233045b58e128fe719dc0f6815f036e17ec1b087f31382506c42249c1845208ec11e82371812359a1b0c67703da01940f5853b0a7e4b3c23e83611aba329ca7d8c9e86c301940f5853f0a7619dc66587f90d224b3c35084b103da11f430b83611382044cb1b81a10fe205143ec854d2c5a470c64f49c180ca07ac22a89c11bd6505c68549c1a9f6340ca108d208fe717ec03281eb0a7e14ec33b8ccb259e07b40af803908fa013c20787c7087a1fcc6ae88450fae1fbcb1b89c110aa34ac70c94212a7d270670d8d0f284234b2422c06503d614ec29f92cf08fa07b434886a109621fcc6ae85fb036e185430d962d2b0209e4422885531ce4f9a42ac6150c2e363a422cd2b199a59f470c47f38c2a185c6558d8f195119de0f6815f036e01940f5853b08aa378433b816f282e375ca2f8cd3009e332caed883f0fe21fcc30285fb1ae637f4701856910aa16646c9873507c208e41ad47f380ca07ac0f68de10cee375c66995db0fe2332c3f0853b08aa505ca2f804f02de014c0af8039008a37e421c94c90f9a33241148b8e8cef01946f081ed02be00e40db81eb0a76335c3f887f31bf235dc68486010096384470a94fb28be10e43e6823b0472384c33b8d968fe701946f08cd70fe621143f881ed02be06dc0f5853b0c0a17ec6b98d051bfa380c02594fb28be21546c983e104720d4a42ac1ed02be00e403286771bfe270442a4cd783da335c30296371a09335e0f6806503d614ecb1b8d0899ab202c665c06503d607b43f695db0a7614fc967847d06ee58dc6658de119a6375c68286051a11334e03281eb0a76348c3028d26999701940f5853b194a323464585fb2842329a64acc9307c232521bbd1e50fda0dda660c22900ca07ac22a8239045a366c6a78dd131e601542cb91a4938306dc0f580650d321a8c30b861b04523534a61972d044d115e0db80ff01fa35ca0f6c06503d607b429d853f19d653ec2fd8cec83db01940f5853b0a7e33940f6806503d614fc22b8cef00ca07ac29f853b1bc232245b58cdd02ca06dc66d83e1138232bc6e88ceb08aa17ec6768c1189c214624e0c1b700ca07ac29f8cdb01fa14ec67592cf08fa58b48f2880b03c617ec0d0819b19a633b222bc06503d614fc6f08c89006e14ec02781b719b603f4967847d08aa011411d843d138233740ba92bb08ae33640838caf2c5a) (ReplayFast.packedGroup 6 0x1414c1d8609147a22bc3198635117219343569836907f1ab435b86b12efa28da410d0b51439205e28f946890230104021838906711ffe3588a368fe7147c35894688f731ce448b47878d621dba39cc1dd12591c6628498388ccb46ec345931e8c471ec4476460b8b82173c4c645e38f4a23b22abc4710a3114562848fe489ef0e5c914444b82ca3bc21eac0e12cda5a821b6c39d2451076e35b86bf1349075e39194a280bb022c077862530cd016e02d808700ba0db40eb81da870f038437883c505e60bb4354822507a9076e07080210b7a076c112842f07aa13c4238851a83b703841e28021008616f4b5082ed0d520f548c893df243e59a20ebc05d06da038402d80870b7a5764af781db03ad0db602d808706da016c04385bd2e3628342e08a2e86db170c2e689fa83b725740c9405d80b6021c2de971b00ba28bc2e8898c80bb016c04385c30b7a5c6c2e2899880b716f4b8d805100ae017402d8a0f2182076c51883c50b8a266a02dc5bd2e36017402a805b13360f148b98a250ba628c20edc05500a21aa434e82f680bb017402a805306960f140ed85db0bc627f20edc9890bae263a02ec05700aa014402985bd0de259b417b83c52b7e01742f085db142501764c585d5131d016e2ec8a3080b3041c0ed400988966092003c05900160024003800500b60174a234215830e5b620fcc44d2c35076e22684dd0a2906c60d8958e836f06640ac952a82c729440ee8a9a828301941fc94f481c700fc30d86190281018e27093f080c301941fc952680bf55b4032401980c603b403280f701e206dc02f9549190e0ed445e8ca9192207b464f83e70c7200646458061191a045c0cc80e3083e13dc0a240e383da327c2ac8555194e328c270994c80c301940f68c9f07ce34ecb3e8c89194e06942ac952511cd006607b805f036e55241da8ca901e2321c45e8c9103da327c31c806100a252f400c406180ca185430b804301c628ca00cc05f01ee06dc0788c87117a3244aa483b5195207b464f863900a2019438f86a30c2a185c6468019008205ac0308c99070a2a9c1b58c9b05be0714afc96890aea329c8eb819f048e2d74071c61f191d018600c80411b4e017c07b81b701e2321c45e8c912a920ed465481ed193e18e403286150c2e651c647861f00c207145ae81db1839018664686990d46185430b8c9b228206745538b5d038e036c3d18ddd179d006607b805f191a06dc0788c87117a3244aa483b5195207b464f863900a203b403286150c2e0184ca38c8f0c3e006451987ff2286326c0ce814b16b9006602f80f7036e03c464388bd1922323c0f380652a920ed4654861f191204540f68c9f0c720f9c02d8063007a185430b808901c6326c0ce80190f722d7443d8807038e572c20f81810ba6329a071c33d066d018664688bd19220ed465486a319320e1403080e319360cf441e833281c7185c1b5819d154e294431c80dd06da327a030c8bd19220ed465480510c2e1ffc64d836b033a249c5538a51228618e40a68357193d017e0db80ff0c2a186c01f937b02c655d4cc78097117a356c02f80e300c2369c19c40e38c3618549bd8d3f26fa09e4b38406181fe058c0db80650c3618549bd8d3f03f2187c6ff9575117a014401f8097228603b438f812b0696093c04b803f0e3e185c30c82df01c655ec0e5961521be05cc2bb405f81fe058c30d81b70c2a4dec69f9575117a356c0f38051007e025c8a1811100be01840768811102e1fc410a940d1a09085601f838683f303fc30d81b70c2a4dec0b18d3f2aea22f46ad81e700a200fc04b91430222017c0fc8811102e1fc410a8d05070f369c0978ce6842b017c03080ed281907e60f3806103f209e4a5a417d902620fc1a941638c3606dc30a937b01e2019430b83b502fa333465a861f070e330c3058215198e188c02a88e1197e058c6eb833f19661d4c65d8557033a1ce46298b5f083205446304163997e331c66180650e3e185465885790aaa058c0d18caf16a252fc0e6462381e205f410a8387198601940db83b5199a186c30a937b196a187c031806101da32dc31c85570c461994462881332e209e4b414623849a1a643518735199e65c4191835505ee0f1c3d44557998e333430a86170ea632ec39c8c72842b03c40be8387198601940db83b5199a186c30a937b196a187c01f80ed0c2e11643118557196e18e451a82148c47116403280f102fa0e1c66183e7036e0ed4666861b0c2a4dec65a861f007e018c076805302de021c1208cb70c72188c43783fe8c47079c03095a08c170194078817d070e330c1f381b7076a333430d861526f632d430f803f00c603b425b860b00a6188c22c816f010e0ffc1208867196e21ccae54623807e05f430d81b70c2a4dec0788cb5070e182c25b8cc300ca0ed4666861f0c460cfc65b95cb10ea19de409959a8c4703c40be8cc700ca06dc1da8ccd0c3618549bd8cb50c3e1d4c65d87391609182e25b80f1198601940db83b5199a187c38f86151962182c22c8cc70af21554574460b81e232c403283e7036e0ed4666861f00c6182c66385552c2e106a305c0f100ca06dc03080ed0aae32dcae5863910f2208c9c5455780aa08521c3c1b701da0d5c226836d09b2504c02b806507f21c7c9d4803f0e3e15dc10ad1d518ed07b626e836c82fb05f4b33806507f2))) (q (ReplayFast.packedGroup 6 0x28ec14492ed13510af603980790cbe11f428d803f0a121d943c1921f0f4e398402290510902010c7c68e010daa00742d687190d621d6400088b911961bdc37e864d0c3e18cc51d89bd057a3a7238cc5090d6200040218045121a242445c87bf0dee1bf4305876f0c9a0be41c486332e3a26f417e89a4803b00742ab465b8b6a1424836401d803a0104022854b0afe197cacb855b0cb661f438c8a108cb7243c3e0944c803b197c3588041008a00742ab959713d661fc4f689090b621efc408876e803b0104022801d0ab6565c2ab401d808a00fc25684fb008642ac32f86b10082155cacb865b302e193400e465b8cbe235446987bf211261f442298751421007602280410aae565c039865f000201dc01f8079095a146423884b30d9a0c7c34784b7008642ac03a801d0ed2245c393865b0c9e19744c5864521ca137471a8f911f023b7c7c48e9701f20124b3293cf032e054c78c491780e6000403b831f0086289c4de89a50b620bf47bf476980e6197c0008077063e00fc3b48917144e26f44d285b105fa390a48bc65f00e600fc02287270c9e187c4c58e5921ca19123b4c65f0eca1e0c03987690e4e193c30f898b0c8a439448b498b943223c45144917808a1eb482a47698cbe1b5450a8a27134a1cc414491088cbf487c58987230e5200044e186e3122e010c02292690ed223dc32690890c661e240588a370b92197c502498984be644248bc917000201cc03b89f3134e0c8c02190ab146e1c9c41f8001138600fc15690d3071246cc4e649178002010402189c313e642ac51b833913ba0e24c6c82fb0752245a423c38f108d261e8cb88332ffd24b685f90890ba20ec49cb4927921a22e4c0b4917869a488a471c043008a1b1431a48e1a1161e3a462c6d50df121e613883b9285121d601f8043008a3df471e8fcf05121ddc7d9485b8daa51f2422ca3730fa2852000d21f000120de17c91268fff012c9e7460b8e4e49a22adc5c90b862842010c4650b664a9a000c07700f2156c30e867b00021ffc2ad860b0e4a0084394807500e60104022807700f2016c9ef89f10ca246bc48588a90e7647bc2bf923913d5205602592788fff2054010860b0ab601d4039807700f2016c3ff8a2a906b427c8589482904309c49ab9185044a5a8488348158042156c30585c312ca1ffe35c86d50cb21424a1e97f48e734614553460b800227d40108557145a16b42e1846516261b5428492a7143e149490988ad1156454484498110bfb1c3c8cb455b8ab6000401087830eb201cc01f8043008a01e42fe8a3b13ea610431a87a70d5a1b1c589851b0ffe26a22fec0210e52156c000878300e600fc021804500f2182cc2086350f4e155c35686c70a3616b439c89f7134627cc39193110daa4eac47e88f705f222a4844923f0e7617f4bfa47398eb200fc02180450e721da452387ff8daa14247308f8d20a2380437b848104fa5b423b4c7290082011439192ff11fa23dc45491870e7647bc2bf85470a3a1494c088a108e7326ac4d392ff0daa1424a48460b8ab6000401089ef146e1b5435985090dee234c8448a270b865fd22adc043008a19343198a3b146e19549ef8a3281631734a41400180421e0c2ad87ab0042156c02190ab00021934058860b147a19449ef8a448c17008400080b1008642ac39c8769008642ac3054769804219343b486b70ca247fc9ef8a008ed300844ff87ff23fd1ce6058864d008642ac30585b125c6197c50a8a3726721954519465f8c9a19643288a1d26722c2a305ca2b0cb2289a058c64d0ab6010c8558a3b14921c9c058998d14864ce450f88f1145902c62ad8a49008642ac51d86b7141247fc516400192da010c03b8079215619ec4b280431f2600fc734855b12ea008436a872908fa0ae439183cf0aae16b4bff93ab11fa0a0c07c8233062222a441b88350e7a20548f280010161156e03a8041008a01e42ad455780ea010402280790aad156e2dc85578a96514c2a44021804225f21f5c557096504661428f8080430084bc987b88043487c03a80410086011403c8021108a0fac29285990a9616b408c8a1f141228b4c2c88a312024b8451d90ab0b75046601088450e4601040228075243e01e41f585250b32152c2d687390086156c4fc89fb0b7e49844f490ab0231156e2ad85bd2eee182a2adc021108a0fac28e85250082011403a921f00f216642a585ad0e461ce402181190c6618d432686ad0ed24434c638a2a87d70084422921f0e7201d4020804500f2151c2a4857f0b3216b4bba8995130e1c8c305987b1325046642d97770b7a5dd408c89ff142a160cc3d8a3682331d5c30692e111fa23dc44888a9230e20844fc89fb0b061cb428f91ef274223642ae88e30cbe19441f581590232156a410d2e111fe22e435b983f104228aa42dc995131a261c4c885b10d6e4b8447f88b9307e264a010d841243e1ce4010898d145a27ec51397751422160c396983b145500863dc9841243e1bbc3b080750082006c010804500f25dd42cc842b0a96151c2d685b90a3a1c7c23d96552eee1dcc2de92b10d56094c00f893d0eb611a490186d71142461cbe888ab1476285461a96b4803f007400d801f00422c4c5038a1d146e28fc2c1910a908b487c39c80750082011403c899714162924bba85991446152c2c1872d0b8e16b45238043008a) (q (ReplayFast.packedGroup 6 0x115e21b845680eb11e403a49f187226502410c3b91041001e144800693df08acb15452b81e25982211c52b084527b60779866875b0eb4b8449eb8d6a51ea4f4c2332b49279eb2e91608fa31d5c3e849e38d2e4a7a4eec7591e652766392930c93ab1d6cbad49d38d6a51fa4e8c3e12ea9273e22d90e2939b00f4af149cb80aa55e200dc6b32e85001624396730fae02bc00280110035272607f8ce8938b27145938b42938b27141c68391163d271659a838f1641270e4e1904b034e3b2a4e1c1ab03523ae24dfc3d71ff926f61e386ef264526ee0a8858f0bd2462a4c6c3c904de087c4c682f6936b0d2c1a181272d9926ce36490ea935f066c74049ad83323d2a4d5c179266a46ea4d4d7f5245a3e124d3c5250b1e15124d2c68f0d2a13ca4d1c16702ca1cfa4d0d2a10e8a4a524cfd26f24b623ca4cec259071e63bc3b5499b85360aa44ccc4ed09ce1aaa4cbc1c902a52656160822d2811264e04880f1033e1fac3ef8803272617040c0499182da263eace8720931b5c6c0e3834a911b223446e498b8002440c8c94989896612c44c2c4531307041c28c497d8002582244cc037113125d60cc813e90d72c1c58e8ac1162a5b1c54b441b8fca21ac0668011083525b61f3843707fd259621f803d01fe05943e3495d806e03bc3de4955ac3e55642a5494d89ba03924a2d7db0be124f6292920e926b15d42bc81510be5248e03f807d0cf1247e39686d708321954460c63b1182133a48bc0010ce6212a471c0e10de20efc94c487580021bc4214864b307a63f4110916d0a5a05342be484588b2505241fc0f72c1920461ae8b752d4a5c34b6197608f731abc396858329011dc6396858328b9197e36b88b9111613fc963456d88c61b5c267455b8b6a2c722abc50924de16fc8c388ab2d6913de35a825505fa0a32241c02d0062064a1b6c3e12009076e1f0819b21f9057622083fa81bf027c0c9407980764d8a03bc15d027d01d613980df015101ce340876e808b0de4092834a8087461c85f90c48083000404391d5049e1d3a00fc001021a212c8ea874e803b00040299204803700f4243843f25490006c6c801d0036279c3b0921f13c6007c30e807900821c44395872d000227644e8839f0c2e4ac4373856d0f45010691483891022007c39386b700821dc447e88a9243e0d3400d89e3003a279c408801f0e4e4a3439f89d90b06436429289d08083487c2ab4001a4520e2400d8041139200044d7825f1022007cc62836e803f006c02089c90036011400f92ed13a9007e00d89a103b6487c408838f0ab6006c40889d513c61c8c4ee876b0db20bf424188fe80372044020800100e626b41c698d9069a487c4e2801f137a48ac47e88a9251a26fc27b801b00ee01e433d87b10cbd007e408836d0082000403989ad071a010c022863525da1ab400f80752b690db6020800100e626b427b801b008601141d18983243e0db44de86350d1e1ec4bd2436d902201cc0008041135a487c4e298d9069a13dc1d189832d4626d41c686b7245623f4454928d137e436428e94691375076e4088043008a1ab431a81da80e7259403992290712487c408883f06da0104022899f139a273c97695b5139623fc45c96c080e70c141d08811071a20fc03a876b0e1660b485f885f00e50db613c804100360db203ac90310c601ce1f1834d31b1010600e897d243e01040218339072a0e244088757000201d4039807700f21ee494e895d29ee247c4b68965127a25344a282550e461b64234987922b224d447189548aaf16b42ab401f800264d400f89a69023006c4ba47698d660b1416391952fba234a2d4c51f0b511c661de83428037006c914403f9f7e39241448f82803713dc00d87a50e31006e00d984100ee01e490f867a8037487c00d401f8002204200dc4f700020e6c90a865f3082006c4f189af13aa55344ee89a105fa3fda00dc4f700020e6c32f80733082006c3dc87690d321bb407394012e52435c2de851d003e00fc408d935060a267201fc00107364854c208955007e25b23b4c4f72f4a1ee232fd1c92e3e0cecc6c46338a5e4dda27bc01d12f900fe32c8ff6803b487c4b284f70ab600fcb63801d3082255227bc03f0e5213dc48688b9003a61042ad86e313ba275435786590df20bf432f89a089ef156c37197c32fce5ee44c283af139225744e8922513a500fe03b8079003a610433d855b13c62c4c51d83a90c66290c01f97c331521cc450f93391412175c516403f803a00fc27b89ce807f2c4c2ad89e3060a0074c208a3b000201cc03b832300860114357890d11725e24c5f88290c1a097cc0d865f245226a41c48775007e0a42319c6af07521b8c8d4913922d5120e45c8043008a5df431986ad2d9112062448fcc807f118401f80450eee12cc49a8483090221d200ec01d12e91c663bb85568cbf0004039807707360c8cb8e455b8002248a15ec3af1311007600e88f72112197cc3f8041008a25144a695970b865fd44b6401d857a00742d6865f0d621b5402192e10ab6243445c87192156255238cc001008601144d989ef0c664bb432697e51345156e0228041057a197c00e85ad25c25ffc39187192b2e1c0c2ad91968e33010c4fa90ab14750af600e85ad0cbe1ac43b2878300e600fc021804500f211f428d8509243e1e9c7c68e61057a23fc97f860b0ede) (ReplayFast.packedGroup 6 0x348622d85189a3b103423e8d5c9a33041c028817512f9345609296cc9787044caef4045a29e4d5c13883c70dde0d0c1a582ef05ee01140b6810517865a32689ce8703423c1a685c6f130d5340e0cc81a11d1933fe348877a99f707340e880e10bd933e6082808699ef014c02a834899eb0154122808699db15941a34ceb921a62a208cce5102320a041448e448233046471a4ce9a7de41c2673c50909fa2b7a634c28917cf187c53b4be397ce14242828be298bf3d7c7b886f51ef52d6e36a8c6896ab2d542e885cb0b8a317a5aacb4f16b616fc5aa4b4f8b92170c5a74c4d8c0217fc8334c47989a311a5a3c5cd0b8617445a34cdbabb257bc0c94cd99e2606847474c47988e47ca66bc3972c7d1d9e34087090ece168a66ad6a521ee4872669c3b10ba205e49544ccfa1ee4c9a665c35d0e9d238617c88e099831c842a183f900c9153e396912111524cbc31d854f0e7532fe3928871252d32ee58b850915a932e635985090e0111fe36a825906160e941c595b3177e4ec4469847e996f23dcc9948218dd609c41dc822526ae2084b74809f05ed32d61c88259275932ce8e499570e9d32c604192f2995f092c128833699471c9c92f4c9f8d661424c1a4c9b8d8244aa648c6bd105649ba646c44107fd318e3d6874c98bb17242e18c5c884b08942124c5989b217b262bc2832ad1312607b81b6932b0f644ca95d481f300dc07c87cc980b03ecb064beb8e52170c3c448358b9a20d2464c60f083223225e8c5c326fd2f2e3d295b0859b1b5c28282cc9787582c842815297832a941c78b069773045c0d68180974b2ee418582fd17492ee65fe82fb17712e8e47a85c325852cc63988aea86c31cc43978361323a2baa1b0c72f14bd003e2e188f50f1a1e3c4519348801b08b4a0487e3019600340078360884b1ba4325842501c20f1417b827304de00d40a5973e91eb170c487878d0b86243c3c787310b86243cc548bc316161b8447a8adf230a2bb247ac5c3121e2f0cc548b0b0dc21b8c34387310e22185c4278bc7178205242f38b3111ea51845d14b538ace17b25a5cb4b0712170c48798a91786213c58591830f1a1e3c9cb87310dc62e8c56f882115052d2e5a985ad121e170c5e198a91616460c3c6878f0e621a14371861716962e8c8a79461178d2d2e2e189ab16950dc638b837096a7170c487935331522c4a5a5c61716962f045e381490bce2cc25a5c22516a646145e58b4a96a72d4c5e5c3c52d492e8e5d18beb230a2fba5e1c6db31fd2efe12c86d506165f24b6f495b8742256a5b2c16931392d262928574964f097c1c686d9060a1ac4984884d11fe60b4501c70b31e1256e1c6976c870f16f42e285c1070e256c373944b14ae16f4373944b0c2e5c6c2e285bf029229624adc5bd070e17042e285bf12b65a8c52f495b92b65c6c6248bbf1692280c60283c92896647434c8aa718aa2d345938c56969b0e842d8838d01e90e1e1c385c316212cce11f9750870f0e1c2e185c115c92c9e3af8151323a6374b9581d0920716ec6fb4387870e16f42e18b69057205242df8af28cff42dcb0143ad9fe21ddc7de42238ebe47f20a4c6e92eb245a42149339044609141d685750e3a14b423c92d509f2116c083808717a64fa40a486c50cf515d699c9169048a088c21486e92eb22c9c2ba980b029e05bc5168b8f09f10eb60a88902870f17042e285c30b7e16f41d6867f0dd25d641c38bcb166645a421481510446240ec7e852d0af90e1e374975927be421c1129185084a2d541e2838701c25a844f984f504ce245a33fc5c10b8a170c6268b4d178612f61e28151269d0eb65e88c6316ca61c462c42cd8c125e1437b40f58cfe097c3ab86b10db20c143b788ff11ee240c41888b9119642fc4319647059a5dfcbc4973b075a0f8c07a84bd04625d12645c2fd2df132263ad9850880f101c09b803487ef28ac1fb4c87806e00ec01e80391dba38ac2528eda990b1ac49b9987e98e71a042d14c6988ca4a9a630c6db2449314e04c818a891f00dc01e84630d6613fc24747c58f8a451c89f4c1d8d8e09ac1ca970f041242b4b7f4c09a5fe46c49804bf38e66106436e85d308d2147c8e684ce8003000495d4bcf8002369a5c7c00123ad2dae00091da96a30004cb54b43800263a259ac0012c492c9e0009370884f00042134a4980025dc2523c001215d2916000919a948700048ea484b8002212a51fc001288528f600092da9477000496c466f800219ba51bc00126d514b6000852c946700048764a3180024932517c00124910fd600083f48af700042bd4a2d800245b2239c00108e528ae0009178945300048a14a278002439a512c00121bd00d60008034810f00040434a238ec6063a240ca2309023f7c2438fce8903122c2404a239c8638fc2428e3c943f5d741ad4a1d9ca60a0c7c34a198e4e47d250ac2f52b75284e37786e7044d28460008459238d283e0d3920c941b16fc85a432187420c82505c03b2f7927ae36c89ea9393013c4e4499d8d7e26720edc16503b50dde07b8376836f045c0db4a09809e4f2a503c75722b1281601d91dc9403179cc5d49ff8e4a4c1a4fec75b315d1f4639387d093c71a9c4f148758bce21d22b6c4ff0ad9155e2d7855693f71d8c97349f988b653124fbc6bf262527d611593bc93e71bc4c58498d8dde26324a6c1071299)))) (q (q (ReplayFast.packedGroup 6 0x3c1a7e8d7971d0e2d727bbc3d907c2400a613c45d0cf6598c04092049843309caa98c209e9b4acc8b04f15a7e25baa748c6731d212e7632c8b9c9e1b10bcc4b4e3f81fa38fa753c4590a9257ac1f54e9185ea46dc2cc4b7796ee41aa726c3e12011391e1f0830b1c990dde1bb880a96573f447538e4696432cac17e8b209a6734cc0cc819f1e9934ce78a81a51eed324e72c90ed1d222fd637a8f0c96ef1804302907c96db11641f542ad80ca0ab46498d6b1afa31a46994b6396e60c141858b6d16e2155c5bb4b5f8a0a14245fa4b5d96c62d7c32a8b5ca40b113c92a4f479e8e068c81d4b6185e643ca5abcb6116be2d5c5ae85b1293147f6ab985eb2a812d8e32c8b62a3f716bc2da8b58a3eb37e42fd8dfca3e71a5cc604f2b82b2059479551b181223fc2802c12b1451309e32c8c269d23401474850b1ae363d14b5195729e8b040c04b90b127653c367868199033e3d127dac04b236139ce0d48e729f4f3ed47fc83df1f4d3dbe33c867104965e0223bc6ed09ea13c423b842e9e1b3dbc0d28f0ca21303f488451ebab5a0c728f4cf07033e3c9a8eec199034606947b34eed87c20f647764ed182be3b42772c15923d2078a771cee507ae3b8a8edc3f900ca0a9c155829d0c5e0fbc35551d786160c1402e51d58116068487e80cb10160bf4a7c51cd807a1f2c3eb848b2bda004495251c7811600dc3e580cf0fae0bf40564ea7acca3a9a7dac3dd07c23ed28ddc0651bf2122c8d9c03b0c3e110ca7140cf92ba1f7c06751b1809a012473a4eb180aa09040434e799d6239e28d4c27107820bda79ecea903423ca2736c1991e5139066ae8e4099d318043038fe8941f283c75c81a11e7931366268ce89cd739ac73651a580725472225c16708953c3e78781a31ec9442e6c3946aa1db43b43cb910aa33710fc1ff519581fe3f9220ace61082a3b0a67cc05119f1464e02a808692cb08f44b24e6b833606647354e8d8e8a1ec2743ce871d1a069c0d18e72a31742143d65183a30641cc21e9058a307111c21c905e835f06bc9e651798e924c742cc516d9d524ee47245161a16a5e2a71fc0f701fe38fa712c0f701fe03c4712515f9f4e0f5c7e04d29887a34a28accf171e923a14a648f40a1c711647758ea91c923ca4b1b81a10fe23e043ec90e3196145360d081a51d49451eadd8b35325614627d6cfad07ae3f228a1cec303423d22768c16502b23b42895c2f11fde18047ef42f18c0a17ec7f041f1866e1c8451581ef03e20bc288fc0510206021a885ce591a25442607880ff1d454406880979b1fcd440630386031fbd43e6123824d066d388e07b80f11c4543b67438d12a1cf3bac7948e491c86022c75450e388fa58b2380c8b90dff1c0433e86fea1bf1ac43919974a1a73fcc5d5c6051fc92dce5d5830b060a2dca1f5c3eb0a35427e34986a509613bbe915872727312e961828b7696df0c2c1828b6e97032e945b6830517012ebe17e8bae9d5718ac19b4e4d9dde3934755909f1e553abe77a8f311c9e427c75750cf85f2433a1adc23906b5433e1ef9246a1971bacbac50c59ee206647a44ecfa74a635c51547dd87c2402a050c051014207c4515435b82c21f741ad4e6d9cda0684767507784e62ec4178506f8ec250c4a1d506ba0d617ec8375065a0ca18143039076a0cb41ac3019064932b05644ca4e7f8336580a5f3c0491cfd0a0e1418be68c4b1894b0150b78e921ec285ad2b908560fcc2a450b1aeee039a857cf5103423b3284fc08b1c8540160d481a11e9926560d189949fe303343ef99849f9f3c147c08f509f9b01bc10549a782821ec43d687530b2e269c7dec7612b993ece16280ca9f33042c28d4f938fda25927c8c5b115fd3e36239866e9efb17242df8afe9e673df4799400b82be576c2c587f1001621b41fd4f8983324db27c2c1a51f0316642a693b69eff113c2b5816f0b313df63af87610f5931462e28c509e67381c3008e1c9e331e5c3d54ef18d221a8425740fb81f61ef43e587df0fae580c27e80ae9dbf3e641168fae8197078c8f580ca9dbb5bf486686c501393b6e0b78b349d2f055cab1955706a53a3678581a11d153a1e0ce819b033239f2006c2c300193a0e2b287209cb3066c0cc819f1d05394654d8a5302f22ada722ca61011e294a721d30b015938d60d6936c891338d42448e65090a396a244c4870912414a71ad0511cc2122c8364c2b9d5213047ed44c3b25a130c25f8ebc943b08d411c8f82800b10fc002403f807e30ac50e4bbb98960c145dd4e2b8d66097c36c83051aa9226e2e0858311366162706cab11c172ad49378ab69c130f7c1f08ff89bcb170c5734de18eba097c36c96d12efd377e55885af156d377620180349bb31afc12a875708d21b946ec88cb114223fc90187092621376638987072219375e41993109b9b141436b84690b62133c8d897fe9b972af46e3cabf156a2adc2ab8ab0933f2a345438a891516267c5484db38a3e4a1cc2c4da78caa447a4d5c5c50b5e11944d54b6b96d627ea6cdc6b31172220424698310ded36562399134908f09644234d8f8b5e58b26bac6eb2641358e14893b9059d358635f99129aab1d6c28484650dfa23548a8982321252e3e0288b8e9aa75c6c3d74d4f848e0a7c1924d398d421a642794d31807254f2695d31d2d8534a640d88732b31349608584532c1d) (q (ReplayFast.packedGroup 6 0x5b8a14ac24f19f107fe14a86ed064207fc14d835702e604c42cc844f274613c423895fc86af0a6c3b082950dda0bd40ff814121d10a6e0ff8321052a1d842ca829b0a7e41bc2388bb32bea0d5c858992a88ef077c4e6429b86420a5437685970b2a07fc3b08141053602e423886cd01761aac13484770a6228ac5d9806f00a2451a23bc549093a42c491a429b86420a5437687a302823ddc3a485950e8a07fc3b08f992a6257f427a84770d2a1aa423c95dd017e042414d958903de28b41e48129192644ac529928d1c110a6e0ff82950b2a3e6437683212bfa13d423c874508ee1aa4a9881410ec20a9c253829a83ff3eb414a81ff0a7e4a3c190859520df1d84afa82a98c32185c350842f055107fe7d68141052a1d840ff84710d9a46ea0ffc74903fe0cd2154c6ed23b507fe14a814106421bb43d185950e8a1d84b51943f03fe211414f82a5052e4e1c35584f108ee11e41f7805705371524b5d8a2a83ff16543a28295287e1d243b081ff00ae00242a492510a52577419b82a9053607bc51b41ff864216543a282950dda41bc0ff8ba723b750e4c4b41ff80a20504a1f86ed0ec2476c23c83ef0a9207fc515506f8e8a5e2c14a83210e92165c0a086ed0f4641bc2ca84f109f24464add8ba700d650fc1f785492ea628aa874c7b10d961e0404e829d21d202fa7f1d28d25390c861908fac934f298c52a8a5b0aae2962190c2950bd61e5c37687610e8a1d243d291f51fc64a5c19096c306890c860a089a7285a459ca17818f06414a5e7f187a50e9216543a282950ec23e64afe9297257757d4954d4fb1a714a5e3cb85eb134e0d12947c4712d713f8e14a85eb1fc65b0c3cb8b74a51b142452a4fe38e923f8c94693469fc747d43d287490e8a0a542f587970b7a1bb43b08fe3252e49e44d3928f09c24c8c95486cd22ce4854190ce87122a293c5328a5314ba0c8452852a989f615fc94e8e8702524a7e0c793bf21514a3e9168baf08f7328c23d8ff899472ae455b8ab51582328c5584fe38ec23f8c94795f49fc71e943a48745052a17ac3cb8fe2a53b296c52a983914c947d63a286150ec24f4c4f24dc99ff2292e55b8ac130722ac223dc6051f550a5623d8797052a3eb43a485950ec2292c6e4853f23e937262ca876102824f4c28886cd0a3201aca078549096614a45d3847303de0d0a525c47b052a3eb42cb85950ec2292c6e4853f252e4a6434886a30d4212ac15795312bfa52fcc469797179e080c05a95d8a53314cc86b4dc99f5a1d245258334976702e405d9638949711ec3cb82951f5a1d243a28761176614fcafa86910d461a84aa584ab026e0cc415880e324260064032803d1ae6364c6628dc902ca01245254bb39f5a1d244e58fad0b2a11ec3cb82950b2e1d242f78b7500a6071c0878343010e08fc19b447b9f5a16543b0847b0a7e2ecc8fac511281e1b3425986a12be92ece14a8fad0e8a4a645d991f4a5331d84afa847aa52f49e4afa528f8d461a4419882b0a3774f4c259447b9f5a1d2419a8fad0e9211ec4e5c2a7066d11ee8dd879502820a547d685970b2a1d844e5829b05521aac390820303fe149c294853108f61464288806b08e546ee4e58fad0f46080c0ff8a132d49272e90e8fac852b3eb43a4876123761e5c3c9928f252e57d4b4a8295139604dc61b8344a52f3eb48dd87970f264a3c9938761052e0a8cafa89cb026e30dc5ba4f2ba4263caa61bd421186e28ba947cfad0e920cd4946c29f066d46ee7d6859523764a34993853f249e1d84afa9695095a484c8fa42b58d221a8c15a528d9f5a46ec9a352879d620d228ddcfad0e921d84943853324b631dcafa4f2b9bfe00646508d3f1e5646ea943cfad053e48727f1c9a716e92cae30a95f4933f484c4cf8b2b1fc549e634886a3056549a60908192a4c30f0c0c6525bb1aa5b0a5bbc1cf16ed4956a4687b0a0d7484c835524d94be19545315249ac7202fa91fca5f14ba296452b89ff14c548b634a92fca4531a3cbeb52238786075261ec6590caa30f290fc3550f6148563b0978ea427339c2828ac4a41f544ca74520d889e10c28edc29b25dd3ffe9e984ac9f5b56bc3d84f7782de41ba5bbd01316ed3db69ac968b0b313d4e3388f531f5a39427aecf771f59129e14e84a723b53d5e1f083d91ffd3d5629890d6975f1b342584743895a12045688acd158e2b2c4ff8ac48e831d04381874288f712b423d80a3021e57625d2c2592a6d2e2e5c5830b175d2e2e5d28b8a9ea73d747aa8fa11ea53c9617682f300aa1aa4137827307ed3bf651684f2983316bc60c4e5f9d823bf472f8f6d1e8602447214ee7877a0d12751cee71eae3a8c71a8f24974f1a54bab4b6f96de2e9c17e8b82a4131d848dbc3f90a62019439043f787ee00d2804c7452c252ece3028bb29ff340247ff83d31ff13eae7d586f51eed3e861eb8c209ddb1d148764b2ba0760b047d043ad96560eb215fc27b057e0172771d94318ff43fcaed416182c24fd263cceed1dc531d663c8c7f18e9162e0af858aa34305948d04e99809e01340248e98a33f05644e65161853e0c72876c45d233d41f694a845d1edd38b601c803d006e38b25b0c7210d462d82809cc2103ba2d72804c3d707ba404a5f3c04f17cd30460768c111c45400e2b382f521c93c8e50a85e50a213c1e783819d03323c8a783cf550346) (ReplayFast.packedGroup 6 0x2d8c590438388e2463a1abc0a11a3e1ec472381411eee07fc74882f50f2e1bb43b0835703e213a4bc58383291a590c9134383ab82139c74887b10eea12c48fd41f182820bcc176827300aa07c21abc7b10f2e1bb43b0835709d22f4cbc589e30d861b243ba83831b962d8c9078f5286af3a1c52980e90c0a0d5a751cef10e4137263b08dc89c8f5a8c0504e3796f216c45b94d33ab821bb427a923508f2030a680c64f14f12ece23886c909612dde2a48ecf0c6900360ad800c88bf4ee475242d9afd64872074cf5722bd02a623a80a8814307fc05095c105b214cc074925b08be0264090818d2446064a22fc2d90a66436416c853301d2496c0ff80a12b82117cbcb857f16ee1d0c93290131a6648fa5bbc1ff0142117c17a80c4933f3ffc52947439dda58ba16cc0e90142117ca7281ff05ea0314866802d2bfe49540ff82f5018a433423a80292c7a570416c8747165a463c99b978b165a4cdc0a08f7716ed0b660e7906f03a503a622f80a103fe0bd406294e50f2e17bc92a82f5219a031423a963d2b8207340b7859908aa1d1c25586c90f61028622f94e50e8602844cf80e8821f33d4173810e814303a429990d9241a0cb419880a12d8614f422f8a150ec22cb45d995f52a42542c90c8f2a81d303a468092b308be28540ff85991d2205d47d640e99a021b9c95980a108be03a42f78747107642d419d864a81d3340437392b30142117c0ff85ef10761d1c85a80e90c960b6418e40e99a02117c0508a151c7e17bc30b8f7705ea1ec41cb971b01d2063c9098dcb1c8e3a8a680c45f03fe2cb471b8d010a5e3d343d8907d17613d36680845f0e8d34060508e370bde2ecc22f8a150f6241f46804e378a62115471b90d68143028422f82f5329a1d0e90484ad1de21cda050c0a10e86267a61bc1592399267e22f853d0a661ec43c0869121ad1d0e050853331aa02840b9832d08be166403881370a661d843908c3729d902863a180a108be1ec44cf91b50f01267e29798d48e87028422f82f5142a07fc3d88e91133e05d419590090b325c6c1e4912925665ebc19f8742933f0f244cf4d01a41e41aa4cfc45f01422cb43d183431f560cda050c0a10f261e5c22f8b2d142a07fc3b087b1133e14bca248bb1b09e186c1058338933f3a443c096430d2e309c19c96f321ee627c3a1d20f133d028668081410f261e5c22f8a1503fe1d842bf87b11d221dd41cb92150142484c7a68175065645e49e9912925661d0c907903b07b2372a050cb2f2012309c0b781410f261e5c3b081cd1eaa152431a80a117623b3a7a6c7611e9a47ee0a091fb244f372c9078f5ca3f74f4c83e51f5aa160d1a8f4d3df241d451e5328a5714c6295439192b69f5b484c7d38dca88bf1d842ca845f1f5a14fc29e9147281e476eafa91bb8d221a8425551479f5a14f429f845f0ec244aeafa8fcd8d221a842594fad83fe1d243d2845f1f5a3f3419a85950ec239e43d1868f0d3a1a6439093d30a5e12cca0784aa9f9b3f349a34fff861629327fccfa717e53f367d687a503fe5c141ce4bf395762adc5598bf315692d465a887209f5b1e5c7d68d1e9bbb11cc6ee83f69d1b14145594dc98e8a1d243d287971f9a0cd268fc7970ec207fc3a287490f4a3f349a34c9382823ffa22fc74503fe1d842888d1f2daa0314ae080c32dfa01f4016802b005257fc6e485331d1a496c0e78c932426294cafa845f1bfd3a3629f87452f161e5c3c98f25044e5a9273cc3790739347e6e485331a3e496c28887a50e9207fc2bf8e8d1ff2484c8958fa7063a0b7c8c483cb1cf2295452c8a6514b627148fd8c909ff307fc3a287490f4a3724299853d1a3e496c2888761073a57d486c918906624834ac295211e55347e0ff87490f4a37243cb91470a2215fc9098ff92255327664e8d1ea28f1d841ce95f50d463eb48a0512b94962ad42df8ab6a1e70c1417e8a6c9b93561c3d281ff073a0ef40ff8dc90e8a1d843d1868f0d324f4c3168cd49b931e5c7d687a50b7637227e6c39d1f9a43a635191409b931d840ff87450e921e943cb81411f9a16f4288857f242637227e6c39d31ca45049bb93d3066e1a5c51e862d1f9942c63b0812924c25e3a802c71f200941be0b7943a9f7b49347ae8a5297cf012c5f34f119a063c425facd3317ea33927d6d42116e93eae0f78a1299cb47a40d281991eb52db65b684ac93a30a94913435793a23eac80341ff83fe0d5c67281ff0a5e5f342dd4f7782de3ef2786d42319990d5e1ab874929de07fa1abc1ff06ae14f43a489ca9d1b634c3d1435783fe14bc86c835699cb16e43d8435783fe14bc1ab97cd0f610d5e0ff835719bb14f49a34bb38e8a2cba596c08516590d5e0ff853d0eee0d5c14f921d0f610d5e5d981ff0eee14ec297853d0ec20d5c23e86cd0f623a3485b85950b2e38243d190d70c321a842178337095e080c5c7914700d603b466e83c925e133760328a2f146204441a08d4d1d3233740af984d27ee110c6f64cdd80ca339466e81651399382634c8720976707fc3bb8bb30b2a1ec25d9cbb303fe1ddc2dd84710a761b34257850f0f2e14f43d890b70b2e0cdc10191ed010d2ece3c9879703fe14bc3b08bb327e21464927810705ea4c8c3a4872121e60d0a5d9c1ff0a7614bc3b083570d9a12bc350872086af34040ff43218c321a84786429b8d8e))) (q (q (ReplayFast.packedGroup 6 0x1d84093852f1a3f4a0c2dd49afacaa16ec99f831c824f049c017874f01d2347cbed833d0b2e1dfc2ca874f049a33e4a0a89af1e57299432d8a549a3f03a4017877f0b2a049ca0a98851e49049e017859501d21d84093853d0a5e2ec479596590a225f6c68f87209e5700bc093852f0ec230c43904dc998be06648628c910dea3d425d8c5bb1e561df2093c02f0e9e165407485bd0afe1dfc09397db067a3724b2c8bb09b931dfc7734127b10a144477340e9824e03a46e44fbd9c9239a437a8e60824f049c01780e9142a2cb46e892989f5b3eb47b481a31e2d3eb60ce92ac824f03a40938dc9965a0bd46e44f5780e201b42cc4127824e03a450a852f005e2cb46e890d69ea7317c7718e5f9cbe3baa093c0e9165a0bd46e481269e9b1dec795c68f2f493c9664e8d32824f00bc09380e9142a1dec36592a1184e3c947768dcb03ba296c2d78a549e4b3bb4b2a8b7721a5397e78286f51dfd2cbe0cd8eb8824f03a417a802f165e397c09342d9993a26b47f1412781d20bd4add8141005e049c64e82d920d9397e3cc95bb02821d84c4281c903960f0c1ce82791cbe02fc155809c9cbf38fc9098c9d1cbd2cbe17a95bb005e47245978ee7993a3bb2074c0e90a7a3b9a791c1591cca47547644f118472468a773c0e9005e1d847734eeda0da3fcc37a90809dcf57d4767c6911d5f1dec755cc9d1c293a9e15196fc97a72f4c74981a11e2d3a8ec5f8ff6824f569c09390d69cdb1bbc9904e47860a591a6e8c6170c2a65546184dc9805e4f126b5c3e1319534ce909906c8a2b14546ae4d139d2638cc8ea8f1697a7066c0cc8e849703344c0cd81991ced2dde5b985af170103a62cb8595005e2f4c02880e91337041402042d9935a4a32074c99b17a62ddc270802f01d2186c30a8c3131ce1d2c19b40e981d2266c3b094051eee00bc9a0839d25420b625e9c0e90ec200bc2ca8b772fb62f4c68fc71f2552146c7cc8dd100d61d3c19e8a3097a71d84a02857f005e16f40748f7717a64a844cd82d986ba0b62681c31d1947458c1ce4b63873a5ed49bb861716c5324e1f08ef4992339b47af49c5a1ce0f8475749ad935a3dd24cdc0e913363ddc1aa85bb0281266e017876113360d5436589c493372ddc07485bd0ec215fc2dd814117a6266c90e4bd38b762ec67f189af993a3c4468189ae96ef03a42f74b63986232bc33a4b35805e5f6a595c58b1dd503a61e480e8964319ac04340e981d200bc3ce86990d3e1a3c3b0847b138b50143bd447ba2820e721d6c2b11f560d2a074c3ad05ca0f242cb85950e9600bcc4285110afe4724bfe8041242603a45f943ad85ca1d2c017807d079232cc190c20924390b960178cca8553324c297853b1d4502860508a4d0d7e29920ffca5d014207c632c8a628143298c52d8a5903ae2992017ce4703e25b0c01781310e920284773818e81431d840f8802f026211640508e470a665b0c37681ff05ca0aa428783210946570496b90cd21d64462154c2a921ad0b963d2874908b205cc376857f0b7a1e5c2708e871fc6143c94387610a660b9474389c5073a116419092d728060bccabe8b211ad50c86299853d0a7e3f3486b402f83e20c8405085331c8e1bb40909231005e2f540c68a2d013e4364c4984f286431d8405083ad0dda07c40b983210b324e8c35086951c8e0bd45968b3509e25c6c5e9432183e202841d685330b2a0c821d6c1f10a7a391cb618761075a1ec4596847b0f02135634895f488f71d84afa832d23e90eb63b081f10a7a14fc8ed81ff0f4a1d840f885330f2e0b941ce8749165616f405086cf2576139c1d691eb1b1a328a1d6c1ff0ec207c429e879702e6402459587a50a660b941ce87490b7a11ea172d1410d464dda0f8ce4705ca07c405086ed22ea063a190c7610e42436419042e581421bb40ff8761075a1e9417a82e5142a11c436485b902821aac96b8f5509650b960ff83ad0f4a2cb417a8e4703e2028426a82e508ba2cbcb0998f30cf605d45b1852f21b12d8e3618d330dda1d845b180751d562dda5b1cbd330520d1a26ac6ed1eee3dfc35084ee85cb07fc1d687a5165a1354297853b0eee0b9226ac1ff014207c469983ad176605040ff80a103e234cc1d687a51d22391c3b08dcb2e362d8c9e9848103ba29521d6c7b103fe0eb41ce9346875b02840f8970686af16c464841f183e202840ff8761075a13541ab87a505ea3c8cb1e86c90b7212cc0a093d293c716c452d43ad83e20284723818f0f2e1bb43b08357075a1ddc3b98999031a04a435190a89333027c954965c875b59040c743579c8e07c40c795c5216e3b9a0f8c1ff03e20d5c6e487b10b723c8a1abc1f108b2028427084d909aa391c3cb86ed03fe1d840a08d1f0f620bd47488f230b321b240b781750d564b5c75383570816309a1abce872f163ef20f8cd1f03e214bc29d874706ae4364597435783fe2cb43d882e5a52a2ec20f8c0a11a3e1ec459681ff1d220bd43cb8e470dda1d840a08f7703e205d48bc984f2012481403892b308aa0d2c294929521ee0ce41c4877505ca087c79282e914550b963d892950f2e1bb425b876117a6089c74384f31fa200ac23890cd13c60eb20f8c0a11a3e1ec472381411eee07fc74882f50f2e1bb43b08357184e2cbc36183831d9e07c4274899905ca192a767cbd31d0e372c94680e893c7) (ReplayFast.packedGroup 6 0x52349ed9364893b0504251849d219a152438e809c97f32fe42d78c130c9e30525fccbf90c9e2fea791d473150d08161029418975b2eb437e4e098d5e1ad453b4d018a122ac2622cd0114ed310608392928ceb19d40cc819f1e9d00be704802e86bf311462040e9813249a2017c02f01d20d7a77ac45d2dc619c276dc45d23a1269e0d481a51d09130e261992f325906b60d689a69d2303f47714e2393862d72704c02f01d2473a6e8c7ff02c23cc268eca151235344e8ec81fc98a71ac43598ad297e71ac4b2698f0949703f47114a15a29a5c2c79349e79e463d2a4d2c15f02b23b524ccc443087a413a3ccc15f02ca3bd2367ce590ceb3c5c0d28f7886fb48849c1435f8afe4b440478bf2832b144479240e9805e1d84074837d024214f40ca8a4b0a7e14cc1af853f0242026429e82f51eae04c4924963d297e5bec34a8d132e1a5fba1afc0990b2a0d7ca07988503190d7e8dd96fb26ee1e740e18c52832b065450a80e906fa04840b9835f240a4d9c2f586ed02421d844d2899903190d7e074802f1a3a1a643ce81c30bdd0b969bb818e832b03a41be81210ec206541af95f4832b06543b0802f01d20df433a8e090d9e37443cc812105ca185c4f346758a7a135626a877a85cb0b9470485950cea092c3a5833301d237440ca8e789c130df42998761289137461be8533005e1d84704879c9a3b4a641be4d138d9a279a659cf2903463f2a59fcc9d0b7634ca319d0af1e7a1bd48a1437d81d2292c017863308b2503cc4286ed0f3a3e64250876102823e64251940306fa2cfa613c0f101ee389a608c48b1c912cd660c8f28949703a45258c11166930669b68eea966b2cd4525c633005e03a43b085eb038614443ce83ad8d324f4c390852f1d19065601780e90c6606543a583ad18225f6a1d6c5eb038614449f890ad19650656017874f0b2e18cc22c80e928420eb4525810d049a0c8caec95ef22c60652525c02f01d218cc22c9421075a5f6c52592f124f1292e01780e90c661164a1083ad0ec2306499f87210a6214bc27d857f0bde4a3c2de8fe303ba292a60cc63308b203a40179421075a4bc4bed43ad8bd6070c288924f27e21e74366869f075930061bc8334935f30646004633935e18cc0748c11877a063a4d7cb350c67304407481c3135e00bc04c879d0d321d846138129201218cc0c94c278f3a1a647aa49af982203a401781c3135d3046074802f03861e7434c8761280a00bc07481c30f3a1a3c3bd85eb1e492f9e37a905096db0a8c6814b2dae2e29ac1c88aac8e6f39a47828d1d1ef51986366829d0d550556238967882573e8c7fb410387ae3eba074c0e9020617bc3b08b6d025604c429f853d257646eca1784ac82572db47ab82f501d2040c2f784710dda1d8439b8459200616640b78155094253742518141219e14a4095415596da1cdc22c859902de03a408185ef09c23d5c3b08a311d2205520ffcd130332357471840a1a5ca02820aac73708b203a408185ef09c22db460887611eae16640b78a3120062f9c0ba8155005e495c87181ff133e39acc658239245e0f848d286b1157e2adc55a866103ad07fe2cc816f165a17bc23886ed005e495c3b086cd215a1aac61392b103fe43d47fc4a318e3e28c239bd06b16da03a408185ef08e21bb4017900b165a374427982f51db64aa45e9873702062db407485ef005e495c1c181ff83fe297435b8a649ba31d84a1791fd05be3742748cf6d285a3a42835c0e90ec20aa25b6c0e9020617bc01787610b2a2db4b61906b09c257d485b94e114a653f470f50cfa806027496b826907ed42decc59950a0fb14fc895506b8a6614f429f91bb21ad2db62cb859501d2040c2f7802f20d61364270850f216e143c23886ed0ec22db425084a302820274355939b268d2db628784710dda1d842cb859516da41f285bc053010e332c125921ca0fb02a483e874f06c6021c85ac93103ba246a83eccf5195e41f432590f10d5541f6a6c9004982303f46084b6d8d2e1a8c9e987210a5e2db2835d06b268d41be2939630975f1b345d7853b095d41ae074802f24ae1d84154934106ba40ee4e5839ca017040c59a5009adf61e727ffc6cd056511567348f051aba3dea081c3c901d2040c017879d29ce11540b781750689115634c859908aa1cdcb7d4fd19ea23ca437a8f489f473e5c31c8fda9d1b1a3cc0e41038b2a17ac081851901d21d84746853f0a7a476a746c103005e0f247464f7780de3772746c5970b2a5ff40438ccb0e96092c19b4bf39d1a2fca081c07d005e03a4665874b020607243ce8cb321563eac1a14103805e03a47e8807d0b2e2e3c0e58103135f4fec3ce49a79fca3e8c8058f491d860036079800c85b34ee473241ad9d863dc40d68f48824f483c5cf40e9824e0b644d78a1501d200bc2dd89a721861df499f8c270d223a447bb8dc89ff350fc857971f241d347e16f91ca9763433c92383dd1f5d26be01780e90efe0b640938c9d205e3dd44d38dcb033a06641ee90491e960cf480742d9824e17ac50a80e9005e2ec47fc4127824e14bc074802f0ec2347a093c02f024e03a43bf85bd0afe26bcb6182d8935f049c01780e90efe16f42bf81411eee0b62093c0e9005e62142888127135e3fe63bf8f249fa30f240e64127805e6214093874b31461444074857f24263fe2093c02f01d2)) (q (ReplayFast.packedGroup 6 0x3d4a5bbd05f2b72415a3ccc0ad0a4a140ea6e8548894f570414e95bc892f44248078ff307c23bcc40487df138e41b4780900f1fe61e6424b80390472140c8d144979eea4e4c76440dfb24202b43af80df0a4a16342c787af0bd2125c29f95f521b235ec7b785fb2a5d125e2c787af0bd21634292875f0a9205048958f452b82125c37684a685e303f407f8fde83b717ec72682f081bf02b40528459281e076c7cc40ad815a2ddc06f8bd117f202b45bb8ba689ab1d7c26a4bd18b1e1ec45d3c75f0b1e14fc2c695f50c2e3dbca9794eb2a1d2dde05680a501be56ec288806b020e179c0e7811f0ad628bcafa84038d361a9427c40df815a037c29f8fcd0a4a1a9a1f7c6930d4a12ca06fc75f20f902b60568e3f014a0ddc2c7858d0a4a037c5bb84030bce0fba5bbc197193a28068078ff307c240221f7d2a10ef615241f7868f001213ba201c0a50b1a163c1bb80ad01be06543af81412639037e292819708fa12b492b94410806272c74886f50e6e18ac5b140ad86ee050405687610bd262143cd851127a63a32056c0a506ee1634292819701be144428d84b701da041c5008c9d015928060a0984e81bf163c29281970afe11f492b94411396280425b80df01c22d4455b8abf15862f4455c4b5186da0c141cf8f55151d037e06f9051200528064e5914321e2037c80189c50ad248ca4e5ce491dd635747af44838bce13c42b581ce86ef14942c781410623435c3d741db8b1e076c26e87af0bce42140e295be83b7179c0e7856b32561eba0c2d1df107d02b67ba8ec91fe61e6405640df94963dd4764900f1fe63994b06818503b503660e6856903a5029605281bf01b2570418881212e1a037a188c9cb2b8109d69078fce81b3029404f805101b204840c9852516a1036605281b91da2457c0df97a70382065c59a836d01fa078c40587ed219e036487a80e121cd03660cb8b3501fa078c40587ed219e47942c7858d0b22149413c827501b2602c18895bb0c023dda188c47d288202cc3388c211cd109d659a91431eee2d7c37a862b1f9d02968af80a504ea495c3bd82ab2da909d6052809904ea179c18881210326413c3b184f526390c4613a85e7014a163c2c6915f06224f047cc8ee709e210a449143118bce457c2c7858d0b2214940cb944108e22804338831109e23bb42b58ff886231494a208471140219c42f384b7032e042cb7a849d04f2136cc9295bf010e06ec114920f1fee3b348268f5d062109d605280990b1a503c13a81210a7e064c1ca84ab018509d6052827506ed0c46162831086ef272cb6a42758b1a0294a0783770a4a02642c7859122be120c02981bb024a15ac6ee879f032609d45b182a7017607cc8788fe2890707541bc903a86ef029404c858f0b1a1644292915f032e50842b38b6320760a9c14e80bb030e07cc7fc8eec814b457c052875f24ae4a843bd868f0d221a5424183770bce13e2241c525001257d42a44377a2be02943bd86910ebe57d42c6915f014a4a8492b85250a921034288877b0d961a3c8e784831a660de48928b76814b457c05283770a4a2e9c2f381d506f23df45fccc9d1c2e3854afa4377a2be02940a88a4b0bce12dc0cb854d1da219fc85789c503c6202c3f685fb219d02962c6915f014a17a4bd392d106f206ecadf8483085902961bb852522be02945d3c05316a23df475586a6814b0ddc198853f0242163c5fc915f03aa0de40c980a51cf24bb41588ba70d261444a5586711dcd0dde5fc915f032e43c483f8f031cce3fd49198c9d328a11f41bb4bf98b1e14948af91d50a7e1a9c30b86151c2a531cbf68fcd17f147565259421032e2cd44e2900313cd0c4607980d123ee0c4233fce651e023b247a5867f11cd473e9098fe4a2db3f94615916ca36b52e41f0805d1c9d040e1b681031f9545e679493b71dd5457e89581bf03720d128a6c58f0f5d450e083994c8ac713c427a8562a257163c88cd7290f5d13d6350869909e92d463b18b509de7650c0f181651de5000e0018144974f1b345d384b2a1eb2dec2e18b72a1e343c457285c315b143c62e085cd15fd439e56185cd15653ece0458fb2976b2d7c1828bb4a1c717ec8384be7a0ae2f9c7e94bb981222ee2867cf032c6e3d3a857c5fb1fe941ae9dc8ecc815b02449c98ff10fc20c2c1f091e5015a393a828d4b907c24ee47274eff98be576c72f4e919dfe3dc43ee8e90a09f0264b7a83950325402e6c18d872be940267808ee31ee9400e55b85b115812716525830b13893fe63028f769ea73bb48848f5321a618143ee46a7866257d49bb86930d4e6032330c661219931be62e8c6e9fc741c49f98ff4893b0504a6e849d0a921c743304fa39d964ee473342d985b23b227bbceff26da3d220f9d0ab19ea4cdc0f98f769efb048429f8fcd032657d405386930965001607b80049af7185c7b78c3d9bfa35ec37a8e1886bf30f41af4d75a25e44e446247438c32185c35086993129125e3ba875f2bfa570424b8743053a35d4875954085df1a3c34b82ee9edb4cdc33c86350d265aaa7aaca952d5a2a62315c6cd095a4fb431582b09e5b2b5436a8ad315aa2b44358963a9e4f2b0c55b85d515692dc6182830b16e13c9618c8317010d37966f28f7d15e537967be8de4982b05940ac8f2c982729945338a630d625ec2255d1bb2bea1a4c35284aa97f7) (ReplayFast.packedGroup 6 0x484c871412799ee1e62061cf7f0ad216341c4857f0a9a030ca078f99096e4ce423e926509560e0c43a942f024d125e9078e2087072d5c5ae908320be3dec84095b90b3630845ac41f1934e62220cacf031f023d3a061c5252542495c061800909aa152206fc4e1228500c6052803114464c72018c0a501be0e0c2c780310ad207c40548195092e4a84256cc9d0faa3caa0cac03101be0e0c2c780a9032a15943af92a12d5619c206fc03103e2037a1c1c58f006207c42b280a9014a037c2568383092d12b6a2a90d70ce21984b5540df81523bb42b480de895704949b44403895a427c9e941f18b1e00c47bf85690aca07c428895bb020e100c39041f18b1e02a40188f7f02de1164052805303e2042ca6e940f010e0fbc4c4824b21550fbe25b847d0a9a499499c901316ed07c623e80a9006215a42c78f7f0186159405286a7053a51044c481f0853b159417241f188aa404c99c92d10539030e92b85110afa56ea060d3a71d5100c605280310a0600c405280a90b1e030406181f10a7e0e24795867517a616f494c95fd09123cb20f8c0310ebe57d2061c031018214fc2554031818207c401880a501523cac0618c9d031e41b41bc91231a01030e64e89ac806307c4060858f01524a842c685250ef6152434786cb081a002401680310066030c71f83ef1dda397c7e891830c0a012c089984d1fca08ec83943efa66e19c4122842683e31494a2085910b1a163c05480a501820fbc24b8e5f1fa24ce47c0901303e2068c0c783792099125e99b85cf0ce10fbe29294410b2216342c780a9014a030492b847d07de288c0c78379092e4f541a244979dda397c7e896371f02400c3f88633034632cc18587d9285e560472b43ef8152029492b81f1266e4f541228b630c564ecc5e981ad0c0a125a0f8cdc903e10306052858f015213bc06083ef193a385cafa43ef818202941f78503944657d21f7c0c10b1e11640b9853f014a02a4281850f07de128c3168bd59dea33d48b4462d896e15343169339241e38847a88f7b285e267e9d38ecc87df14fc1f745038182116429f940f07df0fbcafa40c18b1e149405480a509de0304a208989133e164422c8503031e2f5450781f097ab0dec22c9143020e138c949916724e25bcc513833683e329740f88fce818311647cc95bb020e3274060499f8b1e1494a208989014a02a49788502931319c499b93f10b9f09148b445038a4a140c292944108fa1154907933921ae0a762f9829c8afb1dec083960689df1d7cafa92a108b214942c892570a2256ec2a4807d020e103433d8bd52672404c5cf8fce83e7317c6e4819f0ad23f8a054c0a503e61a642c787af0f620d54054960b0f4615a42778397031d13be0a086170c2a19c43508691026e267c74380e32286262490990131e8d02a60f981410b1a163c3d883550f5e029430b86150ce21a64350879725e2267c05480d509de15ac5fa40d58e3e1e5cc9281410b1a04dc514857d2b763e6406a8a2e8afb01941fc8fcd01c642dc2db992a81531c7c30b86150ce21a8c30c842d0afa2f3c05485cf187902a68a1940f015214424cfc6170c2a19c45ae899f1af934663b08e828b9f17142e78ad899ef17142e88afe99a7149486b4b4384de2d0a645c2412295112e0af844a98a31d6cbb94c218d6e3bba5fcc5b119a52f4635a8c8a88ff1acc23f497582b225d25a8c6b1306d2576024895c89eb4aa427a423f847e3eaa4c5ccf713152d1e36c9308948b03c4cc8401f88b2007a500c3c51489230636e88c0913303dc44c46658b8a19924f3c6d324cd06ce7e58f5f03663fd243acd2f033e38723ead07f033e3dd23ccca5b0b86299a39bcea1034e068c73b40c19e964ad406046618be6135e3ea8e1c894f0c2c7f2449da4663fd2211cb4718a10dde657808686235c547e34149813a1982056c3a330d10296052832d014a02b4188837702910c461bb91430a4a041cadd94411a324ce421184e309ae163c2c68175032e152424e920f1f9e06e439b41f38b1e149418840ad815a163c88c81498282163c2c68525014a065c0f9814925164f54a5592a12882327470b41f38a9a15a487d8cf3276e34420a4ceed01bf17ec7f140ad814a149406f85030159037e0a0858f0b1a149494593d52882146c288806b0bce21d40a440ad814a163c88c80df032e07cc64e80c1067a02b20f9c0a50a4a163c0a09119032e11f4a2082f103e60a72178c4b72672483c8358e68853b149486b931d21e238720f9c58f0b1a05d40cb85670ad23f3c907931d0d36191206fc52524ae4a843bd85110a921a3c34a85e7001213e2056ca4b209239947808ff31d92448c05640c1949639947f98ec923ae279a056c15f1f65029606080ad01be02940f980c10a7e037c25584d517f107ce29f858f0b1a1644292810b1f321254a0784a30bce0bc404b911f09ba570486a945120160a742be811f038a2f3c0f9836d094e4ce46108e2085e3179c0e7856b080613e434c931c81831e6406f80a5032e03041788a008183037c3cc858f0b1a164405680c116a22eac8018ba7832e0db464981c51f020f847984b51a4ae57f2060c0a501be1e642c7858d0afe03040cb8bab1ea6149464e94410ce219ecc66824516c6400c8708b5081831e642c7858d0a4a037c05680a5032e495c950877b0a920aac060807d266e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21d439044a78a4a11742dc8b63175e1a941544377a426129a0f9c6710d8a3bd2060c5250b1e061422e803103e6030428d8511124607fec0585bb0ebe43ea060c0311312164429e854d08fa42ac319832b1496272c76880c11cd635ac0ff40c19da203020f9c58f030a149401881d908ba15a40f9851b0a2215d449141f39a32262429d853d08fa1b140f9850f095507660c2845d0062163c29e81d9282614941bb862bb09e16ea1bbc5910a4a11742dc8b63054e02ec855867b00de0dda28ac9a50fbe1fdc8ac813f11ce045c76c41d9806214ec29281510b1e061422e81d9093b09441958f6c83b314ec2c8845d0a7a1a6c315854d032e076471f849d138a03f45d3849d9da2065c2a6849d03c6129c40487f70a2a121c79f8f811df107667948f5f1c920764775469b88fa12720ecc1d91fc918ce29d8989093e51445c7462d820e56ea2becf6b2c1a3972277cf3f1e363c7c21f8a04893b3b440cb854d093a03062778f291c923d7c07b80c089df03f4277857d03c60f8472780c11ec113be07e8ed51e2e3cc4718960d07c21a9a24ec1970a9a12742b384ee8b9f239c09f81171dad15f640487f711ce04fc31681171c51145671788e71c6113be7688197094e145427781cb22da0c2c18291b489df0db463c84ef1e51127676884a70a2a180424e45159c7e129c0f1880910161fdc8f285151daa18b4717451591ce3c5c6028e308a07484c7f287dd14a513be72481d91ebd129e71f8e611e923f942818f7088af21cc20f41f38ad615a40f943ad9cb233640d28e72861b026451196ee83e7136cae1905520ba10dc7818ff51cce41747bc804f06190616018858f030a1f941d684a70a2212dcadd810701da065c29d84590a7a504c2a681f31efe115a0f9c031030a1f941d684a70b761de43af85110bce12dcadd810701da065c29d84590a7a504c2a6862b03aa0de40f98456894f0eb40cb80310a4a1f940c2853d0a9a05442538d110e41129e22c84a6832b43c40ca44a789de45e21d6c52500621f942c7818508b2504c1d695bb0a2203b408384b72672129c28a82e520262e7a28ac0310a76164429e8b5d0a9a1f542b58fce894f14ec94a85ba875b149417280310b1e061422c94130a7a1f942538f7f0759136e2b488751d050eb6932847d08aa191434d83ac894f061422c80310b1e504c29e87e50a4a11f4932853b09b61454525854d094e1b3c2b385f32562115680984548a2b4ce480982e508a9136e8a184dd07dd07ce26d978e830b06140a88185032e00c429e85910b1a163c3f28e5f1f023f420c2c0310a7a14940c285cf0ad21f947f185152bfa0b9472f8c5f03e63bfc08a8993251a3b0a28ac7e51f7a00c429e8e5f0b9e14940c2858f1c7e0b940af80391efe317c0f9928d0a2a18cc8394185830a0544018858f030a3dfc29e85690aca1f9417281f30af906163f2847d006215347e887e90ace061425285cf032e14f472f88e723062f9c3fc886907f60f9c82c905f0dea3f6a2e7c0310fd215843f2858d0b2214f417285ce830b1fa43f2847d006225d429e81970a9a3f4472f88e70fee20243fc91e51f7a38fcac09945030a58b418581c11d5125d601887e51f7a1fa42b0847d0a7a0b9472f8d5d18bd1fa63f2858f00623f8c7e8858d0b2214f47c28e5e8fcb163c3a380308f33239c20d87fc8cc3013c3e3806910d221ec33044578faa1e647248fdb1fa6115c75447d59cd2417c82b84571d991e66716899904761e643ea815f1c5e3be4738845788ae022c3f480cc8fab271c3e590c90f7a1f8c43980cd08ae3aea3ccc9c71df6397475e815f238d0c360af8899107e0c34353d1e510166512330c3e727d6107a319d18304761bd482c804f23460f643ee833d207915f672f815f00723f8c23e857d094a2f9c9f18fe301fa18cc23e823b0dea578c82c457da306397c0af80391f7a38fc319857d27c518ce30090728afb08ec37a9059009e18cc8d144ef81fa056423e94130afa39a478288e70ff218b48f284ee8afb08ec07e81590096504c23e849b0afa38bc77c862d088643f4319c30b226d15f611d80fd02b2239c3ff87f90fee110c8f288091cb613be059830b21f9129e25384ef02b2030431681e30afa3d7a316c80910161fdc8f295e5027d18aeadd8511020e179c0e745cf9cbe173c07e91948b9f3f442a681f311ce1fdc40487fd0fca05640258c5f006206140f18fbd0b9e57f488f84a504522f9c3ff9629088641ca2e7c5cf1fca3aa428293928b9f0c3418287ff0a56142c76140c18a060302277cf17134a13ba253ce311c9238cc0ac811712ea1ff43fb87e51012078c18683051c5e39a43ff852b087a389c2538e5c8183045c4ba87f923ca20fc23e95bb0a22041c25b80c08afb0c34182830b1ef63b643ff805d087a3a4c2538f6a8a07056408b89750ff21fdc8f288092ad20c2c0f144ef907e479440587d30fbe1f5c01b81e31ea23ca411d93e5060a3d044f68e85094f13748a141858a9a07cc62f81851fa2056408b813f0ff21fdc8f288092ad2129c0f141859fa2056408b8185027d076647381858a120612054c11712e9029690084f0806300c405480a50b1e076226ac06507f2503c7e6851083b333fc03286150c2e360c70a97ed047600645ae8c750bf607642da8e1b139a159c6f744ab88ba16445ea43839a66) (q (ReplayFast.packedGroup 6 0x304a060c0b30b1e1ec4ad880a501760e24278856b03e2049c60940bd9d923d2c9d38f7480830414028935922c25a2c18e8295054a01044e840a5816602ec01885e7018202948c580e101ba0c7405e80d90b7607fa06cc471175d030601880b30bce065c05d80c1020a03840e2954519164d64b45831d049e45a42c782050f6209d429e81fe818300c405985e70176120c060814d263a16ec26b40c18f5a1d842b140b3806216342c880c103a203040c985690062163c3d880bb0166283c2de87b10afe451c2f9879d16da4fea059c0c125e203040c985690b7a163c3d8857f17a6451c2c787b1032615a401880c10ace02ec2a6847d0be61d846818b6d2bea09e405940c18326159c018858f0f6216442c685e90182014408295950396102414a8cf908f6091c18b94b3054a0bc2060c193032e159c2b480310b1e1ec405d854d01820a7406c81950b76327470b95f5052d065629293fb26ee0e741528baf0d4a5e3a060c0310b1e1ec405d819501822cfa0cac2a3332a0efc1ce40c18176100c292853b01821c820c9c5910b1a00c40c9819503a3014468f959524e60b520cac1930b1e1ec41c4819525e207420cac1930b1e1ec41c4819503a31e7c4e195c3182506560c9858f0f6202ec0ca85bb095906560c980310b1e1ec42c8858d017615340ca8109054652d4c2f99951d6200b4127926d300e10b414d84c305b106569fd879b03fe16442c7858d0a7a0a6c0f88194832700c42c885250b1a064c028810503a222d4b46984b03ab3c949bb839c83a300c42c8858d032633e4123822900a204145218eb1052a56542c787b10176075475382e12f4e074423d856b054a3c9432482f180821bccb4042e1820a0b7c0e2831d01ce5064016840d193a16ec732906d20a6305400241d5ab2a041402881d508f60a8c5d78f2508ea039a0eac10505be0c74cca82f101cd064e05d858f0f6200c4b9a814d070600c4b9a80bb0b760536c32852505c207549bb814d073a064c178c475175d0b86c328e79175e1a9498e42d5a3960aae792847a853717cc74184db053502ce5e98e250a2a1f4c059857c853b619406c40b3882a02cc21c85051c5e38c43cc8e26852f3b2482d906d098219fa0ffd93f0c0a438a0ecc6b1227a1e1a06fc6b1233102ee0188459249e505423880bb01be1b240ec960b03e7453492b41d98ebe043464581d906460c741268297073207cc4e883cd2b7a137cc8381ce83b30b5417086aa81bf02ec0188459249e0e240ec960b0f5a07fc14e85bd01be283c2c78c12853b07fc0188459249e076405d8389053a1164927960b0f5a505423884fb05f215fc50782ab0b1e3b6c9328e2316ae1bfcc4c922e85d7164c00f42ab88521ba427c41ff8062116492781d90176179c14e81d483b300c422c9415249e11c40ec87ad0bca07cc18e9189073907660188459249e04346459169017612dca0a854d03fe07642c78edb24ca4bc480982aa85b349940f88b5d25e20aae7a8899f1ef507fe0188459249e04346459169017650542f381ff053b1374adf41ff8062163c76d92650bce065c23e81cf30ca0bc20ecc2df2416138cae3965281871ac4b26878681771594c27803102de014c50882470ad652cc4258459282a11f492781d92c161eb40ff82ab0176163c06190ab053a1152155c03108b2493cb0587ad02de014c2b5810d1096290ca0a849b0e9e0fba0ffc03108b2493c0ec960b0f5a05bc0298a11048e15aca59884b0ad2505423884b708fa04340cb983d063a0a9414b82a3008256f40ff8fa30bf60b620ffc03108b2505492784710ad615a4c1e831d05460a940cb816f00a62844123884b08fa126c318858f05e101065218d9f1ba63884020862f1f4107662b5856900621164a0a924f08e2076418e81f302a20f343b18e8283e71d84ad8879513a1076616f90c0817757d42c79265092d00c601880bb0b1e1d1a0c2c4590b2600043a740bb806202ec0c28c3108b214f4a09806503b2387c65589c10886343c9ff8cf083b302ec0c28c3100621164a098065007a14ec34c86a10a9a15a42db853d287211f46c18e1f19e237bc07e89c11332057c33041ad8c2a185c90797ec830b00c405d853b0d22185c2c78ef4821f3ebc7948e971dd502ee018858f0e8e00c40c2858f0176043c29d81d90a4a1174a09853d0a9a0c340cb81ac83b34f04b6a807d05560a9c31a9336835b4ddc29d809908fa064cb95910b022204946718d111c0e378c07e81450096056421f87f90ffa21a43e684010452187499b410f806206142c7852526ee18ac018853b0a7a16e4253839d25da2622060c6930d4a12ba05dc7e501761494c2785bb006102ee018853b0b2214940c2845d0182504c0ec858f0a7a16b42a685b9095207cc0878b6304f20a9c05d80b92156321c67a8bd501ca19ec9ea81ad1f6a44245e9822903fe3b4428584ef0f7a1fdc2e788e719250a6eae18e1c83ff271c8848ed10452092c1228c87308a06b2087c5691efe4c549d984db0986295a060c58f030a117401885250a76127401881850b1e030422e853d0a76149414d84ab00620614060853d094e14940ff859108ba15341bb90c50cea32445e98b5f0ace2ed41b682eb021e192a255c031030a163c0ec80c108ba14f4253853b0a4a12ac14dcf6f0ce20a6c5b144ab8ad214942ba85690a06) (ReplayFast.packedGroup 6 0x24471345158a2a3fba325ceb5019e3952324c649033a6412324cf67034e3a3a317c62f23ba3c4c0d58f0a8c6b04349f44633b23e3efc1e98fca8c6340c41ef8ff48c5f06740cc8f3a882b066c20a462b8336066473d4625977252a4ae745cf8b9e40541eb8ffa8b9f0f4c1ee90008b273cdc7874591811618922c6ca2b25ea00d22bec6672ae110761d9841c8aeb042c2ba9690863f29f42c18a7282ab093c5128155063d145e28b8ec48aeb4b5c9ec456381fe06da28bc6071d8114563018fe88a073fbc2ff8fe689df0ebc8f344db95522c541c78a7a85d7484c17544ab89b612aa276c6b10d6a29fa275c9273151139e08593c0890708941a444818906180c24044e581e23fc226dc5ff0bf640fa26bd14f080912b6ac683b107662a0a241c4810c0a40d2240d03f0c0e40da20ec723262d106e392873c88131b5428b85aa82330c2c240401180221024256878127b61a5c08c841b083a120c85483bf063a17fc30183df1fdd106e20d8cd6890710746f284d68837070cb2041198f021a5434793db291a590c5aa85f1284a107405e84d70906144427285431476436c0bb809f09b613e4226851b282a01f41058118817b02f420d44db8be210749ed84da89cb0024c3944db83ba180c1e98b2916462c9428f8ba289af41d41ef83dd017a3fa4cb8900c895b102400884ad0f021a5c1bf44ad881200445618b55156a52343988cd72c8205dc1cf878d121245446ef88db156d120e3c0948d0a221a543478bfb299a3e62204c011081252349ed8483155e12b454e85af08ca2aa436a92a7154112b65f88bed17ca2dfc36a987f0a1244e464d448380221e043bf87af0d5a4f6ca4684090906615420e85bd15fe2b5458b8a81197616bc1858e2b04b2407c6aa8fb91532316465886d310964af45884483874a120c25685c311ea228c4418ac70b5e1194935851d0a860fe4246850915d912b662d8c3908fe2e4a241c3a50e6217243c6890d121222e48a8848324de2b3c537976710b5120e5648af908fe29d2204c40917b62f645f0948d17ae120c5ee440995864f6ca4696430811121636a97f288132ac455a8409170e2e24241c5af16b5102612c8ab715722af4232840888ab1154241441d883a1212255d0410c06411a254cc8127d1129e1ae97eb264d0bc6c9b993c85af0b5c178449d8d7e32d224bcb2d153629b41c78ac0890b40942ff902c89074094303901e8837106c2ff860120c102f62fd80bc883b17ec20e44558c06181480e442984d200d220dd0690c0e41d2178d0790bfe41fa16bc5fb05e102f6301860520c5004616b87ad20f240bc05e85ff20fe17c40cb8ab715860044560441581e246c2201c469113a602216bc40305ae10542d887ad156e17ec17885f10b620e441c18a74882b2b0416b84150f5a0bc42f88b1506ca2e84541830507060c741f7c6031fd90e0eb8781c32e190bc6301907a85af0fbc16b82f10705105662e841518cd0bc620d8ac085af0bc416b8402883b180c81344158b7e31ba16bc7ad07de4cac16b44098c1a1abc84a42d795e217ec5608b1d0e620e943c6890b11523274b8b82d7215a160c583872528e10fbe1f7838307de102420a841b8f5a02f683c83d30c0e17fc824906d20fe31642f885ed20b6070c0e481cb096e3d2c2aa80bc882b1eb45f08bdb17b24b8c9958bde88130fbc204838d070510265618ab707de2fe43d680118b8641fc83c85ed02ce181c25b906d18b2138482d8ec9087603c47f881e300220244404880f116221cc20d8c6108390fbe2d88aa307de0e34201c7ad0803180c81543ef8b622ada1c1c7ad205d0dde3008605208d0c5e03291b3139a34f205cc0b91bb90c3656885af15f50bc655685b115450bae6738ace85c33f847cf82c120710b6673882c31dc10b5e6ab8afa85ab0194245848519410aae0a8829d878a0d2214dc7b131bd0a5e4d785b10b6a2fda0edc60503b509d613a81a303423ad213acf39034e3a02102c065088610dc6f641f384360d220eac02500460144029818d216e246a0e8d7eb066d06563d2916280e716c40394193878e2dd20c2c76f0ece1db206bc0d7264501ceb4b83a50b86003cc7689090b461efc039414d874260b206eca190d6e27f447f40d5a2a61db447b9187211223ea060c1f52439010611c91f8806300c402086170182163c76d80d501ba0d5418e9775029a1ddc30a8617202654420a6c355280d03763d881ac81ab1ebca7597ec8183010403283f90c2a1a4430b803108b204341da924f018256c4b0585e501ba0d545e58777063a0facbba986501aa2d74a918e1281bb00c422c924f01826484ad840c180621164a0a8041328e07cc1da806507f21eb4cb681ad076a185430b818505d6015c6b28a34808301043af931c817746b4ad640b3ac5a30bc4f640a580a2266a020c031016616342c785250b221ec406e80c100a20a5499c80a509da139c0ea8040814b00c42c8858d0182014429280a501760754b3740bb816600c42c8858d01820a5499c810500a203742c787b1014a02ec0a684e509d6010416b82aa829b163c3d8814d2ade12b20a6c58f0f6214ec1f785ba81830374059858f0f6256c40528389018216f42b48a0f18250376059858f0f6256c42928031014a037416f937707990376059858f0f6256c40528389018216f42b492f117a6))) (q (ReplayFast.packedGroup 6 0x660c0f587ff19dd005e00287490e96005c2c784590c2e1864c49820506b20cac0ba800124320064678858b1a59005e30b8619000a163cc49874b0e920cac03283f90c2a005c45b8a311aca65b45804017800a1d2c3a486990e3e1c6c30b861b18622c2c4b48d65067e090cb7b8b612a1a036c80240058e360d743a9806318ea27e4352805f000a0d743a98063185a005a031c71b0d4a0d743a98063076a017c35189f9048a1d44637869106620ac43bb839d0e321eb2031c35d0ea21ddc02f8005002f01941fc86a10d2203a461e40058e361a94002801706ba1d4c63a89f8802f001402f835d0ea6193400b824f29b20474b7882792afe006466087db10ae0ad40fa83552ab61a8c1c285ad0c2a04dc51780630726481c64c4183995622f4ae4411d86ba005c00286150c364dec1994063aa8a363200bc6a3000a0d743a986150d22186c00b82b31845005e002835d0ea6185430d8c2306ba0014abe801900be36ac3a986a30d220abc125801700c6214c09b80e3197610540cd8091019612dc0f182b918f6202461487df1ab253246ad4063845e08b46b3401780320d746d587531942019401e88532bd2331c5e7816b012e02d45128cbb19565f82002c05f06ba1d4c6d580650c2a185c00289f918de01bc11484a9003211f409b89cd145e018c0f68deb0bfe379a002c35d0ea21ddc02f87530d420014b78867f16d9004e08b8199027900161ae805f066236ac39a806518ce004cabf80051a7e364c6918d7318ae0f8450f401386ba1d4402f80130662319c00c8dab2b8254ec65d8ca100ca00f402487cb0fc61f3440385bd0eee16b43518853033602449c9839d08f60d941cf8797030605fc5b48b4b08d204748de401380be0d741988c67003216b46d586a30d2209e415880ab2a7616f409b80e319763284032803d00921f2c3f187c710261f3440388531482066c04881fd03ee563c9c986210026005c0f486e503024a94522915a998f34143038d0681d303a4a9d4c99960e2a941c68ab8948329046a0428380ca185464c8d37050636f2662d58307be368a661c5ef078617b2660c0652ace55ac6914cbb998a181c6634cb580ca0fe4348861b04925a1a5b0c33b16c1319e6339827046634d2655c04f0092330a650c065087e11046f94a318e36015445e833f14610ece1d483b314a5324e3e3886912d9322e70886011bf1321e3bd91bb1d553206125995498eb092c1994c2d8c2a186c1aa8c228707059c44b40e9824230b49b4838301d1018e3a9806313f131be25098f498cf609c6b34c618a6e1c8262fd96d27ce29da62ec33f05ed316603283f90d421a4461ec4af0b7530e6038806f31e530be87b8342982f0724b614c158e4215bc1a24c138ade4dda602d03d0c0e41125fdc1c325e12fde162848096bb1c8c5ae4bf589c214425b6c5bb0d9a2db25f8d3750f2e4d4237ac6f51dbd2f9e0d3819d1d252f96270925c931326241a240a7814e0632249c49f09262e9a5f0c1a11d112f7e25094d097bb00c40174bdb88b6598a5ecca2b17712f5e877842c97ab1ca4a3b873e9797659c8544bb98816151a33dc67b1cc515e62bc80090a852ed6321994a8a9314942a44ba78ec65e8a5c5cb8b162519fe15188b70cfe617a001c04b101220343fb80030f9507e608381f8974305440c84b218cd22c825cfc7ad0eee52325bbc35516ed2e5627e939f0bfe40825c9c5c11b992e262e08dd896ff113428c4b7784d61b2c914922d0d552db62a084ae8f4317ac8c587a092eb1b244ba4b6baf0e419a5b1c2590eba5cc25afc5c70a0a5ad25aec6552ffe44ec5a84b5b8a0a226a5acd1ef03ae23ac340984296af19345a84b3f85fa030a594c7290e46261a593cb73182d2c963d7877c8813147c2044b2387e610ca525c5292d51292617d8b94946b5c3418e8fca89a71b7420c888b1186134cbef911a94470bf45d44a198d6a0bf412a8290940b1ad4185885b179a1934c5c49d1a6562dd42bf978c93970f14ba049c5a5365d22335d4750dfa02ac23098468c8f097c1d793b08c774d64425421d843a19ac323450784be0e8472344b98e461cea1eac6d30caa5d3c31d820d081e0f52212d0cb0849104e419936084c721340a6420f8c1e1d5c35887230caa1cacc7890df11fe23f446188b911525d3c31d86f72e921cec11684130a0e12e40b487c91196208c12f8263041d270e11296a4935f0824c9c40dd8c1a037206bc6eb01ad26b61d08b26911f223c5e649a7878629248c0937723da28aa4d2c30507c50dc61b8972e81eb0e8407a499f88d24454c2c499b8a4e4bd24ccc17722fd2626b7b834a92eb11c45b546a7877629248f686a6924f0e648bd465f8d66197a460c4191181239e97685412635236e1ce8cce9163195486f48758d621c8c36a98f126be23fc47e88c3115221d244ec4fb0dfd21d632a88e50aa21cea407c72325224d823f4c4fb0b722eca337c40b0cdd1f9645189010f0d1f76365877a8fab14f477b4799993a3fca067c049019d19d616282c91f2917e687486a6836f0f5c0db451581160b0c33a45038a0617e428a476783364ee237ac22f04723e5a379c24d2db91a9e35393768d9f01941fc8ef08d5b28ac2a246a7947a4502352c71f19811a6ea1b83388d2b020c6704693add665c433fc24f0ea519ee3038e608ceb08e49ee4661811a) (q (ReplayFast.packedGroup 6 0x5234b7e41fd823a076c30a861b06724dec62c40b5800206b405a405f821a017c0f6c459148504760f581ed0306090c1aa869103fa1df445380010c2a541c08e832f185d047630a82ad023a0a0c0318a6c848707b40f5818303fa14f4348877d0002541c00086150c2e0474aa7954683fb00043bb953483ef000430a861714ee66345ce8b9a83db07ac0ed83550002185430b867101d20ce20f5c183017207a600087b083b7060c05c80010e8d060e0009508823b560c6628d6e81d332d419a40e3874a2aaa002c6cf000201941fc86150c2e36bc0028dbd06be30fa06dca6514a20e3452940b9800254d2052d519162501066dc80650c2a38646538c691a89005e35186150d220ac4c618a7680030d748f08000800b019469b861f1b790006000835d002e0ccc00280a502e6091c50886150c364dec34880e90f0201043a286170c3202e469d84f50b1e165421687ad005e2bb455e8b0b15be10646c840b980ca0fe4aa586a10d2212cc64e8e131b2e37e46528d2702ca08f4243893711310296000835d01b50106000835d32b10006020806507f203a48dd8fcd0216001400b8001066a05cc22c86910f0255f419980a523c2021c114813701c6163c42186a3070a185c30c98930c3602e465582050e6a006424b811c814b55f403283f923763f340858459049624c40434001808201941fc80e923763f34085800508b21a6435186150c2e05d43a58001014a0d8c2bd89df13ae276c5c792410c9e54cc4d840a5800a1d2400b80a4823b019401e91f91b1503a600b8cdd000902d603283f90c2a65b45814041802e00140208749016a047419940b5800a01043a286170c32163cc4982050b2e16540748141002e1d24abe873500ca0fe4348861b00320ccc09b80b52f9e5a1c6a695c900fa03140c182d5159a1814cbe418380ca00f40f440b5a4f2080ca988087016a28a208ec4590d461854348861b2b763e6403e982e81d30014020853d0e92005c19a40419d9e010429e8004814b1c7c6e083df2215018e1408285191d010666580050e96018a00bc00500ca0fe434c86a10d461a4430b86190b1e624c00b8041023a05cc05291bb1f9a52bc22c82a31d62658cae0824d329a0c7427c82f7182e31da052c6170c3200142c798930082060cca3801700ca1a8475380a50e921d14422820501d2076c1aa87a5063a342c62385ed1bfa329c6cc8e192be225920edc005002e010405299471d4e1d144228c9d01d3019430a8df91a86384c652861f090e2b2a052c0171d9d01060ed8005014a13ec2c786150c2e03a402083550f4a2ae455d8abd14da2da46f286bb0c9e1b6ca6d4041800a076c020858f03d503a608e806507f2005c0748fcd014a001422c84d50a1e11f42c7817303b61d143a480410c2e1864c4994d703d60d54cb095c104520cc4655801903be0c5a0f5c7ad005e2c542d88af881d300142c780a508b2185c30c989303b61d141028749008201941fc86150d22186cadd8f990c5a01f40768cab01d20d54b438c6703d62ac455c8abb157a122c3278ca883d701940ef91cd1929076e0208005014a116400b86170c32163cc498065007a0fe430a86910ef6076c3a7817500020cac6a68c9d08fa00646f795e303be540a0edc0050b1e1d2c08e81db08fa185c30c98930662319c6f78065007a0064af181651b39076e00b86910ef603a664e8041802e185c30c80050b1e624c39a8065007a37a46bb8019009e10dc0ed874929aa01046cb40a5802e01941fc91bb01d2377c07480a500ca0fe4aa58019002e185c30c80050b1e624c39a803d1bd235dc709804f0476076c3a481e9a3f2365a0edc0171c2903a60528019002e185c30c80050b1e624c074874929aa535c0ed82d51382019423b945e83b700140748749002e535403283f92376163cafe8c9d09ea1e942f681da823b005c0a040e98d22005c03283f9190d029600b806507f246ec00286910e8a3aba00bc0050a7a16b41c48005002e029427d858f01d20ed43a787770f5a07ac08e40e981d21ddc00280a50b1e13ec2d68389023a07a40f5c02f15da16fc57c41e9871216b427d858f0eee379408ec57f0c2a04745b4802f16062c5430488f92455047630a90bd0c2e46bc5808aeb161e18243988727259503a600b8062814b005c05280db907a0cda052c0a5000a005c3a7858f0eee16b41c4861501d205dc06d802f16062c54576922b11ee461ca808af881d303a40fa8019014a001400b874f0b1e1ddc03283f92a9616b430a861701b600bc4b38b0b16062c545768abd0d6e1c9c9038d170ca604743a18af9141a2b7a08ec7970b1631e2074c017066d036e00b80a521461d3a052c0050d321d140f4811d014a1e6c5fd879c814b001422e874501b6163c2cb80a509ea17b407441e98c2a185c640411d802e00143a280db0c2e18642c79893030601947018d4919e234b46ce82351f265a9a074ce030c02386a06dc017000a1d14031d4c70e6a1c7c8858cf106b6367200bc0050c2a185c30c874902ea1d2c195801701b61164000858f2432624c10280632cce1d2c19587490d461a44158806507f2185462f40db802e00143a5832b0e9201941fc86a10c2a1a4430b861b0c32163cc4980db16022c0c6b28c312dee22f4c329679095e30d470140db80ca486c6a44063803e014c4b089590032) (ReplayFast.packedGroup 6 0x5f6a4acc6b1141923e63af8534918f1ebcb4c48bd8a6e0cd245bc4971b89229e3f389ec90eb21d41f08e3a911f16bc57f48759c720f6472548578dae231a42ac9990261214e34786c30eea627c19c48498e5621d2423c179149d10a61368428908b063c7bc8843aec62aba1adcac306b62ada317c67f16e9080e31781ab0405005e20c80168a0f017c0248506907b0e3415e4807875e606c386912e8fb71b6459f479b964e2dcc5cb46c18d661b0453d474f84be4cb438a8c888e8f5edc46947438e662302390cc1d15e9124ec8e8a9e80030004249471f8002334a38dc00118251b3e0008c148d77000463046ab80022e9a2bac0010ae9052600081488d4b0004b8042e580020b92351c00121611a8600091ea8d370004bc7469980024852348c0011b2919fe00095cc8caf000476e4653800241da324c0011a55191e00097ee8c7300044c74629800227ea310c0011315186e00098e28c330004afa46178002459a30ac001309d174e000965c8b6f0004a1642e980020ba229cc0010a710276000809c8b230004ade458b800256b2094c001025115c600085708a6b000498e4503800250ba27cc001283d13d600093f889ab000486b44a9800250c2243c001284d11de0008a3288af000429a41238002048a216c001220510260009134876b000487d439380021aaa1b1c6b1302d0d7e000946086b72af48aa8ab286b32084202421b8436464a1aac3e7083d091e1c682468667118c00d84ff10fa221426843198f1246bc59843178d621af4567431394be176c57b42d58e065ffa15accaf21350ace1598ab514b2622c56b42b38bc244fc52b42af874a2a8a121c243169d0ab6395834f0cae1cf2144d30511fd0a0e3958655111e5fe2140c33d1075082e4e2872b0415091e0218cb6824304849b3424593e64642121c5db0bc22b9a10ed163080902ee00081050175082e36997f6840b2dc45118b84840718bc0cf91dd1e1507f639498b483ef07dc0d5864883ef19240cf81a91d1507ae0f480ad07622a6a0f4ca53074a29420edc0010e4107560009376835b1b543708ade83070ea41d78a9a828300044c841318baa102208ec6e30c8d03ee2bf850281eb0e645f840d78632035a077c0ef0b2103a61c6884880e70e3403940058db20012065c0fd132902e61c58bbe816b1bac10e40a58b6644c48cb870308ca1c3cbe085a280cb012407d40638d663552030c0f10195017e1c680f480331cccb6d40178ba636ca003c6bf108d00161d0910e8003001c00086150c2e00144ac89710ca22582002c00700a600640008c3900ae0154002806507f234346f68159002e11f47e68a391399005e00380010e3600143528f570a9a005c61c806b0046019405f8ca9091624e200bc0011872015c102805300320154023800500ca00f46848d5f1bd2384c0ac823107ce18e422b87bc800f0004a758019000a01941fc805f23763f34085800708b211f400b800100c205cc0988087045217ec0c18e1929f615a46f6919f1a190186002814080bf017c00094ea80bf005c0038005028201840318019000204c4032805f1952122c49b85fb1c322114a7d85691afa08146868629186d017e02f969080c7001c002801710aa33fc64e4061802e060ca87405f86aa327200bc007000a0004032803d07f200640a081730306384c221801708fa46ec7e684590262042ca5f854d010e349c114805f1a12012c0ac92770151017e2a6800500ca15a42db8bcf1c2237a404b95b90996332200bc005000e05040b981831c26017c22c884500c2001402f80070306384c00b806300fa56ea031c00502821854348861b0c32082c09b8331147d018600c800500ca0fe408584e729a257f4b4880871a4e12dc66482790452080c0cd939332be344c6a14017800a01941fc995f002d017e00380051bf2060c709800100ca185430b8c8b29f6017c27e8487194a57f469c8add15c2194456d405f800a384c0008d70800f0184002c00500da01ac0388001014a017c03185990b7207542f39849000d018e031800480bf001402f80a5800230e402b80530e3e185430b99251eae376c5108a1714361944abb40638626000461c805700a6185430b894912e225644b086512aa9001e02880571a72000461c86150c2e25c44ac8961000e250202fc05f0002001478c91ec80bf00040028c390171001e3288f0c800b001400380a506aa017c00080419aa60c72003c0a500be1ddc1aa8063114e001c0c1800500ca0fe4348861b00825a1c042807d2a3d018e00380052a75001e29e800680831a8c34882b30c2a0ab4020828300c629dc03295770bfe65ba052c1e900bf001c002853d1c3617fc7074007800e076c12281ea800f1a8c30a86910306076c02f82b3003203a4156828300c607dc0318d4719de32a4119800702be4f24698405f83b6060c02f8001014a487c07440a583b6060c00280010d461a4415788a729d638643008dfe80bf060c05c400583b60474002805f06aa50dccb8833280bf017c0c180b5000214f43d88001035a029205ac1830002017c3d8832f016900160ed811d03d60d54a1b833303b61a440f5877d023a0d540c1824d048650dc00094eb2dba0c74a8380051a8e32a46e78ccd05720a240d3805c80bf076c19a811d00be07f20f6c10d03d907f608e81db03fa09161aa869a8487)))) (q (q (ReplayFast.packedGroup 6 0x3ebc1248f83007601f40428081144e3e5c02682511fee392400a803f03663fd40e481c303963ca47af8ea9103e111c2248443087a3f947f68fd31fb6159c518481f81ee08a403e80850f7a588c44c87df1fca11f473f84b70a2506ce7d782511fee17fc7f681b308863f4c29d87ff8bf63fca0d9c2291f5e01f40428081144e3e5c02682491f0600ec72480f70bfe3fb400a803f0f9a1fc42fd8ff303663d7c0dd853d1e521ffc77541b38a7a04aeaed8eea807f056419e8f28802b392407b82491f0600ec03e80850102289c7cb81e704a23fdc11481971f96207c754803f1e52071c0dc8ff51ebe02342ff8fed150e04ac0af8eeb0a7e3f4c53487d3100614f47f9801503652a1e2238443087a3f947e98fdb09ba0fb42b595fe8257207c75480f71f2e01343de8899103611f430082131fca0164095403f832e08a403e80850102289c12882491f063e5c0f38e491f96207c75480f71fee056401f8fed2b3e1ff4542c143272a154c7af8a8383823fd201fc1590276392407b82511fee01f40428081144e3e5c1248229166a3e0c01d804d0a7e3f4c22187c710265a0c196803e94d3392404680f72bda14f47f9481f81ee3e5c04595d70fc6207ca1a4a4f89c2260a2cdc53d1dd506ce7af8ff50366166c0c04a458a823f4a521c4b72b9d290629f8a3fac6e3baa51cd5fd1d5128ce1da8f5e9463136495c43b59fe62eac2fd8ff507de508450f81751b0e28c40e183b516ea57ca518c3ef1fe62eac22c8a1f02ea00a448d8a311c920264b7a810b2c3e4bb4043897d14ba09247514a3180523fcc5d585fb1fea59f475483ef28423ca46c38a310fae1fbcb1b86191dd528c66c78a5a945f3f4c29f8eea945318cc5294a2581fe03c47f28b8f1d51288e19e833f2bf63f2c7cb8ea905da0b2420243ef87de3fca510c7ed2c6d287e50f8a2317624bc450f8a211fe5288e50f8ff30052294c510c1c3215d287e7f980290206294c1a28a1b837a42ba0cfd4011e4d00a60148c911e7a3ca40d28ff52cfa434c0148f3d032e361c0cf80291e52324479e81a51fea048477581131966286c0cb967d1fca058404f80e5009628847fb8a1f309928860148f2919223cf40d28ff502423bac50d80291e7a324479481a51fea59f47f28197142e044c3038fed02ea1d2c902853b1fb658147e94a1f84620cec7cb4a1b8052324479e8f29034a3fd4b3e8fe51966181c5d58fed1fe614f45fd8334833f140c7244161888a10e421f8fed1fb63f4c2748567257100a60cb8d8700523fd40d4819f03563aa47af8fcb0c92049419e809f1802062a088c0ff01ee03c47f28e492a0a3aa2014c0290ade442a075c3410de900a60cb81111fca00a427081612d1100a60148fed02223f9450d81972d8603ac0a9816d1f5e3bac01c8a17138e3aa407881a71f960d0437a81dd3139286e220843b1fa63f6c2fac3ed2785044601480ed8c0e3fb2075cd87095100a60cb8a1b143e28847e58faf2842569c2b48f5f0052044408f834103363bac7cb86f51d52013407280ed01d6058647685f481db13842748fe51fb610e40b040e581da03fc07284e11fc928860b781971b0e3fd40cf8f5f14064d2a50fca1b067a3f2a50dc19d03563d7ca108ff4942f361c0b3815902be3fb47948eeb2d86280e2b281da93f7140c75447c9888a03fc3e449f988fa01f49f444238846570a4f9c25505fa2d1a4efcaa702f2297a4edc38d1261060e0c18aaf075e0e845614065811600dc03242c5834e0f64162806093af33b40ed49c5813a43324e0c62b1e1126f6613989c93631364b244999a46e19fa4cac1bb0c910df61d0837d0299263e23f898e8ac31584017495b818e26f236ed0bf21120e342eb98ea84c70e3412f895b0e0e1c2c4ea82628b3b1b7430784690eba1afc12c8ba516c651e447b859d13ed22c636988b09323182445788ad11724544639977e931f1b5435a838b04b202e418592e913a60f8c37e8235088e059444c498b8b5a12124b3c7230e525eca332c5b10cc924d685287bf140605323f4c7a52d31158e45187c1112a54043048563233910165428207951a081c5448a93080a010c54c85c315060e94c54890d11721b5447a88a300e62a5c9378a870b7256bc53486b5061602e437e80ab0fd1211e207857f1269081e103840595162a0c0218a9900e623e454b42079506010c54c83a511ea228c2e184b700e62a5c2a698590bda3c8ca46838912cd010e541820703ae2a3402185bd080a2a24234949b149e17a4545851f150a1db454b87a5152a2a4c2ab802f0f722a1c547948d0b7251123b6c5b1071a498c2d14405ad465272021ca8500862a24b51933a80872a1499d84050b5a075c0218a970f4a2a545498a8d1e4652345ee899b0d9214142e08469096e0f24a25883b0d3a2a445eb891f25ee2a2a202c1d700862a5c3d28a9515262a342828761113614d45454043951a2a0c10387650b622a141c6876d11ee461c0218a4f2d465f14544985913762a2a0ebca93151a1014541820703ae56c4c7c8a89149e063c4238505293e2a5c92b85111ee1075e5468a8b005e075c9958a9483af155c5439257152e1ac4a4a81d692cf2a142d68405150656bc5348a93063a0c2c4b38847031e3d6a4b3ca8328ce29a4542830b0d6a0c747e383c915321cc43c694751212167cb8c49658f4a) (q (ReplayFast.packedGroup 6 0xc0cb84b70bda23b40eb91c905925a3c7cb8fdb044e15540f2834515d6050c19684170ff23bac08987b4818b00b47af83b501da3f94b338e49011602047fa81c31f9616b47f6816701e2065c6c28d811f7e18cc0f1806109ca2ad455b880b058e0b2c4cf91e5051500b601680c51e5205dc06381cf01ce043e0ac80f107924e4425b85ec81cf149488540c5805a07247fa80c50ffe01966c386ba805b00b40bb80c71f9607341648f97067e3ebc0b28103032e03c40488177018e074c0e6802d1f960b247cb806510121f7c06684b710b23ebc07381510bda1e0c1db40e781e203140bb80c7039a00b47e582c91f2e0194406884106d63efc1988a1d06a50316016809101e2065c7758115018a3ca409587eb0fda264c401880b1fea05fcca181c931ed031677580c5036a1fe2062c197002900b60cb852b0fc61fec01680bf802a3ca2016c02d068200b429587df101203c4032c197067e3ebc081816503c500b60638405078a0bb200ac159272900261f2815c8007019401680031ebe00541a68229032e040c0048ff5037a043a004c009010317fc7f6406580123fb400180651ebd00b60048fed00063d7c0168065838600ee2ff8ff4805b00540048fed02d2000c7af834d0452040c1da85411fa600f422085ff0c0e3fd47f281c12cce271c4de400980063d7c0048f29002a0d3450f800b8a7a3bac0cb936c8013000c7af803b002a0d341148197037206ec7bf8ea902061cd407891a080070024001803b00fa002c25081b2801700b475480f10012000c7f2847d04522eac3038ff31fda12947e9843f0a7a002c775402d8012000c01d95c103f23f94032802d2a8213a43008ff480cb1264543402d81c200ec00a834d010a361c27a84f90dd60aac2184009800611f400a834d032e3924046800902ca20fc3eb87d323ca1fec401880b21fa040c0e281cb1e523fd408b81450b7e0602004cea9138e3924001847d00760054114807d02ca1d9c44c84b70a022dfc7f240038076005403e8085032e02044e38ea90006144c7cc84b709b23924b018ff50fc217ec2ff8ff31fda14f4073400381e20594114807d010a3f94004802d000612dc9c987e30f9600e401e8a87148a3baa016c0651c91000e06280bf005a10ac2a680031e5215cc2b58c4c800703c40b28117028a000c3fe943327ae3efc1538f82801310fc2228fd31fda002429d92a10f31020601d80591fca57f472482290c023fd40e3808081cf06d477540819e520584b11403f809e08a40ad87cc807700fc7af803b1fb6013c00a834d045201f4042819702ca0204724803701ee06bc0738ea9037e3f9421c962323463ca40e28102837f065c042807d045200547ed803b007e3d7c0408e49035e039c754804f2cb23fd40ad80f7006e05943e685ff0fe23fb4b53859a81cf03dc01b8165037e039c7f241bf88720192073c04f0a2612dc9c987e30f96282407341af8102392407b8037007e00540b28f5f00763f6c114807d010a065c7f981af1d522a1c7f28513096e1d9c9c987e327ca27e47fb41af8102392407b803f1ebe023400a81651fb606fc79481af036e3fd40e58fca837f071c8574081807602047f9807d018a1f7464e4081807616ec01d807d2d32031201fc3b5007e00ec7ed807d278202020adc43b01cf10dc7f6853b1fa502067248f29032e03dc0738ff5038602042aa8fed0a7a3062073c0f7006e3ca400a8229032e156404081bf1d52132cb0187e30ff628245e187c681030054794834d032e040c772403f80763f6c00a834d00fa065c0dc81bb037a3aa40818ff502ca132c9e08e490116139201dcfdb00763fcc01f808114363d7a040c01502ca3fcc23e834d0452065c04085fb0c063fd47f681c9020627347718a2e81033fcc08890ae807f00ec7f98fdb215e065c00a834d08fa3fcc794815b076a3d7c01f8ea900fa072c7e58103036e312407f8e491fca025c27081f301cd00fe794822901e200fc05493a70ff212dc5d591e5139a20fc7e98d251c9100fe7948117009e08a42aa8fed139a3f4c520853f0fd63bac3ef8dd108224e4a01dc03b1c9211f47ed80150452059407b803f1fca126c4e68fd2807f3f6c027819708722264a058f5f0fbe00fcb01860115063aa201fcfdb185612fc541403b88fa3f6c00a84a1094a3f947e9816501fe08a44e64015810201f40428faf144e09241288f971f063fdc0f38015007e207c7f286771fb600ec23e90d3094a3f4c75183e707fa21bc433882310e65074ae582b9096e5504615403b9fca094401f82491f0601f40428081144e3e5c869822900fa4f047af803b02ce057c3e3c59b1fd900ee07f803b009a1ef43ef94c9147119de7d7881f1fca03fc1288015007e09247c1803b00fa02140408a271f2e01341148a690f8e204c543867727823d7c544854116552a267fb8f831fa65a0c13c80c48cef3ebc40f8fe50492094400a8a871fee19dc25298be950f18147f946779f5e094400a803f04923e0c01d807d010a02045138f97009a207c7f280ff045229a433b87c694d301f4037808502b2059c7948fed0af63dfa40fc015010a503c7d7824904a20054a6e8ea31fa600fc7fb807d010a02045138f97096e146c23e881f1fb60f9c95595ca903f0054042807d282606ce7f990e5215d00fe7fb844708863f94a6e8fd2802b) (ReplayFast.packedGroup 6 0x1dba0fccb51111a15b20f9c6b130ee205c46a83df03d31b5cc1041e58b82480a0ebc097039f1e943a841cd8f4a1d320e2d7ad2061056e064815a837f0c745bd800283770bec53d41b9981a29245e341b5a1e6101207dc0fb1fce17ec7f441b3879610120d7c725160d067e7dd85ff1f6d05fe28484651bc105865c580e482bb1b14b71415bb122223436b846309fe13420a7c5c5212d051618586b504b2181437e88d5214a1a243ad90a52126167c1b941438da61414bd4916e827f21344869396827b170c450890d0bfa168a05cc6d50d6a0c2c12c95b3071602e4469866a825b42fc1b2876501b61e0c5298a5b03d21b74c75916b14ae2d54095d185062504465618ab7214e2a6a075c1dd01d503b65978f6881d72b0c55b8a9b13562ac203ac09d00e9034e28884530a32493c069858c81cf14942bc40e5863a000a066c8a1121a23ea062c5970cfd02fe1cb94250d965c34b87923108ed025e2c7802e810347043b540658daa0e944c7947c80b30f1c4e1403fa37e0894375946504e6109c0a7934e80770d7c5aa402d88ca04c2014c57106950056191800280170134942400380163fb400a8f5f0052000c29782e4805328cc00ac0031b0e005407b80f100b100560058fed002a00ec29f8fd31fe600a400185fb175600fc7fa84590be200b401792751f3230445a2402d80163fb400a803b1fe600b47548029000617ec7fa803f2d8617c4794802f00ca189425b85ee80cb16c45b3403f80763fcc2fd8ff500163fb400a853f1fa600b475480910006285c014854d0ad2159c7948fdb022e04fc40283e7086e1fe42d7927a8077002c7f6853d002900b600a800b1fda14f4869800b1fda11645278ff50a7a1ffa00ac00b1fda000c50b80291dd600e408a95db0fd61fc43ef87f7100600b47f980151fea264c3008ea91fca01440838459130613747ed94131c9202340c085bf007e4edc043816f1e510056775811500523b8caed87eb0fbe1fdc401802d0fe21f6401c80031b0e00ec7f28065002a0234048805993f6392200ac003142e00a402c8ea90bde13a47ed89c9002a3ca44a2833d01d501960058fed005215342b480c480b3002c7f68029000653240668fdb096e596a01dc5bd1fe6002c7f680291b0213ec22c8609149e22bc4568ea922a2429404880cd0a5605fc0c084b724060e844fe8bdf0e2e60b41458e48805b002c7f6802900062eac2fd84591fea293c7548091019a12dc2f78569017d002e016800b0c063fccb33812c801700ec04b800b0afe00a40018bb10ea22d0201dce490c0e3f9401d80651dd600a4b3e8ea901160164062800b0006285c014833d067e3f2c3198f970592018202cc0030a9a345402c402d807600b407b80811c91025e005803b0052000c514858314b2019477593b71e52044404b8f5f0e36557204bcee3067a2ec2032c60300ca3fca005c003142e00a46c3800b012e392401b80f701ca24643248a630b06161c79481430006285c01487fd0fee1f3440481e3069e0cb47d740e59dd6002c01480031232298c2c1858714b214949db8f2901ca576c1728f5e81cb025c72480f7006e00ec0018a170052361c3f887ed0f9a202c0f1834f02823eba04bc097001615fc014800314c6181c3018fe51fe6504c22d832d1719025e005857f0052000c53186070b063f9452c94dd247102060018096801700ec00180810016025e0788ea9012e0392040ce4901ee002e005802d800600a46c3802d00f314d452c402d8006181c7f28f5f0076361c2a6802d1dd6192402ccf290aaa59ac7ed402d807600a400195db0fd61f7c2f784b709c24e4c754400b82ee00ec2de857f0052000c1f782e50b5a181c28e874d14b6169432688a10e022982001c0031fda002c754802d01ce3d7a016c00b1d5203b47f281070256392407b808123ca000c7f6802d1e5205640258197022e20fc23e80591fb610ecad487fd0fee17fc4048ff503c6072c27086332ff63fdc9b680791dd60cc47c140ed800603b2096c6071fc9002623e80088257002c75495fd00063fb43038fe50942180c7f940e7838200ea040c7f900063fb40168f2902b2002c75481971509000e0168f2902b2002c754819700063f943008ff503823d7c08b80810ff204f2040c00317563fcc29e87ed00163aa40018fe50c023fd40e0812b1ebd000e0168f2900163aa40018197171e05cc0ba8eeb1f5e044cab187f90fda5592024c559276d00b60058ea90006071c7fa802d1dd605ac0248b8f27c501267f6800b1d52071c01d402d80163aa4096802d01fe03dc7f28e49012e2554001816f144900b6016800b1d52071c7fa81c50006065cca181030bfe18040b68fed171e3f92016c00b1d5206e463f8f5e8017002c2a6802d1ebe01241da853d1dd6065c04080c5a76e3ca2040c151001701240168f5f00163ca40dd81bd14463fd4081819e801700b47af83b5001601260168f5f01023fd40e180490a9a06f479480f1032e03143198ee4818b01242a6802d1ebe02047fa81bd1e5203c40cb8ee5005a3d7c0408ff5038606f4794819702060cb460c4049805a3d7c1da80ed1fca599c724808b01023fd40de8f2903863fb40b38197018a0124272960302061f8c19687ef147d0126062802d1ebe0ed40768fe52cce3924045803701023fd40e18fcb037a3ca47f681670092))) (q (q (ReplayFast.packedGroup 6 0x16c43b788ff1052524c2f28a5911ee461c46c868b316e11bc342835714aa245448c80af14be07ec0508a5d14c2294c18581df2c9e5294b6f850b0cba4ed2050d2d3014107ee393872314ba4b4c53140af84ae524c2f28a5914b6034c53285b1040e293435f876f11ee461c46c868511fe22e41ab8a550a3e1ccc05787d114ba49943268a61023751f452940af84ae524c2f28a590e66034c5328207149a1afc52d85b10ede23fc41485bd11ee461c46c868b316e11bc23686850a3e16944618357122a246408d825b064e1eec3db84d510321f5c4da80af041a0a44149863d046607ec3278a6084b705dc2138a5084af034c5328207149a1afc3ab89151232295c1378a5f098e16f452d85b128d211a43b787090e1e1c5c290852311fe23dc2ce9733230e096c12b985b0b4d131e1378a5f14ae034c5328207149a1afc3d186ef14c2101412a82fd0286296a137c83b0ec214d42f74207ae9a294c1378207098e29543b086ef09ea11d40ed96cf01d1131e3b081db0a3a296c0698a650b664d3447b91872ef2485a204c47d0a1212342dd988e84df294452d80d314ca245448c84ca80df034c5328761122a246413786ed14b6294c263847100de10242db8a51080a132e5a68a6080df034c13786ed098e132c23e8e4514ca294c52d85b10bca296425b8a4d0d7e233c47f88f7105220c48c388d90d161a144768945080a01bc1cf8d628997294c53280db0722185c52644c79c8a09bc0698a6514a6179452c8a5b0b7a29541ab925f01b60e443938a4d183a297225fc5b10e462d62252c8a90ee109be38f826e894329748568a4c87c30f84788426f8bde3912069ca6104de034c26a426f94a61e942f18405028b0c1400187e90639034e0a286ef01a50516531814514b6294c20283050a4a296401785830aae16fc52a8fe90b7256bc18e414594b6294c20283050db21d842b085270a4a14a452c85ef0b06155c3768a550d92495ca4692fb07260e24181842914a2293418e83a1028a6342069ca630ec2296cb8d852514b2155c52a86c925f60e4c137827301d1005600a80d28853005421441ed802a07b224ec0151df9126600a8bd888ef00545904473802a18ea215c0150cdd109e00a85f8881b00543564407802a1632008c01500210fde00a83f687fb005434843f5802a3e321f7c015080d0f9e00a8a10803f005400f43b7802a245a1dac01512f90eb600a94ba868f00545a14325802a291a191c01514010c6e00a884a8607005451e42ff802a28ea165c015146d0aae00a852c853b00541fa420f802a15ea0c5c0151459046600a847281d300545154035802a00d2043c015010d01c66748fdc80df293417d840480db33a47f0406b86ee40da02dd5010b4e119456340578d6a27ca02ac6d7041d014e30c833480a31b545d64047a17a1e22013d59b277627ba012c4c72da1008ead988d310b5005602a802512d224c48f6806b00de01c400a89390a3614240ee891b078a0c8c1ae8fa6802b00544bc85b9002a25e44b4893100d6008c013806f00e21e04b2193db0d92248486683251272103428d8118804b47b4012892907760ee448d8047246203a2023d1ed004a24a41dd805504d648c41c2402580aa24c400a897906ca00941c58921267e0aac00a897900aa1ebc99f402586ca01548f6801512f20094011805100a6011c4c083c9078e246c0c58ead01d21e5c99f404786ca25c402a893123da0e7c00a89790ebe244c023805100a61e0c39491e1069a185428e8057080a0f34371825f2f864ebc846819710c21e2c484870b12420f8c474915113461cf45ea93db05fe0c0c2ff84490b5a1aec8d287bd12a23b4c73792032821015e02a91ed004a008c0288053078a246c0c589c10c562f8202ac96900ae016c49491ed078a101412f83c913021b8c1c48931073e0154029830510c20f8c1a6834680b70eec8f64057a3da009401190d1123600544bc805100a6016c4b8829d00da24a448d838923da015c4c083cd210e258439786db10a2254214ed1ed002a25e41cc83b901d32484498806b00a2014c037840506360bec5c0406d8f4a2f4a02dc053123601441d691ed00b626043cb8bd280b700544bc891b072e24a40298051075a16f41c491ed073e4d4c48490a52486254200ac93112d2016c1658981002a246c1d598a912121efc852806d125242744a8406d80da24c44b48015123601ac028805300de5c3c490832506162e02036c0152461016e00a891b059626042ed8950802b0b2c4b487651262016c20287ad0029016e14e817700b624a44a889690d620b2c4c0805511c647fc4a0405b926225a435882cb130201b4035806f00e220f4074805b12490a76165898112d21b54358806d00d60154028805300de01c449883b51252276c1d2883d124a0f1414e805b05da0d3447043b587765ff21b5c1970be50b2e4b489310eca244c02382cb06d6101418283b512522d344a843b580d601bc1b5832300a2014c1da83c30f2e34721dac06b274a258402b805100a601c439b891b0f42488c2f489410a32252428284191fa90dae02a80510dde46a4155c0250046014402982ab0316246c743879707590b2e00a89252caa42d200ac06b00de0ae41828014858f1b8424e42ab80da01ac028805300de01c466d979685171afc15e840484a307240a04227a4a6) (ReplayFast.packedGroup 6 0x379418c4417921a2ad43c18de526610fa63af8425210e5acc1f996aa855b0fa457588b90daa1e0c291864d0c9e2ba494a91c3156a0ab4563948b14e6105c22497ba8a4722e446186d50f0651b44728ac7081e522c53986b5082e1bdc224cad709f611c468544178daa1414bdd8ab487d3222c10586d50f062b9c6f28425210e2b5c2079486855b22e410586d50d661424bdd8a7304ce5dac45c85090d661b54575930315d20a9c57341b38b6a2ca428486b30daa22ac46986090dfa1bdc224816701fa08ec44b409384162bb435985050dae024cbbb8ab50086023c182977f0f4a235457882570b6a030c5508389055645da049d463012616bc573409395d62bb436b8aef0caa141435986f711ae4484b9b841711aa4544469860f156a023c0cb802f08c6250c4a38ae70b8249ac2d38521055a148c04981b2855b1ec483490390eee0f4c5ca420b80f2077455a40c99566106455d409595862c6c58e8a6715ca2bcc2ef8b170f52082c58885f7108a208420281bf01920e54b628eca810348ac47b90bf2e7623f445488ff11761c9c1d086b70102097c36f8651055a281c61096bd012a0fa450545218eb611a442b451b8f5a06fa236c46d08de1eca281c3bd084d140630186051d7d13fe29481da832b06543d2847889fb0e5c27cc7af218513be238862883e72aa427781f3155a23b43d28aaa89df1cd447687b109de23e455044ef8aae2a8a0f9ca9b2ef21d9447687b103e613bc27c977703ba2ce459e8b37167624f4c3b840f110e15b227cc47d09de2f8c0f984f917de5dd40ee8b3c89f323b43cb84f92eea07743778b3716761b5cc3b888711aa48f4c0f97bb018e0be49918b1e89f307cc3778be90dae2fb4c3b888711aa48f4c0f97bb018e0be49918b7c89df07ccb51971b0bca077459c41f3953607cc54f80dbad46077406d41f39536171c55481f31545132e27e88f321761822250c7230b061282263c5110f6241c2250c5c7256d06162d8818488f30c2c07243b38c063f121becaa7074a2aea1bbcb4915ed0d6674e916b161909a61348f2e84db09b423c83928317062cc004261aaa207a212ec6b30a125dfc46a9151060a1b642328063242e169c0ee825d04c21484291985a85df22e444086b309221bf405582f926490bb61bb90388567017491e40938126097c12e985a8563649c63685bf18c90aae34f87952151008e36a8022854f16bc23285091b350a8e1be882f0e2a424a14fc7a50efd09be358805f04ae235412dc6052efd095e1c6893484871e6c072420b8d621c8cc078419117e448410587bf11ae63c41ed8bcc82371e94b2a40bfae1a5a641e180be81a761c420240b98c9a02be9ef840480f302bc53380b914ca034c47b908914c2036c202807914c60ecc74e4079825a02e453280d3015e299c53080db080a01e45268d6114a21d8c30c825511fe20a49a3921d14a60e240fa89d281b7046c32680da823702bc53380b914ca034c47f88b914c201e452686d5023504b60578a6714c21b5405c8a6500f2293406988ff117204b4326811a825b55c409640db81b609ba096c0b914ca02bc5338a6101a623dc8448a632fea090c0578a6714c202e453280d311ee42245318e9d073e5fd406d8a5f0daa01e452686bf11fe22e4096803f807e1012096c0db14be02e453280af14c201e452680d311fe22e41518bd081b702e453280d311ee42240578a6704b646ba03cc0db080a01e452880b914ca034c47b9089015e04b453340db80f2294406d80b914ca034c47b90bf211223fc0578a67075e298435888072f721c4427785a114b501e6530829f14a61d8c05c8a6501a623dc84480af14ce095c43c80790809095e14f825714a609ac06d80b914ca034c47b908911fe230c45d80af14ce297c1b0916b2f860e7c20282a714ba1b1c3b194492dce4504057829d0c52570a153c64f22925af410681f505de0ac214fc0b914ca034c47b908911fe22e40578a6705f20a9c52f86db22d60e7c96e829f14c21ac437c864d0c9e506452e42a786b2294c3b180b914ca034c47b9089015e299c03cd7c30e6201e212bc0af14ce02e45328257080a034c47b908914a65f0c1b080db015e299c05c8a6501a623dc8448a532f861cc452c88ff11722984b2582a38c9a4ce4ae142578ec6140c06d80b914ca034c47b908911fe230c0578a6710420ee48a7935714be0d8415382a301322984b5f82ed302a083415991490556512452e40db8172299406988f7217e42240578a6704ae294452980db31d511fe37198b284af02e453280af14ce034c47b908904ae10149988a5284af02e453280af14ce034c47b9089235e095a137d3df14bd096e057812684af208452f4207a68e19245ba40b9815e02e452681fbad321ebc07dc39b2b5e18541ae88bc817309e43af80af14ce294c05c8a5514c21b54185981f11a64224c3f8078817329343648a530b7229840578a6725d6294405c847f14a9034e52980d314aa03ec52681fb119d03ee52980d314aa1af407d8a51326607ee2d98a5a81f7034c52a8c1d14ba1c9cc858a5a81a7294c4f188cf25c21282057ca53014301bc0698a650722036cba68a4c80df294c530806f01421e5c1038a4d01a629943d880fb012e02ba07dc3c7014102be1858405063a03ec2d68ce90fb502860698a65040e293435f825714b6)) (q (ReplayFast.packedGroup 6 0x1ad418588c511a64224011812b075601e40fe83db15ae5fc456c43db875601e4167c6d5084a112418c412b83521ad418588c511a642240118d75315245ac398852302562a7c56e8493104104aec38812a845717441f4807903fb61c424941a98d6a0c2c46288d3211220b446a88270daa1d6420283a92f86095499890dd059e45ac38696d3099207f427b8a190352079c11596030fce084a0fec2790d6a0c2c46284170246234c844840507525f0c86e820d105a1b5412a82cf26621d6438696d3099207f418e80230712129c1ed86671afe55c41ae89d6894f45ac3c18aa7323a049a20bc8d3211210141f8d7c30e620fa21edd169153e4d1cc8e87630c92129a0fec35903fa45a457041238d6a0c2c39483db004635d41d4812308090f6e39a82790c9a0f6c20b838907e2430c8f48478882f1cd413c8783082e1ebc23c44178c9a1cd48f483db0caa193439486b506161b5489481f5082e0f8c896890d105222e414682591409105e1ed87350f0613f21f8c7352d350f6e1ed82790f061cd43d484790caa193459683e312ce4f7c58743e3a7be0df21edc3db04f21e0c39a87a9077211e21edc2790f061cd43d4847921420e2413c87830e6a1ea423c86550c9a1ad436a93df161e259cb1d83ab07ab01e40bfd91d1bc9048e39486b5061623146ba83cf11a60eac84480792fea048c556991d15fa175429141238d6a0c2c46288d321125fd42de872911ae35d41d5807922420e7c3af812301b62a9c1ea974f153e08342ee917300ad048e35a830b0e5235d41cf990e81b75aac9ef9087097a10941f996b08143160c396854d01420e2406d88fd1152048c5848771162d048e2c1872d0a9a02841c480db11fa22a439191ef0c9a048c9328ad48247160c2a6872d01420e241ab8afe81b73e449b040a18eca1cd43d58ac30e460284c6d83911502307458480db0e7e23ac3df8f9125c1036eb87970d0ec62b0c1a683db066a000c4ca918d229e59bc03c85f103e102863b287350f56371481580a1069a014a050d02b0e461cd439f8ffd11d605d43df95f326c21814811405780ae2bb202fc6b10b621704bff910d11fe1c4c4fe405780ae0a0c5508ab500be10145788943128e09ba02fcaf10d622bcc55a838d2e36017c53982590616077405096a30ad62b5c573871328d1017e5788ab5071a15b402f85b115cd015e1418af300ae2bbc3d28aed11da01be55a8405060a05fc072405785062bcc5508ab515da00bc39a876100ae29cc0378e6d078e14b406d83f103ba02844c683e3158e16e408c8475024610321f1caeb0e562bb439a86b3193e235c1cd94f1197e2ba206ec0dd08090ab615684168507148c576419595da15c457685050dca2ad40bf8a730d6a0954bdd88d31172065457597a915cd05fe55a82b90fd201be3c18aef098a0e6c037948d158d01be2028783098a02fc55083a10d660a0c575860f02fe2b9a02fcaf10d62250c4a3838d07c664cc02f888511fe010c45c857914e60c2c0ee81e900de5a8c56b4579ae3616f437787610b6e13d456b84610dae14140f484d105f2256a2b6caf10af223fc45c86b11286251c563857b00be15b40218ae90dde5c6c2de850903ba4c0c0378aeb2d46197c56b457b958e16d4578456d91721e0c2628aef15e200bc4a1894700be010cb228aeb2ece327a1f1c6b111ee64cc9158ae907c615b453943e391ee48ac57486b1326620941858259051a07d41f145798d6264cc9158ae90adb08241f1d0ab07c513165788af32e9a2a8426287350c462bca262c4c50f7e2354358840507425d1c1418aea898b1ac4ada838d2e9a2a820cac8ff14e60654578839113e2233c9158aef15d24b4c1f1c5b5158d065653986e707c62a840ca856d15dd06560ca8a7287c700bc02b8aef0f4a4caa02bc01500ad0a0e3738405060a097c4d68b4715e22284ad785ad09aa147425896a315ce079456b4057880a097c1d083050eba09e435a838b063a11e414183e315d6015c38a81dd00de15aca2543e387161ad41d083050caa2f3486e88df2f060834431806f07c60f24b9042838d6a0c1436c86ed0dce1e543c98ad715d635b47e3865505061314b6945718a462bca2b6c735268615b402180150f6115b612a86d922ea16f418586b5096217ac2b58ae70c1a183c0318ae915d62b1cbda9265134e149cb58936e8ad717ac56b8ae7029b07a429088d280af0e2c1d0814d00ae213200ac0150dae2b5c2b0d6a30963077403c4015ae3616f429683c70dde00bc18586b528fa2354413979109aa2a842948ae704b20e2c0ee8063052201bc56380ab0bd6263436481190b7212cc00a84b08a5b193432a93df15d5148e1f4890d0a4610141568af1156a14b41858a732e222a840398ae68a5b0fa44868523080a0ab457887830f5a1ac445c86d5303e2314563864d24ca4f7c665920e8a470fa4486883104161b543c182b90a462a841dd852d2f3229cc55a8479075248443d7820d2d4914b6105852315420eec15c87830f5a2ad418283a91469148e4a189470a5a148c578452d956a0fa448888631212429448688b910521b544a3830500ca607c539948b158d0fa63c183e91bca62a2291c26f15690fa61f4840507522ad21f4c20b0daa112418c83e9084a2bc456b86b123fe2b9a224c7831bc9105e10586d50f06243420b840507d2) (ReplayFast.packedGroup 6 0x49b497c807903ae09440c78511218905fe55981fb0d661b54069890d117205fc05c8adc82ff2acc0118a7103f6034c48686b311721b5437b864d260650fc56d404583f61acc0228ae502fe2a7c0d48405075e3a7448688b92efe2aca0d4c04515ca07ec35982570352605a0bfc04515ca05fc02281fd15c60e6436587351649011610d8045323a0d82022c1fd15c62acc0fd835904360ef4bcc8a711936235c8908079008a10141d38376808b0114410820d2e9e2b721bbc30b03f611f418e85111f81086e55984b11566086c2028a9f03f61accbbf88d3105a001410683a108fa0f248b98ad7005e14442c190348437086c03c977506c32b5c2ab8ad886b32b6436a8ae515661b64021855703ba2b5c189d77500f10b3eb8d8042855f22e405c428f833a120212bc64d0caa4f7c56e41a98352234a0fec76508fa16ec23e851103fa1d943d6865a83fb1c7c0fe876503f611f428885b50b762b5c834822b8b7e2b620fec5bd03f62b640528ae503fa2b5c2f480790437077455941fd8b66491492f88a111461c9c440890115b6595c1fc8ab325da233c53841fb88fa484a0d4d08901a62aca0bfca7102462aca095cac522362b32059c3c50f0661c407084250a4602cc13398152d420be4106817f300206a41d2812b0b6e1eb46e941a98e62034c48688c30daa2a9c5518aad0c7a008432694df24ca2a720bfc0d3121a22e436a84710256607c54e412b81a6243445c86d50f06607c56481fb00e62b4a059d8710a46008c36a8a7514d6175428f80b308c211c495385af14dd02ce1d28425004629e407098710de2034c48491510f0649ac0398a6f14fe1b243af8393016659e48b291c30c9a5d2c62240b381c21bc41e28197057215d4286850f025602cc75c87af2d4a051c10d412b9cae1ebc1ae82d310e9034e069840502fe07f41d58079059e05fc0fe83ab00f20f6c1d28783153e06a409541fd8daa44b4398852282ff034c202817f07560e9403c991d30e207f20bfc0d30daa1e3c2028783024f049cc3890f081a7034c1d483f102fe08ac12b88f915c662b457e422b84560fc40bf83a9055e2a7a115c3f102fe4cc43c1991d084505fe99885c3266208acc8e80790f0633da069c0d30f0604ac0bf80d3025601e42f0835f0a4506a6c8e8c4682571b5499898a90f1210141cf83ab06c209c4410991726ad034e36a81a901a607f41d2812b11aa008c14780b90d661ac418998ad14ea2b24a458afc862729c4562948b15c502e637b977f017107f654f988b00f20abc1d48405097a07f42eb8aa2855f62b455140d383521b54069878f0b7a08acb6b8079314245ac09588d500461e0c53c9871080a5dfc35881fb161d08ae36a80d30f1e16f48b5837683531b54115412b8daa04ac0d4822b80ae1cc415741a98daa06a4069878f045616f45a440d38f060ea406981ea845707f48b585c315ed06a60d481fd04560a3e8b58add315a2bda115c3a50f0a2a7cc4d8aa283fb62a48d7837c8353008c36a863703525b5c03c81fd2fea4cc4c548405073e0e941f18a6b155619a406b8151041e120a0fec78321e106a62828ad882571b5409580790756622cb6b879115ce2b6436a807907561e3c2de916b16920c4a095c6d502564894c8e83e882576474c3f8ae68047008c48481fc804707740d4873100f204ac01197f1227e5f0c20282cf15b1008e01187bf119e1b5448688b900cb1814bdd40238256148c115987f121a242441488b9214a008c147897700ca2ab2147c6b506161cc42e480510a1261fc486882911722424852828f0a0a105c27d835904a6495a1acc6b506161cc42e480510a1261fc486882911722424852948d051d094e364875f08e21ad41c48777176602ac1488a1904a610143788392851f2a7449b806480470774c3f890d106220a435a830b0e62172402885090a0a008c32682790daa1e0c3b18359080a0c7423c83a904aa24143d693b905220a3c1c481f522525234565833930ba187c29c8e3c86b30d640ee86b506161cc42e4805100f21b541df8271228205dc30297f286b30774c3f8909214a243445c883110521ad418587310b9201442848505045601e41ac840508922bf4564897515b11126551894f00c9105e49f8065153d0d660ee85090a0a1ad418582790daa1e0c15c83a904aa241423c93b90f5a0a441c4948d15910abebf882af225908ae42f908903fb61fc0d4c523025712c409580230c9a06a44868909122220a445c90a510c607f499c893f00ca124a0fec1fd035224444318909214a243445c882912be0194c8e8aa683fb06a448688b91222218c48490a5118620a4091863f00ca07f45d0991d155507f60d4891110c6243445c8909214a20a4461863f00ca04ac2f38492835304ac0d4840504560e940fe422b8daa1e3c0d484050c021b543c7812b0a9a5eec46995b3045506a609580230c9a048c18582790f060ae41d49331063a11e40d487ad082e17ec2ff8358882f008c326812b07524cc41c584a72672124a1acc58f31a106a6570933906b104ae09584050d6a0c2c2e681e922724cc2095c0230c9a1ad418586d527be04ac03c991d0b9a14140f4805111a61cbcad98aa682571ad4185988b2e062432011c6b5061623144699089035204acc45807907b6008c091991d02a20f145ba8aaa87b744fc291412b8352))))) (q (q (q (ReplayFast.packedGroup 6 0x17ba058c0b10aae039c47c8ae881cf16bc36b82a71142079428e84d48163118c36b8af52c8616b46cd88af16be1c7c573403f80de00fc00a804508c61b5c0fd80b1160a590c2d68d9b114222bc57d8abf03ba01e42e081e524de182428e8aef0afe17a485c40b1957e1b5c359861d016222e437b977f0c9a483c9ef8042816311f41868abf11421874306896f12d61acc0ee80790162234c0739775080a2beca4b85c104b9039e577926f15f502c655f86d70d6611f40f486f72efe326c17c920f008629f437383cb0d965bb2037c015007e01bc55f8b1b00461ebc99f8a7c80df005401f84f903f6011401f801500de039c87880450f725c9c469908901622bcc29286b308c607ec44286d70cb20b3442384ce81cf118c36b86b31612254c4ab87290162173441a890d00a2161c2c480fd1102222c45c801b099e51b44b68663254501be2d697be802b005407387770b5a00fc02281fb08fa14440378abf011e381470088f915f616f402281fb15de17bc9378197039a2282037cb1b0eb2380408d8abe802b039c3bb81fb08fa0054288806f08fa14440fd8e011c0a16b40228ac321ce02c483881cf121901be2d6838917ba2dac2c1811c802b039c3bb803f03f611f42888015118e01ba08dc0d30b9a07740e6890c80df16b40fd847d0a223804702804508c61b5c87881a920e207742f981cd114204f42d38a8102ee0c2c353806304b22aba00ac7770b5a0e245ee8b6b0b06046c9a888f900de0054539411b91f2015a073c03f008a1b5c0fd847d01ce144410d81452b5e046c5ee81f320c21c7c18f41f38b5e29d20a2c6d702362f7417880bd3106235443f830b04f22f7423186d70d66541c2409101063a05146fb8dfb0922424c1eb827d200e0cac7c541458b5e051447c8ae6828b160c6fa8df121260e5c12c81f28237046c3d7877b25421b2c5848a8111660c2c1fc814482371e0c01180d30f5e243483696b70235086e073803f0436094412c825684a311f4288803f008a07ec1288257ab5e29f2128c75d08c61b5c359847d31062354849830d1bed086e1cb8aaa82371dec95086cb14ed039e01f847d11f2371a066c5c1156d00fe02281fb08fa039c01f877b0f4a1444878811b15861d6455b8ddf019a41a46fb81cf86d6073208dc045007e039c3bd87a521e21b5c0fd811b01a62434484888b11724544a37989128da103c202864d11f20ab49378705257a2bda0e6c4630dae1acc440888b1172232c248923d057e07a208dc0e7007e1dec3d2847d0a2243c43af81fb111e086c834403f823643c408d803f0b5a011423186d703f61acc0e681cf0046034c0ee890d1102222c1598490839f16b423186d70d6625ec0e7887d1106461c44288dd247a51bc37b81e901e2077c11d93e50fc614ac2d38afe839f10142d6875f08c61acc24881cf16122bfc0fe864f16221bac32f88a124de087629a8af283fb1d6c30684630dae1accc1b88d711aa234c4389151212622140f2923d03ba1c2402e827d0c4d073e35985ad2ca20fe423184910dae187494a864d03ba60dc4698885247a51bc4f687e310ca25b20e6c11b007e16b4022846303f61accc4888d511a621fc844848f2ca2034c1fc81cd1612073c94a41cd92fe16b4359860d0399073e01f804502366244469908901a611f428881fb039e18343078e0116125a7c58841cf823600fc022989111a64224069897f0d6616b423181fb11aa21fc24781cd9bc2097457f411b807e039c02286d703f61acc23e87a50efa0e242888bdd011e07340e78e051c0216f4326834d03ba60dc03c88d311be046c4428863080a48f43b489a4807f16b4073804508c61b5c0fd803f157207f45618d9b043907f63d2877d17ba07343268667157664c408ec8f9156900fe23e85110b5a039c02284630dae07ec359803f0f4a1df45ee81cd189a19342de8ab70eb604744508881111622e4248923d0df65f4415f819711f217ba08ec8f91c1500fe2d680e7008a118c36b81fb1586439c01f8a9b04a2096412f8265023a07f41b48cea84a31d642d697d10439047656184630d662a6c08e840504b209940fe890d027e44fc8d781eb156a12f455d41fd88c61acc44088b9092251b4c5281e8807f1d6430684630dae1acc10e888111725f4401f849103d20e6413d8a6c807f00fc0fe8a6c843b04f455b41fd88c61b5c44588b905de05fe8898404807f00fc12a84d681cf039c0bf90e708fa07ec28881fd0ebe086e29a85ec807f1d6423186d70d662774849890d11aa44fcc5491af31f62ad41cf803f157507f683887731bbe41a20bfc7a50d9605fc2f181b5000505fe3d2940681cf1b2c0fd847d01ce1dcc3bc817f0a22408c0ee83df00f2000c08d831c82ff039c3bc87730d861b2c347804508c61b5c0fd86b308fa14447028e01204605fc185988300062354b7e909304fe39820bfca810b9a05fa0ebc64f118105fe36b8a8101a6243444588b9099e605c207864d0c8a31120a2c47d09125bf47f240e78d861b2c0fd847d0a2205140bf877521e206a42d781dd203e41a403c83d307ba17b481b900703921d2407341a994ea008c57f417f88fa14440a281ff299e0bc20a2c7a5053e2f74178404583fa2b8c0228ae102fe2b943d28ab303520ae40a241a9808a2b840fe8ae302fe2b943d2875f03f611f4021821d0236) (q (ReplayFast.packedGroup 6 0x47c6d281f9039a354402681331b6205fc309860f0426208c0fd824903fa35a400e87c91b590076229810d003907f60fc81fb0492184c30781cd1aa2084c40d880903e6337c01c811f1b4a0cf46d0804d026636c40bf96931b5a114c00e810b020e0f6464b8cbd034e65120fdc33903e7047c0d9cda502a7320c29c411f83f20cf46d0816d039a35440998db10c261844307860d088206cc66f811f03e608c41168dbb1ad20ffc4378867104621cc10b82c9197a0a542288da9083e15442a68db7038e054a0d9c1331b6211040fc833d1b4207346a8817f0c26183c0d9886f10ba208c3fa8213042e08b415c82c91ad232f40829289278e346a0fcc3351b1207346a8822f190607cc29c8da483e7184c30781cd1aa2084c40e8869026636c4308860d191907360998db1190607340ed8537039f180c6da41cd867e0cd20d9c6110c1a0ffa0cac24107cd04ce64191b7026636920c9c6051b5904ce0c88cdf02fe184c308860f0c1a0cd419f8d5102661fac3f8881b10da084c03383fe8323320c30c417f9906057c0b38cdf0c3236c20adc2131aa102ee5fa8be509c2127c05d4145828248ea08dc35d0d9d01663b083c70326016431796c3064252da04fc09f1429039e0938de4817352342dc8bdd288902c62e384690a3e1db204ac1b5157901468ae8a4b0595011692b85b9081626843d740438c9a1964ca7401b8dae1c8c00d80430dae1c8c3588015012a2ac4028864d0cb2011204ac6d70e460054b278a6f012a193432c926514ed025639186b10eca1bdc46a87bf31e20e2424b809389aa0ef418190a880872b0cb278a8080371b5c39187350d621d9400a801b00861bdc46a87bf31e20e24cb48763231a14d404a40438c9a1964bb4401b8dae1ac43b280930c9a195432c943f16022b2c55c86e70d9a02c464c8aa52b6a098c47f80431116006a058c7612e1a5c3c2e986a281271b5c39186b100a31bdc46a87bf0b625ffa022d2651571006e234978b081e133c2de85d92eee01e200ac6b303f6011436b801500de006c028809316362bfc56187230b66642c4f388ff055e2c42049c6d70d66455c57d8ab70e461ca41e781a9257e19643908aa280a31b5c3598b1d16322bf4394989b121a22e437b8655161e02e4560404783522ada00dc06f002a011436b81fb012601442bf858f003617342da80470e064ada00dc75708c61b5c359855b15e6171c265801b256e18241668b11081e1c1c457864d257a232c44588b902fd0146049847d0a2201bc00a804503f6014405885bd0b8e3ccc10e40b18ab6118c359801b01622bcc29281d501ce23fccb4876e81cf149435988810811006e23186d70d66133c0fc8887110a193443f87bf11a6006c248860b0ede1bf41fc8b09050a279454040b188322c4405888ff0c1615f458440b18dae1acc45c86f70c9a318a028c093008a07ec05886b30bba1cc4028913f121a22e41b1823b08c61b5c44584d101e6133c208804f1102123c48487bf0b6a011c305801b0b0a324a058c093008a02c44a389430b9a0fa484481b28163024c2928045002a01bc8ab84630d6611f48788c9d129e252c20481b31102422447f82d5232d024e00a806f08fa144402281fb012602c43d6906c8163005423e8c9c81272c743d685ad0eb2380408d8ac080df01bc00a80450dae07ec35980b11582024c443888510fe234c37b8c9b14fe039c583864f01722c3a073c47d13ca0fe464e9650812701bc01f80b1012e1d8400a80450dae07ec0498b0f11e614d457840938ea6118c3738645081e133c2de809305020642058c6b3008a1934b92806f002a1c7c57888d522a249bc57e406f802a01140fd806f0e3e024e23e85110b76327483485c7012501be00a81fb08fa144403785bb193a41b2037c797007e07ec022801508fa144403785bd0eae1acc2dd8c9d0bde37dc81b8197039a228447f8e0b07a61dba037c5bd012e1d8436b847d0a4a17a403c85bb193a15142a1864907f23d0c0d08332807f01bc00a8b19007e16f402286d703f6039c021814515de056c44391510161056e2de84630dae133c2078419210e2c320a2cb190b7a11f42f4851100f216ec64e8afb323661dc3cb88872355039e2de80e715de17a403c8afb260261dc44340e78eae16f423186d70d66039c58688c90832133c44488852242234c88d82bb0df9039e2de86e70cbe2284058d24515f501be23e8511007e005402281fb00de010c07385bd08c61acc23e80b1161e195448f972515e222e40a240b18dde16f432f846308fa02c40a2c8af114216f42f480790b76327457e906d0c12169c3cb857f051d039e2de804508c61b5c0fd86b30e4612842da92ff256e2d7447f85871102222c45c9651099e5c9c1aa95b712d901be01f8015008a07ec03787570b7a11f42da92ff181223fc48181cc80df00fc00a806f00f217a4058caf10aae2bf2037c03f0b7a0054022815b158100fe38f847d0a2201140fd802f007e024c2e3858320c500fe23e8015008a07ec57785c7098d005601f804503f60054037847d0a2202c4b9388d510fe45443dc865908c61acc07385ad09221c7c705809315ce06542de81fc827b5dd402140e7807e01140fd801500de02c436b88b307f21d7c07392af0c321522073c0150f021a5c03781fb007e011423e851101621ee404980571796) (ReplayFast.packedGroup 6 0x408a01bc5fb205d009607b80831ca5007e6e280fd01ee03c47df8e531d6657f4aa084950946162a00ec5fb0bfe40bc29e902a801702dc045801f2056492c301902f01320094c8c833d1ec6405c08f812502da059c7598091058a3efc00e831b203240cc01e813303621f8c005807a804b007c8158167249602dc7fe8037004a3d8c03081c9038e405c4e38eb3137e02440f184e5058a203425b8fbf291240ccbe5875513c259da030c037003e04b2012c01f2056180c817924b011606f40124037803e40ac301902f2496022c0cb8037004b56acb33967d1ca617c401288ed26b100de04581972d86077400f924b2056180c81780991b8a3d8c0cd8eb32a0a02ec729892f01f1007e6e2816f003e071c31c401fa8423d8c759819b0122007c80d81211dee057c08a8037067a405c1628fbf03da408cae987e30fde04ba01bc01f203650847b18eb3033605bc0309017039201e200fd4211ec63acc0cd808b1b8a3dfc0a98ffd006e3efca108f6302de022c05b8dc50952007c4cb9023202e18144df902f1dc61f520a9c44f0e960cfc83781da82670b2403d4125838e04b2090cdc50c3101860488ffd137e059420a8061058a13041648fbf204606547cd411f833a047a07cd02b24963ff477b81670006009411c80f92cfa1fc49e38f62823f0cf480b40b781fe03dc07890231ca65414759408b8ade01466e281da806f3acc01b8165069a0be42b9816f2842113c7b18091058a02dc80b84b73252265a01bc9c7205600dc028803d203217d4925405182ca03f41f04037888a01449e19022804b3acc4e38ffd1762000c6e1800d023e065c0cd98e1038a3d8c09295a72056022c7cd8025203658d40b58334804b1454143827b058600dc11c816501fa10ec4ae927f019e44142c18d29306e1334012408b8006059404582c50682405a08fc0030472059407e81e3101a21041a940b79ffa2ec40b284e48133110421d85ff2032406c818849b09b21442044c1170096066407f82b68107371407f80fd01e2408c7df8eb32bfa57043668495053216442c5954080ff580c759407b867e3e6a033c473076e18d42db948880a310ec220901b07da4062019c7610ebe1eb43b1875f073a22da009d2650066102c028871d0a8e1d8c00985b91f4a648a028c033002616e4362840b28a24994855847100a2020c03d82010cf2083c2cb8bb9093222f403386ed072609dc1ce406780a2020c03d92650d8a102ca288679041e004c2cb8b9f0ea1014620586c524ca514403b979f2b8200cc00985b9215611c410080670656022403f843508ba114433692d72c7a0554b3c84f300a20e143768e990f4e000c884924b080a136c16c830102be4692044c40b0d8a4994a2880772f3e00cc04380b709321d2c0ae407788b6143c043406788161b14bcf95c12156080401980130b725144932847100ce01fc21a845d08a219b496b8155089659e4279805122121bb474c87a7080a000c37a91a505b1019e20586c52f3e42ac1009451010e02dc026c0e903b500ce362840b28a24994019845b0a1e04e40434033802614dc26a840b002614f485586c528a25e7c09c92650b720cc40198bbd124500ceae0847132c24b5cb1e95f70cda0e1427986ed0f4e125c92540138d8a102ca28926508e212cc8d3810b08b6658433c85970272152a006c0130066013467e809919be044c0068db100ce01dc3fc804d19fa02645108cde801b047c0448cbd001a36944c28012823f004c0448cbd024236a40268cfd0132337c308860f096e13846db8559084221ec4008bc281131844309804d19fa026466f81130112012c08f8c9701161ed43fc95630066004a090c00d1b4a0fb400995e71b6e14ec2fd8db4823f00346d294dd0025026600681b280cf1534009800d1b4a01340338cfc811300346d2803902a6337a033c5530aaa36dc5188da88027004c0c98db48027047c6d8800d0a763692006c6110c1a004c0068c8d1b6100360338dad001a00ce026803319f900360068cdf009a4db467e406780261844306919a801b004c308860d001a36ec22183fe801b004c308860d07fe019c21f84371b5a36a40268cfd001a00ce0cc81a1034a346c65e967d1b6d00360068cbd020e1374690400d82e60c6c6b4845d009a33f401983ad19ea36240068d508067184c307810b192e00cc6a882c3114e0842019c64312461d146df4013807a013467e886f10ce208c3ef8013086a019c220843f088610dc6d88dad1b7636a404c8d690112337c0998107021632f464b81a113da580c15c82c3096e3544b3f8033176902263fb804d19fa012c3098611022604843d98197034202244a68cbc8267184c307817319ea056a04cc013088636ec21f8dad088236c442e87f5009a33f40bf831b02e64f4466f40138132337c00981911b61026601e885d0132219c3fb8121809a558c67e4099809a33f4025817f033206840d18d1b197a368445a8d6901fa01a411c822d1b120cec6a8401390ba1fd40268cfd002658dc66f401390ce004c68d8121192e073c04c9559023d048609085ff1b6d04860268cfd10ce004c68d88650fae1f7c0908cbd0342580c25b86071b5a58b423e851080271fdc0268cfd02fe004a00ec24d003901360998db1039a35440fc816d009a08c41168dbb1ad20c6c08fc6071b5901360f98cdf0072))) (q (ReplayFast.packedGroup 6 0x236c1a140df96122a945e096a304b201e42e28179218e5e8455c40d581fa03542d680df154629d41af8ae701ce321457c40e787222ada06fc0df0f0616e43d6808a81bf170c06f80fd01aa16b40738a6b0d7e47fc54f8013154a1c9c97092cd11ee015c8c3908930e246148a291af13bd039e07e85c30b5a0d7c8a783b9071203c407b8aec81bf03f406a85ad01fe044c20280e70b86041c555935702ee037c58941078d7e47fc2e187290e464b8c083930f0db605dc9ab8a9f0e72015a073c113080a1e0c5518afb07721ca4391931111fa23dc45490892d962bdc07391ae82271e0c371811315462bec3948723262223dc844933307aa1e22089c6e30b86041c55581130e0662ac88e41138dc6041c966931115de23dcc8e9089266601e2083c7231bae2faa07fca7514fa29ac2e187290e464b8c84c914514e605dcc8e994926ae01e45cc841d080903f62dc8b150b7229fc0118ac081e31b541af8427321a148a06ac5b901aa2bf42e18a7f04b225cc4bb83650f0616b423e80f101fa003c47a813f1212228c41490a506e20dbc0bd8717064e168c23686810fa662dcb06829303ea0e7400493270f5503f62dc80d5074a2b02078c5b906ca125a06ac0d50b5a03c45fc807900e6170c06a83650b7216b424b836501ee015c07c88f7211211fc2029871156503e69bc878714f503de398851f259223dc3b7867d0d024a9a078c78314ea2b641c7828b26f223dc844892d00f261c42128de5235e2bda06ac5b90b5a035453a82c7156d03561b2849701a9004e969801281d7034c419993281c761c403c40cb8b8a097205dd6a300f102de5698015162902a612f82a32705026636a873110a10246476808a8107020cad78091078e022a048c0830efe0e5c93a95af01160f14075807881170c74046800281071dec34792752b5e4a843af807f0f3a020c5688ab1159e29bc0918ad481071d7c29a80831e9a1d7c95095af00fe1dfc1cb805724ea56bc0458dc7035216bc2ab904901c62c6a045c77f072e49d455e8b1715520e94045904881071dfc1cb818f0105023620281b503760252045cacf0b5e2be2041c08324ea1d7c03c8fad05ae0bc40ed8cb12b39020e3af80791f5a05bc0ed85650cfd01fe995861919a901ee7ce8fc705863ada03ac205037101a63c181ea80c3174c03a40518ec62dda024c76309fd00f63af89b28073052435240378b2a165c0434025b0662c6a00fc729075e104cbdc401d8e3a15da005c22f03ce05f44684009807a007c81580090bfe40c2004c01f0012406c925801f2056002c79a85552cfa3d8c00e8ef70016009479a4009803e007477b800b1e6a0024925967d1ec600960cc93b6801313a400f902b00163cd400e8ef70226055c2a69593203204bc3f8886d2496041c22696210012144a00fc0252062007c03040258092009400f902300163cd400e8ef70226055c01c8037032e63840d1966f2502405c00184e9025e406c3f889c9045a08e47cd833b1ff901260058f35003a012477b4025804a007c811800b1e6a007477b811302ae03fc03498e100a101a60058f35003a3bdc07f82b90226055c025812f00a21fc40d18839202e0b7c17380031f3608b4c26850b0629014609790ff328501267c48f62804b007477b800b1e6a07749b6401f803e3d8c22c80252826394c0058f35003a3bdc0898157033204bc6ae87eb08fa1f7c0244025803e3d8c817801d0bf640c40058f35033201e401280511ffa06dc80b81cb1d6638d477b4051a05e116400f801d0bf640c40128f6300163cd40cc8ef70226055c0ba81ed1f02000c3a5903300a2042c0838e530cc23acc721812f1dc61fac17d87df0a55014611d800b1e6a066403c801d1dee044c0ab80390096289c0438f9b0492032c7c3901703ce072c75980912ba20b0c3f1840527ca1edc05a901b07ca26c2024c4591f3214443168e53096e01fa00fc01f2cfa00f600598e1006f007477b800b26da3cd200fc01f2cce394c818800b1e6a007477b811302ae00dc01e81a5203616fc2e3812f0fd61f7cb018eb309ba2b6201ec00b1e6a069400e93b71ded00de0058f35034a00740248ef6803f00dc818401d80a2007403d902b0a7e14f480c902f0c0a408c085801f088610dc81989cf2035007e03d902b02e6014429e902f0c0a408c0858459010e08a429f9019007a007400f800b1e6a056402587cb00d21f8c42e808308fa589c1fd901b07ca579a041c07b205614f481786052046116400e801f00a2002c79a95fd09ce53447598a431ec501ee03d90190a82180c817407b8afe007400f805101063efc084808b011a3ff40b8807b076a492a03dd033046e01ea00fc0ff01e2408c75984e1003d023602881091b8a08f411a822f20663e1c7cd82a103de190432b90f6810703f4045823901063ff2045c57f00a2002c79a8159009656443fe8603249640bcb338f632826045c0cc844d2b52406a041c23300f70cbc7c3405180f614dc028407ba05e10043bf902f003a002c29f853320321814811845900f6293cc70407ba05e18148118e530916002c79a807b1ec6045c046883f0fae1f4c3fd8865100602a4b1381810a9a406c2d884d916a600bc58a407b9b8a59f4759962d0fae2194b13901b0ace5aacb47401d803a40c2005c00b206217ec2ff902f205614bc02840618c02) (q (ReplayFast.packedGroup 6 0x29ba0b6c01515a100a606d96ab210e089401489b482d7422c3c641678e66005a092d7d5085a188413980348227125c089407580ea000a03dc12500f50596377912482c70c440d581a71d49057e324833682bb093c88b415b82ea1d2cb0941598e92014a071c0e300ad055ec38805681f32b2400a8af880ef03e403b918e82ab37940a9d6a30293171c11541338de20182097d0c72f421a0c123412d806616ea092c6751d360b047524121826e14fc1fb411f8dc61b6c20280db1575045653683a514d5044e1ce800881db2f9c0764107b19e5e2a079c6b108d21b5c2e08b510a0a07a4c2c84d1099e182411d80f3087a0e0a028c2730ca60ba4179403ba31a00ec13580511ffe5a743d68631052e45f201dd69d007503fe9079515162501ae03585fb05d9035606a8c4f0b7e312a06ac5c70b82316a060c1f703a601e2018ca7b00622a0402180c101aa29c436b850501fe29dc08383f9116629f4089988114fd044e53b85b10e4e306c5c9864d317a3112083ca71008600cc0838a7f0b621c9cc3d89590afe4abc539410780622a040199257291a1e945ee8a7d255e1ee453940ff81aa29c406080311502010c019840b24ca193405c8a7f09da16c45a882cd11aa15fc8a892af30b229ca07cd26508161b148c784b308b6503a06ac03101fd03060188a81008617142e097948063010c2e18a7b008600cc0188a7f09da030406a8a7d002647fc53840d5a4ca193485586d50e525fd4391890d121622e445486f7258213ec294918f04020462060ca7b006229fc27686d514ee030453e87292fea1964b1d838928b1030653b803114fe1c9c53d84ed0f06010c47885b123fe61d4539898714e223dc292858f0e5e0d7c8448a793152523c02f40318066010c53d9257291a03040188a7701aa29f44d4937f07f24abc18f40d594f63824a4683890d921d7c021803314da034c48688b925d614d45358523013201e4ab8864d2f1260dc20280b314e100c653b875f0afe00c49bf8a7314fa61fc398874912161864448919d02760742060d48d0f0600cc0229444812f140428b404995c62c643dc8b14808700cc57c804915f6027c57f876100862bf4364871f15ce1cb42c180b915ea1ee44ec8ad901130fe423886ed234e15d42594043813e2bfc3b080430a6a2b9a021caf900922bec3918a75008623ac3df89f1156d012657c8a750092022457f4049812e495c53a8ab700920024651808a812f29d457c803301822b6402386d7012e1e9455b8afd00920c2c2828bf30e4e2bd420590ab0402152c9ce813907e9030604f8aff2d46632403c409f95f229d4044c023156d017e8c284ac80930e241c8948d15f9010e8f787710c9a499457a4033806616e402180d501122bfa021c03301aa2bfc3b085b903b60d7429b88bd066e0e741de85030e32335411f81ef0d8a0a74355403381aa16e4019805f0092010c0ea835d0a5e1eb43a8404396362c5c3b18043097e0872024c5b9009202263d88090809300cc02f85ad03aa012428e830301120ae418e808d011603041c490a905fe22f41e18797067a063404f8078818316b4019805f03aa1474044852f01f2095435f82b9011a14dc9bc88ff1052030414640f98572023453d86d92ece0762044c4052ef64d548c4838902ee16f42d288a3120203e202fc5b914fe035458e85ad0e3e2b0458a8af1061613b402f96a315c60984c2c405f8b7248ba019c0d50b7216b40198b1d00be015c0448b19020e01e4b518ae316b62c52044c5b900660224917410783ba2b02044c0d50b7200cc58e805f00ae2ab453f82590b5a5a8c571985911422c54234875b09da1b5cbe88c51160e4b4c587405f8b7200cc06a871f163900ce06a85b90b5a00cc089811500be30cc5408b1b15ca1afc12c936128d223dc3898521162d017e08a8113006616b402f86bf071e041c02b85bf02421c8c9b0872d097e160c08f88fd11ee2404113893b112222a48c38447233a1cfca80856302b20d3c044412180ae205c5704107820e01e412c838f0d7e1494bba840502422e245704121aeea10142f4872326c223fc47e88c3322a22a4bce86d10dce2b746d38ade80bf0454089803314fa29c4391811f14e6017c53d411f8e4612fc506864d24ca2e6208ac113006616e42d68115023e04845388a7b0d62017c384849728d1017e02f949f02470c4c2024121820e26ec03c411f822600cc3ad80d50b7216b46198a8115ca1afc12c8469162e1b5c9bc828928d1045608980330b7216b423e80570a3e045447f88f7105222e48c381e511b229c434586810d0a11bc1c7893b127e29c455981df316e2b7c18589d328fa5eecb6f82370a164ed208ac49701f1044e01980d50b5a29ac5578a9f0e3e015cc2c88a31202233c54d40dfa93e2aa2019c0d50b5a037c07f803315561c8c988890101aa2abcb5180790b8a2aac2d6811300ae1cb42c181dd0ac5044e06a871f155d00ce2d680d501be03fc08380792d462c6c0508af3006614d2083c259071e17140bc90c70cca0dd4451870b120227da07fca812d4603c207ec1790b8a4d8486388f7230e1992078c07903ba29b206fc0d50b5a004c5cc80df150229acb518079048e29b206fc0d501be039e55796a302c5037e2d685b901aa004c06f8727071e27dc47b9187217e199403c96a301ce0f1428d40e786ba) (ReplayFast.packedGroup 6 0x16fc3c68909214a147c47a8895012a01942a6805b233a04ec0188023291a0e2403380450119019e011813b0f1a2424852890d106205ac1a68045080a1b8cc849210808b12c4364805b19f605dc9ad840309de2b7a01ec099012a16fc032854d00b62c5c540830b013e2c5c3d7805b0ebe00cc0338fc71f8617b43a280451f922c243278b110dd2191401e84d9236e47ca033d48d00b600cc364875f063a019c03585ed0de2186cb89406780b60c74a468033162e1b243af96eb1e2a0644033810d010a02d423886f1161200e41f58b110d4201848e1864f043243e40909042813f016c5408095162e0c2c04c87af00ca15fc01983b30d26120204cd2570122016c05180950122019402d926f114623d458b8a810a120c2c0ca903c8123016c048409580ca02642a68abd012a05c45588dc724de228c47a8ac32d46259204cc05b14da096412a8a9b321e101204ac05b14da2af435a875b00ca025442788f5158652341c4839715361a248478079210a2acc23486d70d190256c37806500b6026454d993b072e02547d84099912a1b2455e80650a9a016c0198099158600bc0cc80b9157e2ae439685832742276432c983b081e0fe48218ab317b6469a04cc05b0066495c3648a6d157a1ad42df80650ebe1e0c39886d5027e02643d793b1106201e41ae8b752d4a051c2308469085a04ec106842b1566467446690f70afe1014b5f8133080d019602d80650f06172404f88f5114649bc0558a6d15621b24019948d25d60e2454d813f022209644148831117201e41e28405157a025435a98a7143207a49dc40ab813e019447a88a324de016c07a80ab00ca027c47a88a324de008c56786c90f020e2428f87310b921e344868829009e12c448490a5112a012c083810f06f21a9a087c6810d16008c02d935b15520dbc0bd8327078a11b404687d3107e0a42083c0650f06027c47a88a324de008c56792570f5e1cd405586c90f020e2425881970e62172444a94ad11b205dc3538aa902f60f1420290b3211a180c1179633233903d60188a6e809f016c48e802312c5012e027804b0abd02fe92b8ad08157019404f88f5114649bc054c78300b600cc051c16f159d027e032805b013d01960328aff017e2ada032c065014602ac0548ac300b62a0420282fb063a0682054c06501462b0c02d8a810156101417d825512fe25ec2df875b0a9a03d458b831d0db21ad40318ad50962065c0838aaf30aa06c4572810f1af23eec3bb8fef0b3e27ac9dc80a8821f0bec0e481cb02a63c840878e9e82a71ad436c82fb06ba478c1069211105e1f0c41388df04a613ecbbf4107958603ee1dd84b081eb016c0df40ab80ca028c1e283b91085028e05f83bd07923942032c5bf0a9a1d7c05185ad00ca02fc6ef86c924ae4bac55e87a50f2e1e540178abf0d36160c7b94065814616bc5618ad5291a019455783790d4e12c2032c5af15aa52341c4805b15022b0c28f85bf25d20964426913311721a140328b168147147c2df805b0b4a22948e280a301562b0c54092e9155d02ae28f85bf0b4a22948e288a1015602fe1e484b08157016c54d8a6d04b20dcc1c483c9078e063c03c8405011a0c7455e8f5b0db21ad43cb874f24b22ac2051c3bd0a3e0ee420281b706ca147c2df85a5114222e441888290a9a016c15c86d9011a0c7416880a3077a2b0c4bd8a8104ba022cbdd816f09f6094ca4640a380b6330c7f7803302e605c41e184b0813b412c1ec800280b703ec46380a30156522c47c86cb0ebe56bc1cd96af017e16b402b810700b62b3c5648b5b158a1bb404e405b8146522c02d80f90dda06ea02dc8f9017e015ca4580a3015656bc2d681070b061cb402d96992bfa16fc28f855724de2aa407a889f02f2224403c855d02765e5a083cafb15a22c4c2df851f0d66142488840a3918e02fc46380a300b7522c0bb8107061a23e402b8afb0b7e016c450888115a21194365875f162605b401786b30a121bb4246864707f24e72083c18f11f2015c0bb948b2b5e0e6c07a81530b5a063c0bb815511ce041a0aad6a301f1041e02d8557113e129456540f5a91656bc2d6839b0e5a23e457c8acf11ce16fc02d8b03113e1ae465f88910c9a041c07f40a3918e522c47c8dcb11f2055407a80570b7a522c365875f2b5e0e6cb4c82690b5a1e4c0518405039a09b402640a3ad321e4c3cb86cb073609a4ad788f90ebe39b413381db0a5222f4074818b014617bc62e979682ab0e6c47c948b1b961b2c0e28b25124e23e402b8155059e4f6c2d6948b2d4607360b682eb01f2160c44d851f13222b7a0aac8f9124e055402b41c5a91623e42588dca8377522c365839b2d5e1d7c04ec09d01d213520dcc4812a0e02f20dbcaf917462c5a0dac3c5080905b60b68b1283672b94588841915e506c612c838b0eba1b5c282830b2f761ad446a90a5104e5f1c974836f2dbe118c233846b06520c9cbb2883e83572bb40bfcaf302fe2ad2008c0830ebe056400841a18f5e000a097c1790b8a04ba0b3c5b102cd053e2d881790b8a053c47b97ff0e121c2c99485a4833b283c9408fac8337421c442980483331e940414195a372000a0c9c425097a17b20c8c10d0ebe019cb218d4f225106060118ade82ff008c539417d8daa1d1c37b417595f2008c53a4173802a05ba0b8c015156105be56a8ab10046)))) (q (q (ReplayFast.packedGroup 6 0x47c39880830b5a2adc28f80450a9a4a9c18c84651216243c448856313a2160c05f4011808a00e41cf854d00b6004401e803f0082022c001804b224e17b404e404b809e0c2c0284041807a024201fc39f128a027201ec4b1007e00440228039073e153402d804103061014027805103520c2c0118aaf04b2012c07084252dca2c44369804d00c600f2026c183080a1bc43af86c90099014658b83a51551013e02d81151501010601f8011008a00e41cf854d00b61d7c0208405011a0ea40ea8a8115fe2c5c35a82550db2018c56a86c9009611c402786fd09f6014485483930eee5bec298910080a30c0c0ea404f8a9a0114008803f00b601040468039080a0ea458b8a8104aa012c36c8aff00c62b540ea839f11aa209c027830308e21b243af90a90726137c129404f91aa209c2028b170db2011457f805b011a2a0412a806315aa15340258471096e1b2401c839f03aa065c3af830321520e4c1c4825309c6117cb6f404b80b62a0435a8aff0bda2b946bc814c8083004443c803f0a9a004489385ed008a00e402d81d526ae2c8c0bb8041036605d40d6804b2fe616bc20c818101e9012e02d8b0b004629e2020c3d91fb100fe02280410072153402d87a516262bec53e802f007e147c35a830b15a212c4b518ae103d2141436b846911aa234c8a888850b4616ac26785ad02ee10644cd86a7161a2aacb5983a1080901162a68de50292172c05d40418b061cd400880390a9a012c36186c90eea1ebc02080ff0ce2013c0178af9008a2b3a027cfeb07a240a2020c77500b61d7c42986190081012e01c8011073e15346ea804b21b2013c030852f2c81013e6ea8039009600441cf80512c82013a028c5830eee0102027c039073e1b9c34c858300221d7c3c08fa9065a00a4008858300721cd402d875f080a02341d08f5922023ba45548575007e3902025cdd5009612c41cb84d50a4e153401c801100c2160c1cf875f2d4610cc0328051009d0196008803900b6101404683a11fae2a9c20c8a9e80a31bbc0284061873e1d7c0178aa907420e8c20280790dde014426a804f931a03a2025cdd50f02012c29784d4809700e4008858300830f64b7040118a9a010402580390f5e016c033831d073e1d7c03080ad00f200a45ba81db2d4a0d744e5925105a6052c12082db05ba5bac24e85ed0646013c3ba87730021018602d831d0ebe453c0ea827126ae1dd43bb804f0686441c1a5874932e206f405e404f85ba087c14e83928083016c18e97910a9a016c02586730f4a019c2cc831d05f21d7c02796a300822c4c57d8a7d15562b8435a82590286036c586404180b6012c3d286730a9a019c2cc804f2d463c5418e86ef00720e7c3af802923a20104030869b0d861dcc07f90648083135428e804b00ce1e943af8039073e016c18e80290b061cb44c696a3008216f42a686730b321bbc09d81c70aba224c43b88c311d2019416983430b9e08343ba862101f2011409540658dde0d3419f874105ee0d1c07f406180b60d143799796809f00e41cf854d0ebe01e40c783a3155619fc2c18592809700e41cf804b0f3a016c02792572371013e02d831d0a9a013c01c8de500c217c40258065073e038427986a92d4215343af821f093a052c67d829d03b501966f2804f00c217c4032806700b60c74212842e80cf016cb42406587e61852030c05b063a0e7c25883d72fb203848089971067e0914278404f9bca016c2f68f1520e2495c175404b80b60c7401c839f0a9a1bbc37586f12d0a0b8c2f68f150862130c06081ff15b22b9456f8177131500e602d8039156e012c0ba8afe809700e455b805b14ea01942a68af9005e0c2c02587a515f6160c027404b8072019402d92f9048500e6032854d00b6025404c80390f4a012c03082f50066019c22c85610a31019e364805b0ebe01ac3c98619138a0aa2030c09900721e942a68065012a011402580611626160c02d8a7b00ce0c74bc88aa907160212033c09900721e942a68065012a0114025806116261d7c2df85832082076c3c9805b14f61b247e1808d00a25e44554869b07163d9480a81790eee01e4b518adf01d25114a158b0313fe2c2a030c7a500b600bc033831f00660c2c1d986c900b61d7c18e86ef090212acb758f1509c20864026c0610099013e0278fc2810b405425887772d463c54240406780b6013c7e1830b01e9013e3d2805b063a5e4425896a31e2a06e481a87770a0a405454f838b14e1012e04a809900721e9402280650a9a016c5378acf15a20c2c01785831f860c748dc979103722a743bb838b202901162df926f0b5e461c455803f1626160c30484b12d46339a01fc561007d00e604a851f0b7e019402d8039007a1b0493784650b5e22844518881117223d458b8a8103be1424185977f310605cc65c91112f761234258840501c2193422186d307f22c4494a95dd161243dc32e861f019e3a5201ec05b014500e628f85bf00ca016c3af847d0d9200f439888f51146225402580670afe16142c080a9291a01141d98603063a1204255988711b20ae4b758f15021a138423082290de200e4325404580b600f4033851f11ea11f404a87310b7e1e34054804f0062008c2c085850afe24248528895009601942a6808d06120bec18387bd0fbe12c40ee8603008a12acc4381c701a23ad2033c03d0e62) (q (ReplayFast.packedGroup 6 0x38c202401f8962007c02f800f071a5a8c01385ad0b62252c4a78ad904de1b5c28284052eea015c01781490052221c020c7bf245642b457a40298ec21bbc27a847508c20f2c13384cf09a2103c20c80c715ee0bdc08980d704425e2c23b8119026a1032013d6a30d62017c007838d0f0e23fc47b88311172461c0138405060a141c0f4893a804f22e444596a30ec2099c1e586ef2eea13d402b84610292236456c86d70a0a2d4426984cf0c9a4b1457b401f8f06003c1c680c90f0e23fc47b8901111622e48c387c109625a8c020801501f2484c49989370037006c079400780be003c1c6801f00f2001c0398af92d4626ec56f80570162205c3938317215a2c0a003c0071625007e007838d025e2be2003c06f003e101400383c50961001e007838d00de007c202805f03ba01e400383a501423e4402b93612e7a12f409d88fd069a5dba003c06f013e077403c800f071a007c2028dd3005201cc4b380070142055c0134073962e01cc57c406f80de0154202406f801e1c7c02b806f0b62252c4a7826f15f101be396858300be003c1c6880f0c9a50fc0ee80790792044c07f401f801e0e3402f8279003e01bc4bf8b0901022c4405080dd00ad01be1c682bd00e61adc57a401f818242b4064801e80bf01bc02f8099001e0e3405c80752eea12c203ac00f071a0264037805703ba01e4b518075005e0054008811d01ea0c2c7dc8f1508a902e6202808d063a5c8a03ac06f001e0e340ee80792d4629ec56f86bf102e2be2037c09d0079017e01e809d007a026400787610f2e0f1c051838d011a0c740ac819e80431d0c036400f8042003c0734021801e2abc03a8a9f0172017c3848727154a2aa4551806f153a0084a3440b980ea1ac4554405f953e017c03c807501be2a8a02fc00f155e2aa40378a9d00ea1ac454f8aa300261c243939469154a0086856804c80271ac45068045027a015a007c07515521ac40098aab001e2a7c8ff8aa2802701d439180b8801f01d40078aa70e5e2a8c00989071539003e0078aa50daa01d49698667153a4ce40108056801f003c551401380ea2a8c2d885c315522ca4555800f154a102c9768012801f01d42d885c316522aac3c1872730ea261c47888f70e5e015c8448aa70256017c0074007800e2c4205cc729024a2a8a010c0211545015605188ec804f25ec032897f155e2b0c05c805515c9002e032807500e20e9439a80a3007a1014b67807101a6243445d806d0caa23bc9c284050e6a028c005805b02221abc9c0945728b6189c1a8830f087227a2005c61d0d8e50fc9768209004e0ad46a5813307dd001e39486d50d621c8c95f8abb0d621b543948723257e1d643078655000e235c47e890b179a0d8c3b58e9d2fea5fa417c84fb06d20e7c1d885bd080a1f3c03c84bb2fc62aca003c6550d621b543948723257e21c489088a92e9e5cdc31f84b92e9208bc21d8169069a051c0a58967000e05f41c4800b02025af45b2891d24fa254a0a5c72311525d241a691212e9e083432a83650daa1d641cf83b1069201e40a880570a9e0d9c42441478e4622a4ba4834d22425d3c10686550d621ca436a87591aea437c1cf83b106ce0d2403c854f02a20a0a097c5b1025d050e8a887bf0309033e10280cf015a1e6c4159500823f028c0b0411d823a032207ec11f2502450201cc0a30071037609f8b1b290a2abc57f85350c6e019404f8f91070e00f407e8e1d018201e42f3819316120374572413f8b1e027499540c1818204ec57940c19636019439190ad183a50fc56a80c10c9a424447e88a923dd04ee032809f215a14d461d8222825b11942d987e50b5104ae2f38ba0824b170c2d88986814301940508b1a8243059c57c40e5815a039208fc27125bd04762d88042822b014429485270d9a10a41c94011802204b2024c0110091044e00897d2816f004405b4111802206ba087c0112005043600891d2820f004462940db80223262068c0110535033e0088e368197004423d40c980223272062c01110d503060089968817f0044be240b9802260aa05ac01117fd02b60088b788157004491740a9802225ca051c0110f61027e00887a6813b00443d6409980220e7204ac011179102460088b188113004457e4085802229fa041c01115e101d60088aac80e30044560406d80222c3a035c01115c501a60088ad280cf004458a406580222c72031c011181d01860088c7c80b700445834051802216ea027c33d2d860cd2026c011092d012e2b480c4808b16c4bff88ff1172222c35885c10a0a4434889871313a90106562801515bd00f60898011807a00443af821d0082004447c80571286251c5738365072e5e44a468405158e2bb400a85af2d46032c03c40418022047201ec7830022016c47c81aa80730c7403a401980da17fc038401791722274b9c40118a9a1d7c01c839f008a004455b851f007a2b0c00b8abf157a1b54c3f890922a2382c55886c9291a0e5c0c18069080a2dd40ed835d2d4a036c09d8527041a2aec00c81250de2032200bc03d1baa005a01ec0170022153402d875f0f4a2af455f8dc70e5a160c364803301722ae4c1d89d901122aca00bc011156e00e41cf854d010616b401e91c915761ccc0208abf0b06005c55986ed0f39010655e803f805e4caa01ec01100720e7ca538ac300d21d7c0c1840501b6) (ReplayFast.packedGroup 6 0x12bc1fe801e8073068c0d382c11ce900665fb8096802b0ae400a81970406524c94040158ec6006c213401380061d8c009801500321e5c39b8f07003704a49b34019802a004c0cb800305721d8c6728a1525023104a4983790146056400c401580260ae400a8197077a5c1c07e8162802b000c3cb8013032e1d8c15c80150282012c38c87630092046cab888110cce2cca00ac0a30005004e00980790006001c36c83c32e1a0474051835f005e55c401e864d07120762009c0ab00e2000c05196a3323a001c05b806b0112020c28285c108d21a9c00d8177002645c4a56400380060ef400a40038e3e0ae4ba69345000e047c01c80d101ca000c358872316de283412140498ec6057a00ec3c102c9001e98c804900f2001c2f489bb017d001e57c80670b62012403c804d000e027c292854d02a2076c6888e17276e14f46794007809201e4c8e80490a4a014c03c806702a2076c00e85e7000e0d6a029c05315f1013609f804980f22be403385b100ae5a8c005804d181a301cc2c88a3120261d460f804917fa0d5c1c48092809b019c005805707862be4b5180d50b6200a402a876f11ee461c0268177084d015602b83c32e1a019c02a8b9880af2c5c57c82b100ce16c457680f700522af202ac049172101362d394ff08d2312a024d0ad002200de855820124ca092c20586c5009251042a5871d0a5203a422e8119231e12cc085809b006e021c87690eb0d290126855820124ca092c09b8139023201da01fd6e71311008678e82c31cf9005601f80490f3a1bb436892f90042000c9ac831d27c201349fe805502122bb400a80571805005613c8059032e0bc4602867b002a16b4077850507a6030c041405980f206749a580ec809b00fc0248058804300fc024879d0dda4be4026802100b300bc576404d9776300a010c03f00922bb401f804925f21cd402c8095175226dc4dc86b100522f142d880210f0e221c45688d5009a23da02cc03f00920c1402bc0630d62302c01088d516ae1d3201fc03f2655015608293fc80a716c4033403f807e01243ce86ed0afe00bc56f812100cd00fe3ce86ed23920124995802f18aa01846128029007e31ac030881706ae1adc621926518e100fe8e48049265600bc612879d0dda1a7497c876102b6040c0308c552912093c88b831d175e00fcc8d8c4280931e7c2f480790f3e17a402492f90f3a1bb40ce404da30e03ca024c79f0bd21d840a2404196ea4cac5018998807f14bc0ed403183aa0262014c005005200c401f839114de29d453e92ff11ee461c9378a73323a12c2018c005006200fe07d970c80630e440184029800a0e240148079007b1d8c1bf830303b500a600287630712065c1ae820700a61d441de809c804f115c25a40218b6245443df986d03c9007e051879703aa014429b86c519a9005676386071d85002e005805680271ac4357805a801f0014561400d8baa03da005c00500162b0c038854d156e3c9c55e97f1014a242455887bf001a42b4c3a8ab8801b002c0028ab715862af4bf889090f7e429448686d50a9a3c9c038800f009a026453680f7001a60644ce400b800a2af400a80130a9a00bc0058761078e55c410380590131005602a8013801601e40028071001e10140a78ab680170014b518ab32d4600240028abd0d6205c455b8013102e1c9c02690ad01b500260388005800a002438f80568013001c0058009002a012402d4015800e002c0108009014600f2005c0050176001c0cb80aa800b001c004809100ca1ca400783a50152027c01e800b05725f0c48588a9000a153404485c3002a193429a8dd31c3a0f340e481c30bce3444697811703be078400f805b004342b405b401f8e4a106c39d834f0b0e205200ac2b9287e0312002c009000e0244005809f007a003c02b858300ce024403287292f86243441882b904f2027c1828005018a000ca1f820926b25a2c8e896130c6e27d47c7400b8012027c01e80070122019403380d3121a242c45c88a90016015c3b8805b287e1934a3690ad00d1002e0038065080a019c004809f007a003c1d28091024e0054282806b230a002a00ad45b00b650fc856864d020e13aa004c009013a00541e48020802b003c00a8057003e001c04480672c1601ac2e0850500425dd42f4840520720c149f08fc68043001c055401f87420e8c0914015800e003c05580672d4602dc03585c70a0a1b5c04484690036016c3578015080a007c03680210c9a1bdc0cd88d28043019cb51806b0b8e14140448469016e006c02d801f00da0054057401f8e66075a00dd2650cce193401040158c1a1abc6f04009800e0024033808f007e001c2f480aa8013001c032803d001e0e94004854d0e6217243c6890d11724cac665835d00ce1934a368069002a01ac00d84fb003e1014182800302ba036200fc00700ca02cc2db85f11e65006e37f8305015606d41b640158a0a172427587c50d5e01b44d7805a80134cf402b4007800e1ac402f800f071a007c00a801b01d600240978afe80370e342d88f9101a601044844009802a007c007809d071a0024358805f01d61e1c4bd897f15fe23fc47b890104de222c45c91870f82009c57285050035009e202807904f216dc37880e119a20174656810d078a4c8a00ac01f001e1ac41c680c901d625ec4bf8aff15aa09bc097801506ae))) (q (q (ReplayFast.packedGroup 5 0x243445c801104d6020c3b1914102ee02242428131005a1a04234806900d616dc12d8404801300240554015800a002c00e92dd2142022a007d22b00310026002820b00f20014005801d0b960024007987d12121efc258801725c22ae460e83b90115003e002800b000247c2004c005001600048f8800500165c3403c85cb30fa242400e800500161b543588763011603c48508023071232140a1963b0082010c05a4005803a4cf400e8005002a022c007801f00f2006c2ed86d5000a0024358914f071212c4b1d8abe8037001400a800115022c6c00f8009003a2b0c0df8029061622c400d401fb23a0012007c005002a000402340058e3e003c0028009157e2adc3948723024900261af8008803b0274000871f0015006e4108b10803300dc55c40178962043a00ac0a3072a09ac3b18001002e0dfc00c8014802f0e54135970f215222d4000876306fe01e400b81f1003314d42f840178ec60cf44ca8334802b09ac1ca90a90076453c1bf835f2ae601e402781f080275e242024011810a008c0384003861600a491588ff0e4e005c34394a480031d8c000918926aa000c00d801c800700041e0809322c6028c138918900065c3406586732b562dd2000c0010809000e049970d0a4a00c2000c00105720c74a5082b900020c7400183c32e19000e1de80010572000c18e935900220a94009883b007e0d7c9a540138ec61e4c3558129014d004600082b92d3a0c72000c3bd00021e8ca49800700260bf4182800305725c340568b8717061ac4022870928d20e2415540018002004c008969d21e6001a008c007060a004400180a3057202341c4873500e22adc087878712021f0447b918711fe22e44458793002a582c495892f01e62aca00ac5ef0c2e3832008c00705fa0c1415c96a30bd206f41c083892e1a001c0568b87170a1fcc5c140018026000400894b131ca0e2400a8177057201e42f4970d000e02b435880ce802b001c00894b117ba00ac00082b90ec6524c3d1807924463d14b2f80bd004e0142008c001002200543d19493000e004c18282b900f26374bd7965f00fa2acc5098505019a0b8200ac00700260c1403c85e903825a8c0388ab5156e2acc5db87f2802300040038013000601e4b5192232f2e17a43c98187031200bc01a80110032266c2884011830e01441fe80108003001c0098305002a0004010834500063a1c0cb82b90ec604a4b7b883b0dce07540c680a7021e174c13a8115003d00860cb96e6800300540cb801300725b9c0018015002600840d2807b000e0c1474381970ec6043c13a8051000204a494f40018f261d8c1bd848705ca115c0008529053a) (ReplayFast.packedGroup 3 0x1b540088083001e1d8cc4392a700d61a042db801280070014005970d000a000c55a800b00022b0c004801d01164284b6c83890019000e007800500160004014801504e200640bf914102ee06a4096816f00362a040198003006e2c2200ac0050016007400a400f800a002c00e800f002b5c34045400f800a002cb86800500160024b6c818902ee085400780150712005c32680010ec600740bf81a9025a05bc192801b00fe009200dc02301e9003e00a8389002e0024002800b0002007455a8ac30032022cb6c800d82ee2adc79380a5001a604c55885ad11ee003a00cc0052e1a002a00bc00500160004032807101a6)) (q (ReplayFast.packedGroup 2 0xeec004800500160004007800300ca01c436a80d3121a22e4008800d020e5e2437c883708090046002800301060224005800100ca0044135800900d611a442a400d801a0014005800100060194008807101a6243445c800f0ec616dc20283050c0a1bfa006c003011201c4002800b00020194069890d1172) (ReplayFast.packedGroup 0 0x1c002800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43157 : (runProg 6 (evenMask 217) (s43157,get4 s43157 0) p43157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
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
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h48 h64 h78 h90 h91 h96 h106 h109 h112 h120 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s43157 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3430,Z7700,(R u1 Z4 1)⟩,⟨(R u90 Z899 90),Z4534,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1738 u42 42),(R Z5596 u96 96),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u48 (R u16 Z2463 16) 48),(R Z6669 u64 64),(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩⟩,⟨⟨(R u68 Z171 68),Z3675,(R Z7851 u64 64),(R u68 Z171 68)⟩,⟨Z1087,(R (R Z4767 u14 14) u78 78),Z1087,Z1087⟩,⟨Z1931,Z5867,Z1931,Z1931⟩,⟨(R u53 Z2724 53),Z6913,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3878,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1189,(R (R Z4889 u14 14) u78 78),Z1189,Z1189⟩,⟨(R u48 Z2035 48),Z6202,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2885 u64 64),(R Z7169 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4048 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1496 u89 89),(R Z5115 u96 96),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u48 Z2247 48),(R Z6489 u64 64),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3209 u122 122),Z7509,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3503,Z7756,(R u65 Z23 65)⟩,⟨Z956,Z4612,Z956,Z956⟩,⟨Z1791,(R Z5640 u96 96),Z1791,Z1791⟩,⟨Z2579,(R Z6712 u64 64),Z2579,Z2579⟩⟩,⟨⟨(R u65 Z213 65),Z3738,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1114,(R (R Z4817 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1965,Z6006,Z1965,Z1965⟩,⟨(R u117 Z2747 117),Z6973,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3980 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4908 u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u57 Z2100 57),Z6266,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z7228,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4138 u96 96),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1555,(R Z5189 u120 120),Z1555,Z1555⟩,⟨Z2310,Z6533,Z2310,Z2310⟩,⟨Z3261,Z7621,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3583,Z7788,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),Z4697,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),Z5695,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2646,Z6824,Z2646,Z2646⟩⟩,⟨⟨Z277,Z3787,Z277,Z277⟩,⟨Z1134,(R (R (R Z4836 u14 14) u78 78) u96 96),Z1134,Z1134⟩,⟨Z1984,Z6070,Z1984,Z1984⟩,⟨(R u53 Z2763 53),Z7023,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4008 u14 14) u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1384 91),(R Z4988 u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2180 106),Z6382,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3077 u64 64),(R Z7277 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z746,Z4236,Z746,Z746⟩,⟨Z1594,(R Z5264 u120 120),Z1594,Z1594⟩,⟨(R u48 Z2403 48),(R Z6566 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3337,Z7654,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3615,Z7833,(R u4 Z153 4)⟩,⟨(R u53 Z1039 53),(R (R (R Z4747 u14 14) u78 78) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1871,Z5804,Z1871,Z1871⟩,⟨Z2683,(R Z6873 u64 64),Z2683,Z2683⟩⟩,⟨⟨Z327,Z3833,Z327,Z327⟩,⟨Z1164,(R (R Z4856 u14 14) u78 78),Z1164,Z1164⟩,⟨Z2012,Z6138,Z2012,Z2012⟩,⟨(R u53 Z2820 53),(R Z7106 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4032 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1430 91),Z5045,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2216,Z6438,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7352 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u48 (R u16 Z778 16) 48),(R Z4457 u96 96),(R u48 (R u16 Z778 16) 48),(R u48 (R u16 Z778 16) 48)⟩,⟨(R u16 Z1623 16),(R Z5520 u96 96),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2420,(R Z6626 u64 64),Z2420,Z2420⟩,⟨Z3384,Z7675,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3469,Z7720,(R u1 Z10 1)⟩,⟨(R u90 Z908 90),Z4542,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u106 Z1749 106),(R Z5607 u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R u48 Z2475 48) u64 64),Z6674,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩⟩,⟨⟨Z175,Z3683,Z175,Z175⟩,⟨Z1093,(R (R Z4773 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1939,Z5958,Z1939,Z1939⟩,⟨(R u53 Z2732 53),Z6922,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3882,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1196,(R (R Z4893 u14 14) u78 78),Z1196,Z1196⟩,⟨(R u48 Z2044 48),Z6218,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2917 57),Z7178,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z639,Z4080,Z639,Z639⟩,⟨Z1500,(R (R Z5123 u96 96) u120 120),Z1500,Z1500⟩,⟨(R u48 Z2261 48),Z6493,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3232 u64 64),Z7543,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,Z7761,(R u65 Z28 65)⟩,⟨Z970,(R Z4630 u109 109),Z970,Z970⟩,⟨Z1808,(R Z5646 u96 96),Z1808,Z1808⟩,⟨Z2584,Z6732,Z2584,Z2584⟩⟩,⟨⟨Z225,Z3756,Z225,Z225⟩,⟨Z1120,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1120,Z1120⟩,⟨Z1970,Z6022,Z1970,Z1970⟩,⟨(R u117 Z2751 117),(R Z6981 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3996 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1254 57),Z4920,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6282,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3000 57),(R Z7237 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u16 Z714 16),Z4178,(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1562,(R Z5238 u96 96),Z1562,Z1562⟩,⟨Z2320,Z6541,Z2320,Z2320⟩,⟨(R (R Z3312 u96 96) u120 120),Z7638,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3591,(R Z7793 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),Z4722,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),Z5720,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2663 u123 123),(R Z6828 u64 64),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z301,Z3803,Z301,Z301⟩,⟨Z1146,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1146,Z1146⟩,⟨Z1992,Z6086,Z1992,Z1992⟩,⟨(R u117 Z2787 117),(R Z7033 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4016 u14 14) u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5007,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6398 u64 64),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3097,(R Z7282 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z750,(R Z4370 u96 96),Z750,Z750⟩,⟨(R u91 Z1598 91),Z5283,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u48 Z2407 48),Z6578,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3352,Z7658,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3633,Z7837,(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),(R (R Z4751 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),(R Z5823 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2700,(R Z6883 u64 64),Z2700,Z2700⟩⟩,⟨⟨Z332,Z3858,Z332,Z332⟩,⟨Z1174,(R (R Z4870 u14 14) u78 78),Z1174,Z1174⟩,⟨Z2021,Z6150,Z2021,Z2021⟩,⟨(R u117 Z2844 117),Z7113,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1449,(R Z5053 u120 120),Z1449,Z1449⟩,⟨Z2222,Z6453,Z2222,Z2222⟩,⟨(R Z3179 u64 64),(R Z7369 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4470,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z5533,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2446,Z6638,Z2446,Z2446⟩,⟨Z3390,Z7679,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3488,(R Z7731 u64 64),(R u1 Z14 1)⟩,⟨Z940,(R Z4590 u109 109),Z940,Z940⟩,⟨Z1770,(R Z5624 u96 96),Z1770,Z1770⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6690,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3719,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1100,(R (R Z4779 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1948,Z5978,Z1948,Z1948⟩,⟨(R u117 Z2738 117),Z6930,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z387,Z3886,Z387,Z387⟩,⟨Z1203,(R (R Z4897 u14 14) u78 78),Z1203,Z1203⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6232 u64 64),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2922 57),Z7184,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4098,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1515,(R Z5134 u120 120),Z1515,Z1515⟩,⟨(R u106 Z2272 106),Z6506,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3237,Z7561,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R Z7767 u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R Z4648 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1816,(R Z5651 u96 96),Z1816,Z1816⟩,⟨Z2609,(R Z6763 u64 64),Z2609,Z2609⟩⟩,⟨⟨Z251,Z3762,Z251,Z251⟩,⟨Z1125,(R (R (R Z4826 u14 14) u78 78) u96 96),Z1125,Z1125⟩,⟨Z1974,Z6034,Z1974,Z1974⟩,⟨(R u53 Z2755 53),Z6998,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z4000 u14 14) u78 78) u96 96),(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R u90 Z1331 90),(R Z4933 u120 120),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u106 Z2164 106),Z6350,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3011 57),(R Z7247 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z719,(R Z4204 u96 96),Z719,Z719⟩,⟨Z1569,(R Z5245 u96 96),Z1569,Z1569⟩,⟨(R u48 Z2351 48),Z6549,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7643,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3596,(R Z7807 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4737 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),(R Z5731 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2668,Z6845,Z2668,Z2668⟩⟩,⟨⟨Z306,Z3823,Z306,Z306⟩,⟨Z1154,(R (R Z4846 u14 14) u78 78),Z1154,Z1154⟩,⟨Z2001,(R Z6100 u64 64),Z2001,Z2001⟩,⟨Z2806,Z7042,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z538 91),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1413,Z5023,Z1413,Z1413⟩,⟨Z2194,Z6409,Z2194,Z2194⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z7292 u64 64),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4434 u96 96),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1608,Z5306,Z1608,Z1608⟩,⟨(R u48 Z2411 48),(R Z6598 u64 64),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3359,Z7665,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3641,(R Z7841 u64 64),(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),(R (R Z4757 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),(R Z5853 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2713 u120 120),(R Z6900 u64 64),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3862,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1178,(R (R Z4874 u14 14) u78 78),Z1178,Z1178⟩,⟨Z2025,(R Z6166 u64 64),Z2025,Z2025⟩,⟨(R u117 Z2848 117),Z7123,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4040 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1470,Z5064,Z1470,Z1470⟩,⟨Z2230,Z6462,Z2230,Z2230⟩,⟨Z3183,(R Z7387 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z843 65),Z4494,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R (R Z5562 u109 109) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6653,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3417,Z7683,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R Z7747 u64 64),(R u1 Z18 1)⟩,⟨Z944,Z4602,Z944,Z944⟩,⟨Z1782,(R (R Z5630 u96 96) u109 109),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6702,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3732,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1105,(R (R Z4783 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1959,Z5990,Z1959,Z1959⟩,⟨(R u117 Z2742 117),Z6964,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z3975 u14 14) u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1211,(R (R Z4901 u14 14) u78 78),Z1211,Z1211⟩,⟨(R (R Z2081 u112 112) u120 120),Z6250,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z2929 57),Z7212,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 Z706 16),Z4118,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1535,(R Z5179 u120 120),Z1535,Z1535⟩,⟨(R Z2293 u112 112),Z6522,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3257,(R Z7587 u64 64),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3548,Z7784,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),Z4681,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),(R Z5672 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,Z6818,Z2623,Z2623⟩⟩,⟨⟨Z264,Z3778,Z264,Z264⟩,⟨Z1129,(R (R (R Z4832 u14 14) u78 78) u96 96),Z1129,Z1129⟩,⟨Z1978,Z6054,Z1978,Z1978⟩,⟨(R u53 Z2759 53),(R Z7008 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R Z4004 u14 14) u78 78),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z4970,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨(R u106 Z2171 106),Z6366,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3072,Z7261,Z3072,Z3072⟩⟩,⟨⟨Z742,Z4219,Z742,Z742⟩,⟨(R u91 Z1590 91),(R Z5254 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u106 Z2391 106),Z6558,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3323,Z7648,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3606,(R Z7822 u64 64),(R u4 Z143 4)⟩,⟨(R u53 Z1032 53),(R (R Z4742 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),Z5746,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2677,Z6860,Z2677,Z2677⟩⟩,⟨⟨Z316,Z3829,Z316,Z316⟩,⟨Z1160,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1160,Z1160⟩,⟨Z2008,Z6118,Z2008,Z2008⟩,⟨(R u53 Z2810 53),(R Z7067 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4028 u14 14) u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R Z1419 u27 27),(R Z5034 u109 109),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2207,Z6422,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7338,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u48 (R u16 Z765 16) 48),(R Z4450 u96 96),(R u48 (R u16 Z765 16) 48),(R u48 (R u16 Z765 16) 48)⟩,⟨(R u16 Z1614 16),(R Z5512 u96 96),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2416,Z6610,Z2416,Z2416⟩,⟨Z3376,Z7670,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3649,(R Z7845 u64 64),(R u68 Z167 68)⟩,⟨Z1076,(R (R Z4763 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u117 Z1913 117),Z5860,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2717 u120 120),Z6906,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3874,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z1182,Z1182⟩,⟨Z2029,Z6182,Z2029,Z2029⟩,⟨(R Z2881 u64 64),(R Z7151 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z615,(R (R Z4044 u14 14) u78 78),Z615,Z615⟩,⟨Z1476,Z5071,Z1476,Z1476⟩,⟨(R Z2239 u123 123),Z6481,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3204,(R Z7396 u64 64),Z3204,Z3204⟩⟩,⟨⟨Z887,Z4518,Z887,Z887⟩,⟨Z1712,(R Z5592 u96 96),Z1712,Z1712⟩,⟨(R u48 Z2455 48),Z6658,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3424,Z7691,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,Z7703,(R u1 Z5 1)⟩,⟨(R u90 Z901 90),Z4535,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u106 Z1743 106),(R Z5599 u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u48 (R u16 Z2467 16) 48),(R Z6670 u64 64),(R u48 (R u16 Z2467 16) 48),(R u48 (R u16 Z2467 16) 48)⟩⟩,⟨⟨(R u68 Z172 68),Z3677,(R Z7852 u64 64),(R u68 Z172 68)⟩,⟨Z1088,(R (R Z4770 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1933,Z5914,Z1933,Z1933⟩,⟨(R u53 Z2725 53),Z6914,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3879,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1190,(R (R (R Z4890 u14 14) u78 78) u120 120),Z1190,Z1190⟩,⟨Z2036,Z6206,Z2036,Z2036⟩,⟨(R u57 Z2914 57),(R Z7171 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z622 u14 14),Z4054,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1497,(R Z5116 u96 96),Z1497,Z1497⟩,⟨(R u48 Z2248 48),(R Z6490 u64 64),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,(R Z7511 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3505,(R Z7758 u64 64),(R u65 Z24 65)⟩,⟨(R u91 Z958 91),Z4614,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1802,(R Z5642 u96 96),Z1802,Z1802⟩,⟨Z2580,Z6719,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z214 65),Z3739,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1116,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1116,Z1116⟩,⟨Z1966,Z6010,Z1966,Z1966⟩,⟨(R u117 Z2748 117),Z6976,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3982 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z4912,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 Z2102 57),Z6270,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2947 57),Z7229,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z711 16),Z4142,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1556,(R Z5231 u120 120),Z1556,Z1556⟩,⟨Z2316,Z6534,Z2316,Z2316⟩,⟨(R Z3263 u123 123),(R Z7622 u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3585,Z7789,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),Z4698,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),(R Z5698 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2649,Z6825,Z2649,Z2649⟩⟩,⟨⟨(R Z279 u78 78),Z3789,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1135,(R (R (R Z4837 u14 14) u78 78) u96 96),Z1135,Z1135⟩,⟨Z1986,Z6074,Z1986,Z1986⟩,⟨(R u117 Z2784 117),(R Z7026 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4013 u14 14) u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R Z4989 u96 96),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6386,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R Z3078 u64 64),Z7279,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z747,(R Z4238 u120 120),Z747,Z747⟩,⟨Z1595,Z5267,Z1595,Z1595⟩,⟨(R u48 Z2404 48),(R Z6567 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3339,Z7655,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3619,Z7834,(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),(R (R Z4748 u14 14) u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),Z5810,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2684,(R Z6877 u64 64),Z2684,Z2684⟩⟩,⟨⟨Z328,Z3837,Z328,Z328⟩,⟨Z1165,(R (R Z4857 u14 14) u78 78),Z1165,Z1165⟩,⟨Z2013,Z6140,Z2013,Z2013⟩,⟨(R u53 Z2821 53),Z7107,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4033 u14 14) u78 78) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u90 Z1435 90),Z5048,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2217,Z6442,Z2217,Z2217⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7361 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u16 (R Z779 u14 14) 16),(R Z4458 u96 96),(R u16 (R Z779 u14 14) 16),(R u16 (R Z779 u14 14) 16)⟩,⟨(R Z1628 u64 64),Z5521,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2421,(R Z6628 u64 64),Z2421,Z2421⟩,⟨Z3385,Z7676,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3470,(R Z7722 u64 64),(R u1 Z11 1)⟩,⟨Z913,Z4546,Z913,Z913⟩,⟨(R u106 Z1755 106),(R (R Z5617 u96 96) u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2507,Z6678,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z176 1),Z3684,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1096,(R (R Z4775 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1942,Z5962,Z1942,Z1942⟩,⟨(R u53 Z2735 53),Z6923,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3883,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1197,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1197,Z1197⟩,⟨(R u48 Z2047 48),Z6222,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2918 57),Z7179,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4088,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1502,(R Z5124 u96 96),Z1502,Z1502⟩,⟨(R Z2266 u42 42),Z6494,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3233 u64 64),Z7553,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3534,(R Z7762 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R (R Z4634 u109 109) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1813,(R (R Z5648 u96 96) u120 120),Z1813,Z1813⟩,⟨Z2602,Z6734,Z2602,Z2602⟩⟩,⟨⟨Z228,Z3758,Z228,Z228⟩,⟨Z1122,(R (R Z4823 u14 14) u78 78),Z1122,Z1122⟩,⟨Z1971,(R Z6026 u64 64),Z1971,Z1971⟩,⟨(R u117 Z2752 117),Z6986,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z436 u89 89),(R (R (R Z3997 u14 14) u78 78) u96 96),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u90 Z1325 90),(R Z4924 u96 96),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u121 Z2123 121),Z6286,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3001 57),Z7242,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u16 Z715 16),Z4182,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1563,(R (R Z5239 u96 96) u109 109),Z1563,Z1563⟩,⟨Z2321,Z6542,Z2321,Z2321⟩,⟨(R (R Z3313 u96 96) u112 112),Z7639,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3593,(R Z7795 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),Z4727,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),(R Z5721 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2665 u123 123),Z6830,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z302,Z3805,Z302,Z302⟩,⟨Z1149,(R (R Z4843 u14 14) u78 78),Z1149,Z1149⟩,⟨Z1995,Z6090,Z1995,Z1995⟩,⟨(R u117 Z2788 117),(R Z7035 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4017 u14 14) u78 78) u109 109),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5008 u120 120),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6400 u64 64),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3098,(R Z7289 u64 64),Z3098,Z3098⟩⟩,⟨⟨Z751,Z4398,Z751,Z751⟩,⟨Z1599,Z5284,Z1599,Z1599⟩,⟨(R u48 Z2408 48),Z6582,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3353,(R Z7659 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3635,Z7838,(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),(R (R Z4754 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1887 53),(R (R Z5828 u109 109) u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2701,Z6884,Z2701,Z2701⟩⟩,⟨⟨Z333,Z3859,Z333,Z333⟩,⟨Z1175,(R (R Z4871 u14 14) u78 78),Z1175,Z1175⟩,⟨Z2022,Z6154,Z2022,Z2022⟩,⟨(R u117 Z2845 117),(R Z7117 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4037 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1450,Z5055,Z1450,Z1450⟩,⟨Z2224,Z6454,Z2224,Z2224⟩,⟨(R Z3180 u64 64),(R Z7382 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4478,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5538 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2447,Z6642,Z2447,Z2447⟩,⟨Z3412,Z7680,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,Z7735,(R u1 Z15 1)⟩,⟨(R Z941 u27 27),(R Z4592 u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1771,(R (R Z5626 u96 96) u109 109),Z1771,Z1771⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6694,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z192 1),Z3721,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1101,(R (R (R Z4780 u14 14) u78 78) u120 120),Z1101,Z1101⟩,⟨Z1952,Z5982,Z1952,Z1952⟩,⟨(R u117 Z2739 117),(R Z6931 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3894 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1205,(R (R (R Z4898 u14 14) u78 78) u120 120),Z1205,Z1205⟩,⟨(R Z2078 u112 112),Z6238,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2926 57),Z7185,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4106 u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1526 u14 14) u26 26),(R Z5157 u109 109),(R (R Z1526 u14 14) u26 26),(R (R Z1526 u14 14) u26 26)⟩,⟨Z2278,Z6510,Z2278,Z2278⟩,⟨Z3245,(R Z7566 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3543,(R Z7768 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4674,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1817,(R Z5652 u96 96),Z1817,Z1817⟩,⟨(R Z2610 u122 122),(R Z6778 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R Z254 u14 14),Z3763,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1126,(R (R (R Z4827 u14 14) u78 78) u96 96),Z1126,Z1126⟩,⟨Z1975,Z6038,Z1975,Z1975⟩,⟨(R u53 Z2756 53),(R Z7000 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R (R Z4001 u14 14) u78 78),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),Z4936,(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨(R u106 Z2166 106),Z6354,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3013 57),Z7254,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z721,Z4206,Z721,Z721⟩,⟨Z1573,(R Z5246 u96 96),Z1573,Z1573⟩,⟨Z2356,Z6550,Z2356,Z2356⟩,⟨Z3317,Z7644,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3599,(R Z7814 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,(R (R (R Z4738 u14 14) u78 78) u96 96),Z1023,Z1023⟩,⟨(R u68 Z1857 68),Z5740,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2670,(R Z6847 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z310,Z3826,Z310,Z310⟩,⟨Z1156,(R (R Z4847 u14 14) u78 78),Z1156,Z1156⟩,⟨Z2003,Z6102,Z2003,Z2003⟩,⟨(R u53 Z2807 53),Z7043,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z541,(R (R Z4025 u14 14) u78 78),Z541,Z541⟩,⟨(R (R Z1415 u26 26) u27 27),(R Z5025 u120 120),(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨Z2196,Z6410,Z2196,Z2196⟩,⟨(R (R Z3102 u122 122) u123 123),Z7332,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R Z755 u80 80),(R (R Z4438 u96 96) u109 109),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u16 Z1609 16),(R Z5308 u120 120),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2412,(R Z6600 u64 64),Z2412,Z2412⟩,⟨Z3372,(R Z7666 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3642,(R Z7842 u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1065 117),(R (R Z4759 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),Z5854,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2714 u120 120),Z6901,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3866,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1179,(R (R Z4875 u14 14) u78 78),Z1179,Z1179⟩,⟨Z2026,(R Z6168 u64 64),Z2026,Z2026⟩,⟨(R Z2857 u120 120),Z7124,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4041 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1471,(R Z5065 u109 109),Z1471,Z1471⟩,⟨Z2233,Z6470,Z2233,Z2233⟩,⟨Z3198,Z7389,Z3198,Z3198⟩⟩,⟨⟨(R Z859 u89 89),(R Z4498 u120 120),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u65 Z1700 65),Z5572,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6654,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3418,(R Z7684 u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R Z7753 u64 64),(R u65 Z20 65)⟩,⟨(R u91 Z948 91),Z4604,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1787,(R (R Z5631 u96 96) u109 109),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6706 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3733,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1107,(R (R (R Z4813 u14 14) u78 78) u96 96),Z1107,Z1107⟩,⟨Z1961,Z5994,Z1961,Z1961⟩,⟨(R u117 Z2743 117),Z6968,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z3976 u14 14) u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1229 u96 96),(R (R Z4902 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6253,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2939 121),(R Z7214 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z707 16),Z4120,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u90 Z1544 90),(R Z5183 u120 120),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2299,Z6526,Z2299,Z2299⟩,⟨(R Z3258 u123 123),(R Z7596 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3550,Z7785,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),Z4682,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),(R Z5686 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2634,Z6820,Z2634,Z2634⟩⟩,⟨⟨Z270,Z3780,Z270,Z270⟩,⟨Z1130,(R (R (R Z4833 u14 14) u78 78) u96 96),Z1130,Z1130⟩,⟨Z1979,Z6058,Z1979,Z1979⟩,⟨(R u53 Z2760 53),(R Z7015 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z493,(R (R Z4005 u14 14) u78 78),Z493,Z493⟩,⟨(R u91 Z1372 91),(R Z4971 u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2173 106),Z6370,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3073 u64 64),Z7262,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z743,(R Z4222 u109 109),Z743,Z743⟩,⟨(R u91 Z1591 91),Z5259,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6561,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3325,Z7649,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3611,(R Z7829 u64 64),(R u4 Z144 4)⟩,⟨(R u53 Z1033 53),(R (R (R Z4743 u14 14) u78 78) u109 109),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1863 68),(R (R Z5792 u109 109) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2678,(R Z6862 u64 64),Z2678,Z2678⟩⟩,⟨⟨Z321,Z3830,Z321,Z321⟩,⟨Z1161,(R (R Z4853 u14 14) u78 78),Z1161,Z1161⟩,⟨Z2009,Z6122,Z2009,Z2009⟩,⟨(R u53 Z2817 53),Z7087,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4029 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1420 u26 26),(R Z5035 u109 109),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2210,Z6426,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7340,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u16 Z766 16),(R Z4452 u96 96),(R u16 Z766 16),(R u16 Z766 16)⟩,⟨Z1617,(R (R Z5513 u96 96) u109 109),Z1617,Z1617⟩,⟨Z2417,Z6614,Z2417,Z2417⟩,⟨Z3378,(R Z7672 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3651,(R Z7847 u64 64),(R u68 Z168 68)⟩,⟨Z1079,(R (R (R Z4764 u14 14) u78 78) u120 120),Z1079,Z1079⟩,⟨(R Z1919 u109 109),Z5861,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2718 u120 120),Z6907,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3875,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1184,(R (R (R Z4880 u14 14) u78 78) u109 109),Z1184,Z1184⟩,⟨Z2030,Z6190,Z2030,Z2030⟩,⟨Z2882,(R Z7157 u64 64),Z2882,Z2882⟩⟩,⟨⟨Z618,(R (R Z4045 u14 14) u78 78),Z618,Z618⟩,⟨Z1481,Z5072,Z1481,Z1481⟩,⟨(R Z2240 u123 123),Z6482,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3205 u122 122),(R Z7397 u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R Z888 u26 26),(R Z4522 u109 109),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1734 u42 42),(R Z5593 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u48 (R u16 Z2458 16) 48),Z6659,(R u48 (R u16 Z2458 16) 48),(R u48 (R u16 Z2458 16) 48)⟩,⟨Z3425,Z7692,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3445,(R Z7704 u64 64),(R u1 Z8 1)⟩,⟨Z903,(R Z4538 u120 120),Z903,Z903⟩,⟨Z1744,(R Z5603 u96 96),Z1744,Z1744⟩,⟨(R u48 (R u16 Z2469 16) 48),(R Z6671 u64 64),(R u48 (R u16 Z2469 16) 48),(R u48 (R u16 Z2469 16) 48)⟩⟩,⟨⟨(R u68 Z173 68),Z3680,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1090,(R (R (R Z4771 u14 14) u78 78) u96 96),Z1090,Z1090⟩,⟨Z1935,Z5947,Z1935,Z1935⟩,⟨(R u53 Z2728 53),(R Z6916 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3880,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1191,(R (R Z4891 u14 14) u78 78),Z1191,Z1191⟩,⟨(R u48 Z2038 48),Z6210,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2915 57),(R Z7172 u64 64),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4070 u96 96),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1498 u89 89),(R Z5118 u96 96),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R u48 Z2249 48),(R Z6491 u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3230,Z7528,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3527,Z7759,(R u65 Z25 65)⟩,⟨(R u91 Z961 91),Z4620,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1803,(R (R Z5643 u96 96) u120 120),Z1803,Z1803⟩,⟨Z2581,Z6725,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z218 65),Z3741,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1117,(R (R Z4820 u14 14) u78 78),Z1117,Z1117⟩,⟨Z1968,Z6014,Z1968,Z1968⟩,⟨(R u117 Z2749 117),Z6979,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3984 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z4913 u109 109),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6274,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2948 57),Z7232,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z712 16),Z4166,(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1557,(R Z5235 u96 96),Z1557,Z1557⟩,⟨Z2318,Z6537,Z2318,Z2318⟩,⟨Z3291,(R Z7631 u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3586,(R Z7790 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),Z4702,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),Z5699,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2660 u123 123),Z6826,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R Z280 u78 78),Z3794,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1137,(R (R Z4838 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1988,Z6078,Z1988,Z1988⟩,⟨(R u117 Z2785 117),Z7027,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4014 u14 14) u78 78),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z4998 u120 120),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6390,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3095,Z7280,Z3095,Z3095⟩⟩,⟨⟨Z748,Z4242,Z748,Z748⟩,⟨(R u91 Z1596 91),(R Z5277 u109 109),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u48 Z2405 48),(R Z6568 u64 64),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3341,Z7656,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3620,Z7835,(R u4 Z156 4)⟩,⟨(R u53 Z1043 53),(R (R Z4749 u14 14) u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),(R Z5813 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2690,(R Z6880 u64 64),Z2690,Z2690⟩⟩,⟨⟨Z329,Z3839,Z329,Z329⟩,⟨Z1167,(R (R Z4858 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2016,Z6142,Z2016,Z2016⟩,⟨(R u53 Z2822 53),Z7109,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R (R Z4034 u14 14) u78 78) u120 120),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1447,Z5050,Z1447,Z1447⟩,⟨Z2219,(R Z6446 u64 64),Z2219,Z2219⟩,⟨Z3158,Z7365,Z3158,Z3158⟩⟩,⟨⟨Z811,(R Z4459 u96 96),Z811,Z811⟩,⟨Z1659,(R Z5524 u109 109),Z1659,Z1659⟩,⟨Z2444,Z6630,Z2444,Z2444⟩,⟨Z3386,(R Z7677 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3471,Z7724,(R u1 Z12 1)⟩,⟨Z917,Z4550,Z917,Z917⟩,⟨Z1761,(R (R Z5621 u96 96) u120 120),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6682,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3686,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1098,(R (R (R Z4776 u14 14) u78 78) u109 109),Z1098,Z1098⟩,⟨Z1945,Z5966,Z1945,Z1945⟩,⟨(R u53 Z2736 53),Z6928,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3884,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1200,(R (R Z4895 u14 14) u78 78),Z1200,Z1200⟩,⟨Z2057,Z6226,Z2057,Z2057⟩,⟨(R u57 Z2920 57),Z7182,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4090 u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1504,(R Z5125 u96 96),Z1504,Z1504⟩,⟨(R u106 Z2270 106),Z6498,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3234 u64 64),(R Z7556 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,Z7763,(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R Z4638 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1814,(R (R Z5649 u96 96) u120 120),Z1814,Z1814⟩,⟨(R Z2607 u122 122),Z6740,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R Z249 u14 14),Z3759,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1123,(R (R Z4824 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1972,(R Z6028 u64 64),Z1972,Z1972⟩,⟨Z2753,Z6989,Z2753,Z2753⟩⟩,⟨⟨Z440,(R (R (R Z3998 u14 14) u78 78) u96 96),Z440,Z440⟩,⟨(R u90 Z1326 90),Z4926,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u121 Z2125 121),(R Z6290 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3002 57),Z7244,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z716,Z4198,Z716,Z716⟩,⟨Z1567,(R Z5241 u96 96),Z1567,Z1567⟩,⟨Z2348,Z6545,Z2348,Z2348⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7641,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3594,(R Z7796 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4733 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),Z5724,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,Z6833,Z2666,Z2666⟩⟩,⟨⟨Z303,Z3806,Z303,Z303⟩,⟨Z1151,(R (R Z4844 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1996,Z6094,Z1996,Z1996⟩,⟨(R u117 Z2789 117),(R Z7036 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z532,(R (R (R Z4018 u14 14) u78 78) u109 109),Z532,Z532⟩,⟨Z1394,Z5011,Z1394,Z1394⟩,⟨Z2189,Z6402,Z2189,Z2189⟩,⟨(R (R Z3099 u122 122) u123 123),Z7290,(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨(R Z752 u80 80),(R Z4406 u120 120),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R Z1603 u96 96),(R (R Z5288 u109 109) u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u48 Z2409 48),Z6590,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3355,Z7661,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3637,(R Z7839 u64 64),(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4755 u14 14) u78 78) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1888 53),(R (R Z5834 u109 109) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2706,Z6885,Z2706,Z2706⟩⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨Z1176,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1176,Z1176⟩,⟨Z2023,Z6158,Z2023,Z2023⟩,⟨(R u117 Z2846 117),Z7119,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4038 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1459,Z5061,Z1459,Z1459⟩,⟨Z2226,Z6457,Z2226,Z2226⟩,⟨(R Z3181 u64 64),Z7384,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4482 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1689 65),(R Z5551 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6646,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3413,(R Z7681 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,Z7736,(R u1 Z16 1)⟩,⟨(R Z942 u27 27),Z4598,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1773,(R (R Z5627 u96 96) u109 109),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6698 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z193 1),Z3722,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1103,(R (R Z4781 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1954,Z5986,Z1954,Z1954⟩,⟨(R u117 Z2740 117),Z6950,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3973 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1207,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1207,Z1207⟩,⟨(R Z2079 u120 120),Z6242,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2927 57),Z7186,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4110,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u90 Z1531 90),(R Z5161 u120 120),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u106 Z2282 106),Z6514,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3246,Z7575,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,Z7782,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4676,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,Z5657,Z1818,Z1818⟩,⟨(R Z2611 u122 122),Z6803,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z257,Z3775,Z257,Z257⟩,⟨Z1127,(R (R (R Z4829 u14 14) u78 78) u96 96),Z1127,Z1127⟩,⟨Z1976,Z6046,Z1976,Z1976⟩,⟨(R u53 Z2757 53),Z7005,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4002 u14 14) u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),(R Z4966 u96 96),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,⟨(R u106 Z2167 106),Z6358,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3052,(R Z7256 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z722,Z4210,Z722,Z722⟩,⟨(R Z1574 u27 27),Z5247,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u48 Z2362 48),Z6553,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3319,Z7646,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3602,(R Z7816 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4739 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),(R Z5743 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2671,Z6852,Z2671,Z2671⟩⟩,⟨⟨Z311,Z3827,Z311,Z311⟩,⟨Z1157,(R (R Z4848 u14 14) u78 78),Z1157,Z1157⟩,⟨Z2005,Z6106,Z2005,Z2005⟩,⟨(R u53 Z2808 53),(R Z7052 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z546,(R (R Z4026 u14 14) u78 78),Z546,Z546⟩,⟨(R (R Z1417 u26 26) u27 27),Z5028,(R (R Z1417 u26 26) u27 27),(R (R Z1417 u26 26) u27 27)⟩,⟨Z2198,Z6414,Z2198,Z2198⟩,⟨(R Z3104 u122 122),Z7334,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R Z756 u80 80),(R Z4446 u96 96),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1611,(R Z5309 u120 120),Z1611,Z1611⟩,⟨Z2413,Z6602,Z2413,Z2413⟩,⟨Z3373,Z7667,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3644,Z7843,(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z5855,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2715 u120 120),Z6904,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z341 4),Z3868,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1180,(R (R (R Z4877 u14 14) u78 78) u109 109),Z1180,Z1180⟩,⟨Z2027,Z6170,Z2027,Z2027⟩,⟨Z2878,(R Z7127 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4042 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1472,Z5067,Z1472,Z1472⟩,⟨(R Z2236 u123 123),Z6474,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3199,(R Z7394 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z864,Z4502,Z864,Z864⟩,⟨(R u65 Z1703 65),(R Z5587 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2452 u112 112),Z6655,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3420,(R Z7686 u64 64),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z7754,(R u65 Z21 65)⟩,⟨Z950,(R Z4606 u120 120),Z950,Z950⟩,⟨Z1788,(R Z5638 u96 96),Z1788,Z1788⟩,⟨Z2560,(R Z6708 u64 64),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z208 65),Z3735,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1110,(R (R Z4814 u14 14) u78 78),Z1110,Z1110⟩,⟨Z1963,Z5998,Z1963,Z1963⟩,⟨(R u117 Z2744 117),(R Z6970 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z3977 u14 14) u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z4903 u14 14) u78 78),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2083,Z6258,Z2083,Z2083⟩,⟨(R u121 Z2940 121),Z7218,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z708 16),Z4122,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5184,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2302,(R Z6530 u64 64),Z2302,Z2302⟩,⟨(R Z3259 u123 123),Z7602,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3581,(R Z7786 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),Z4686,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),Z5693,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2635,Z6821,Z2635,Z2635⟩⟩,⟨⟨(R Z275 u78 78),Z3784,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1131,(R (R (R (R Z4834 u14 14) u78 78) u96 96) u120 120),Z1131,Z1131⟩,⟨Z1981,Z6061,Z1981,Z1981⟩,⟨(R u53 Z2761 53),(R Z7021 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4006 u14 14) u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1373 91),(R Z4975 u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2175 106),Z6374,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3074 u64 64),(R Z7264 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z744,Z4230,Z744,Z744⟩,⟨(R u91 Z1592 91),Z5262,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2401,Z6562,Z2401,Z2401⟩,⟨Z3327,Z7650,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3613,(R Z7831 u64 64),(R u4 Z145 4)⟩,⟨(R u53 Z1036 53),(R (R Z4745 u14 14) u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1864 68),(R Z5794 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2679,(R Z6868 u64 64),Z2679,Z2679⟩⟩,⟨⟨Z322,Z3831,Z322,Z322⟩,⟨Z1162,(R (R Z4854 u14 14) u78 78),Z1162,Z1162⟩,⟨Z2010,Z6126,Z2010,Z2010⟩,⟨(R u53 Z2818 53),Z7091,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4030 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5042,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2212,Z6430,Z2212,Z2212⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7341,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u48 (R u16 Z768 16) 48),(R (R Z4454 u96 96) u120 120),(R u48 (R u16 Z768 16) 48),(R u48 (R u16 Z768 16) 48)⟩,⟨(R u16 Z1618 16),(R (R Z5517 u96 96) u120 120),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2418,Z6618,Z2418,Z2418⟩,⟨Z3380,Z7673,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3671,Z7849,(R u68 Z169 68)⟩,⟨Z1082,(R (R Z4765 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1924,(R Z5864 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2721 53),Z6908,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3876,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1186,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1186,Z1186⟩,⟨(R u48 Z2032 48),Z6193,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2883 u64 64),Z7159,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z619,(R (R Z4046 u14 14) u78 78),Z619,Z619⟩,⟨Z1487,Z5106,Z1487,Z1487⟩,⟨(R Z2241 u123 123),Z6486,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R Z3206 u122 122),Z7504,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R Z890 u26 26),(R Z4524 u109 109),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1735,(R (R Z5594 u96 96) u120 120),Z1735,Z1735⟩,⟨(R u48 Z2459 48),Z6662,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3427,(R Z7696 u64 64),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3446,Z7719,(R u1 Z9 1)⟩,⟨(R u90 Z905 90),(R Z4540 u120 120),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u106 Z1746 106),(R (R Z5604 u96 96) u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u48 (R u16 Z2472 16) 48),(R Z6672 u64 64),(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩⟩,⟨⟨(R u68 Z174 68),Z3682,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1092,(R (R Z4772 u14 14) u78 78),Z1092,Z1092⟩,⟨Z1937,Z5954,Z1937,Z1937⟩,⟨(R u53 Z2729 53),Z6920,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3881,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1193,(R (R Z4892 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2040,Z6214,Z2040,Z2040⟩,⟨(R u57 Z2916 57),Z7176,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z637,Z4078,Z637,Z637⟩,⟨(R Z1499 u89 89),(R (R Z5119 u96 96) u109 109),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u48 Z2259 48),(R Z6492 u64 64),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3231,(R Z7530 u64 64),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3528,Z7760,(R u65 Z27 65)⟩,⟨Z966,(R Z4626 u109 109),Z966,Z966⟩,⟨Z1805,(R Z5644 u96 96),Z1805,Z1805⟩,⟨Z2582,(R Z6730 u64 64),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z219 65),Z3745,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1119,(R (R Z4821 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1969,Z6018,Z1969,Z1969⟩,⟨(R u117 Z2750 117),Z6980,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3994 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),Z4919,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6278,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2951 57),Z7235,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z713 16),(R Z4174 u120 120),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1561,(R Z5236 u96 96),Z1561,Z1561⟩,⟨Z2319,Z6538,Z2319,Z2319⟩,⟨(R (R Z3311 u112 112) u120 120),Z7637,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7791,Z88⟩,⟨(R u68 Z1008 68),(R Z4714 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),(R Z5717 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2661 u123 123),Z6827,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z281,Z3801,Z281,Z281⟩,⟨Z1143,(R (R Z4840 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1990,Z6082,Z1990,Z1990⟩,⟨(R u117 Z2786 117),(R Z7030 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4015 u14 14) u78 78),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z5004 u109 109),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6394,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3096,Z7281,Z3096,Z3096⟩⟩,⟨⟨Z749,Z4243,Z749,Z749⟩,⟨(R u91 Z1597 91),(R Z5281 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u48 Z2406 48),Z6570,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3351,Z7657,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3632,(R Z7836 u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1053 117),(R (R Z4750 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1883 53),Z5816,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2694,(R Z6882 u64 64),Z2694,Z2694⟩⟩,⟨⟨Z330,Z3854,Z330,Z330⟩,⟨Z1172,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1172,Z1172⟩,⟨Z2018,Z6146,Z2018,Z2018⟩,⟨(R u117 Z2843 117),Z7112,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R (R Z4035 u14 14) u78 78) u120 120),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1448,(R Z5052 u120 120),Z1448,Z1448⟩,⟨Z2220,Z6450,Z2220,Z2220⟩,⟨Z3175,Z7367,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z814 1),(R Z4466 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5528 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2445,Z6634,Z2445,Z2445⟩,⟨Z3388,Z7678,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3472,(R Z7729 u64 64),(R u1 Z13 1)⟩,⟨(R Z938 u27 27),Z4552,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1765,(R Z5623 u96 96),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6686 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z181 1),Z3716,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1099,(R (R Z4778 u14 14) u78 78),Z1099,Z1099⟩,⟨Z1947,Z5974,Z1947,Z1947⟩,⟨(R u117 Z2737 117),Z6929,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z384 u80 80),Z3885,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1202,(R (R Z4896 u14 14) u78 78),Z1202,Z1202⟩,⟨Z2060,(R Z6230 u64 64),Z2060,Z2060⟩,⟨(R u57 Z2921 57),Z7183,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4092 u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1509,(R Z5126 u96 96),Z1509,Z1509⟩,⟨(R u106 Z2271 106),Z6502,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3235 u64 64),(R Z7560 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,(R Z7765 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R Z4646 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,(R Z5650 u96 96),Z1815,Z1815⟩,⟨(R Z2608 u122 122),(R Z6747 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R Z250 u14 14),Z3761,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1124,(R (R Z4825 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1973,Z6030,Z1973,Z1973⟩,⟨(R u53 Z2754 53),(R Z6991 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z3999 u14 14) u78 78) u96 96),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u90 Z1328 90),Z4928,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u106 Z2163 106),(R Z6292 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z3010 57),Z7245,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z718,(R Z4202 u96 96),Z718,Z718⟩,⟨Z1568,(R Z5244 u96 96),Z1568,Z1568⟩,⟨(R u48 Z2350 48),Z6546,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7642 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3595,(R Z7802 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4734 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),(R (R Z5728 u109 109) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2667,(R Z6838 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z304,Z3808,Z304,Z304⟩,⟨Z1153,(R (R (R Z4845 u14 14) u78 78) u120 120),Z1153,Z1153⟩,⟨Z1998,(R Z6098 u64 64),Z1998,Z1998⟩,⟨(R Z2805 u120 120),Z7037,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4019 u14 14) u78 78) u109 109),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1412,(R Z5021 u109 109),Z1412,Z1412⟩,⟨Z2191,Z6406,Z2191,Z2191⟩,⟨(R (R Z3100 u122 122) u123 123),(R Z7291 u64 64),(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨(R Z753 u80 80),Z4410,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1607,Z5298,Z1607,Z1607⟩,⟨(R u48 Z2410 48),Z6594,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3357,Z7663,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3639,Z7840,(R u68 Z162 68)⟩,⟨(R u117 Z1062 117),(R (R Z4756 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1891 53),(R Z5837 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2707,Z6891,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z335 4),Z3861,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1177,(R (R Z4873 u14 14) u78 78),Z1177,Z1177⟩,⟨Z2024,Z6162,Z2024,Z2024⟩,⟨(R u117 Z2847 117),Z7122,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4039 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1469,Z5062,Z1469,Z1469⟩,⟨Z2228,Z6458,Z2228,Z2228⟩,⟨(R Z3182 u64 64),Z7385,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4490,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5555 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6650 u64 64),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3415,Z7682,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3493,(R Z7740 u64 64),(R u1 Z17 1)⟩,⟨(R Z943 u27 27),Z4600,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1777,(R (R (R Z5628 u96 96) u109 109) u120 120),Z1777,Z1777⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6700 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3729,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1104,(R (R Z4782 u14 14) u78 78),Z1104,Z1104⟩,⟨Z1957,Z5989,Z1957,Z1957⟩,⟨(R u117 Z2741 117),Z6956,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3974 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1209,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1209,Z1209⟩,⟨(R (R Z2080 u112 112) u120 120),Z6246,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z2928 57),(R Z7187 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z705,Z4114,Z705,Z705⟩,⟨(R u90 Z1533 90),(R (R Z5168 u109 109) u120 120),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u106 Z2284 106),Z6518,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3247,(R Z7577 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3547,Z7783,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R Z4678 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),Z5662,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,(R Z6805 u64 64),Z2613,Z2613⟩⟩,⟨⟨Z258,Z3776,Z258,Z258⟩,⟨Z1128,(R (R (R (R Z4830 u14 14) u78 78) u96 96) u109 109),Z1128,Z1128⟩,⟨Z1977,Z6050,Z1977,Z1977⟩,⟨(R u53 Z2758 53),Z7006,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R (R Z4003 u14 14) u78 78),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z4968,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u106 Z2169 106),Z6362,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3066,Z7260,Z3066,Z3066⟩⟩,⟨⟨Z723,Z4217,Z723,Z723⟩,⟨(R Z1576 u27 27),Z5252,(R Z1576 u27 27),(R Z1576 u27 27)⟩,⟨(R (R Z2373 u14 14) u42 42),Z6557,(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨Z3321,Z7647,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3603,(R Z7817 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1030 53),(R (R Z4740 u14 14) u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1860 68),Z5745,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2675,(R Z6855 u64 64),Z2675,Z2675⟩⟩,⟨⟨Z315,Z3828,Z315,Z315⟩,⟨Z1158,(R (R Z4850 u14 14) u78 78),Z1158,Z1158⟩,⟨Z2007,Z6114,Z2007,Z2007⟩,⟨(R u53 Z2809 53),Z7056,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4027 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z5030 u109 109),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z2200,Z6418,Z2200,Z2200⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7337,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z757,(R Z4448 u96 96),Z757,Z757⟩,⟨(R u16 Z1612 16),(R Z5509 u96 96),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2415,Z6606,Z2415,Z2415⟩,⟨Z3375,Z7668,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3647,Z7844,(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R (R Z4762 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z5856,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2716,Z6905,Z2716,Z2716⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3873,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1181,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1181,Z1181⟩,⟨Z2028,Z6178,Z2028,Z2028⟩,⟨(R Z2880 u64 64),(R Z7136 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4043 u14 14) u78 78),Z599,Z599⟩,⟨Z1473,Z5070,Z1473,Z1473⟩,⟨(R Z2238 u123 123),Z6478,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3200,Z7395,Z3200,Z3200⟩⟩,⟨⟨(R Z885 u26 26),Z4506,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1706,(R (R Z5590 u96 96) u109 109),Z1706,Z1706⟩,⟨(R Z2453 u109 109),Z6657,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3422,(R Z7687 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z7755,(R u65 Z22 65)⟩,⟨(R u91 Z954 91),Z4610,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1789,(R (R Z5639 u96 96) u120 120),Z1789,Z1789⟩,⟨Z2576,(R Z6710 u64 64),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z212 65),Z3737,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1113,(R (R Z4815 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1964,Z6002,Z1964,Z1964⟩,⟨(R u117 Z2745 117),Z6972,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3978 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1231 u120 120),Z4907,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u57 Z2095 57),Z6262,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),(R Z7226 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z709 16),Z4134,(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1553,(R Z5188 u120 120),Z1553,Z1553⟩,⟨Z2304,(R Z6532 u64 64),Z2304,Z2304⟩,⟨(R Z3260 u123 123),Z7620,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3582,Z7787,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R Z4694 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),(R Z5694 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2639,Z6823,Z2639,Z2639⟩⟩,⟨⟨(R Z276 u78 78),Z3786,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1132,(R (R (R Z4835 u14 14) u78 78) u96 96),Z1132,Z1132⟩,⟨Z1982,Z6066,Z1982,Z1982⟩,⟨(R u53 Z2762 53),Z7022,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z515,(R (R Z4007 u14 14) u78 78),Z515,Z515⟩,⟨(R u91 Z1375 91),Z4977,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2177 106),Z6378,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3075 u64 64),(R Z7271 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z745,Z4234,Z745,Z745⟩,⟨Z1593,Z5263,Z1593,Z1593⟩,⟨(R u48 Z2402 48),(R Z6565 u64 64),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,(R Z7651 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3614,(R Z7832 u64 64),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),(R (R Z4746 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1865,(R Z5795 u109 109),Z1865,Z1865⟩,⟨Z2680,Z6870,Z2680,Z2680⟩⟩,⟨⟨Z323,Z3832,Z323,Z323⟩,⟨Z1163,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1163,Z1163⟩,⟨Z2011,Z6129,Z2011,Z2011⟩,⟨(R u53 Z2819 53),Z7092,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4031 u14 14) u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u91 Z1429 91),Z5044,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2215,Z6434,Z2215,Z2215⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7342 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u48 (R u16 Z777 16) 48),(R (R Z4456 u96 96) u120 120),(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨(R u16 Z1620 16),(R Z5518 u96 96),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2419,Z6622,Z2419,Z2419⟩,⟨Z3382,Z7674,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3672,(R Z7850 u64 64),(R u68 Z170 68)⟩,⟨Z1084,(R (R Z4766 u14 14) u78 78),Z1084,Z1084⟩,⟨Z1928,Z5866,Z1928,Z1928⟩,⟨(R u53 Z2722 53),Z6910,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3877,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1187,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1187,Z1187⟩,⟨Z2033,Z6198,Z2033,Z2033⟩,⟨(R Z2884 u64 64),(R Z7162 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4047 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1495 u89 89),(R Z5107 u109 109),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2242,Z6488,Z2242,Z2242⟩,⟨(R Z3207 u122 122),Z7508,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u90 Z895 90),Z4530,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1736 u42 42),(R Z5595 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u48 (R u16 Z2461 16) 48),Z6666,(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,⟨Z3428,Z7699,Z3428,Z3428⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43157 ok43157)
