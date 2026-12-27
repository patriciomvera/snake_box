import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s34205 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408225) (lf 96768163708966) (lf 90119)) (node (lf 1035923583015338118) (lf 954857684640120876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632502259728) (lf 138553095848026) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7584194661) (lf 101164465455116) (lf 7584194661) (lf 7584194661))) (node (node (lf 7379454317793767374980) (lf 11543085063) (lf 14898937916) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 1026916379263418414) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151174) (lf 9298194957620464107604) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023603) (lf 8117504219226196017166) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 12483338298) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 12482723894) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224362949183415074970) (lf 1022407285298987028) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056379) (lf 7010456384819777716246) (lf 2056379) (lf 2056379))) (node (node (lf 120957017735316) (lf 1026937272199315540) (lf 120957017735316) (lf 120957017735316)) (node (lf 13624729795) (lf 102261024473146) (lf 13624729795) (lf 13624729795)) (node (lf 16443613413) (lf 124806918275128) (lf 16443613413) (lf 16443613413)) (node (lf 3408175) (lf 10335256602) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335435) (lf 3391851) (lf 118758396592166) (lf 1335435)) (node (lf 1450153) (lf 9371783753541599313964) (lf 1450153) (lf 1450153)) (node (lf 6107586579) (lf 139653412798566) (lf 6107586579) (lf 6107586579)) (node (lf 7584211023) (lf 6124994650483552600078) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 95666571755566) (lf 118760544075846) (lf 13624369291)) (node (lf 26941189365777) (lf 116559910174766) (lf 26941189365777) (lf 26941189365777)) (node (lf 135804116066455) (lf 9372062999808240975958) (lf 135804116066455) (lf 135804116066455)) (node (lf 958565) (lf 8191029990041315360788) (lf 958565) (lf 958565))) (node (node (lf 83573018345606) (lf 14227767301) (lf 83573018345606) (lf 83573018345606)) (node (lf 94905178124558541550665754) (lf 16107044918) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510338139) (lf 1130525562327777302) (lf 6510338139) (lf 6510338139)) (node (lf 14093884496544902398014) (lf 738672806287671318) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375563287) (lf 1026940570734198874) (lf 6375563287) (lf 6375563287)) (node (lf 56630687899719) (lf 981886979791339578) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175128805) (lf 12751495230) (lf 16175128805) (lf 16175128805)) (node (lf 3424567) (lf 7969822190140798730272) (lf 3424567) (lf 3424567)))) (node (node (node (lf 122887) (lf 3252619) (lf 122057602613296) (lf 122887)) (node (lf 6862972516324592599178) (lf 8043735273822407524396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51133264076869) (lf 1144031961552699470) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129722499121) (lf 8117261024846317568014) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 95667109314694) (lf 1035923580867362862) (lf 95667109314694) (lf 95667109314694)) (node (lf 16174686381) (lf 1116988373153202222) (lf 16174686381) (lf 16174686381)) (node (lf 103972048137830297449857048) (lf 1080990361923141728) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523800631) (lf 747678906030800916) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893333) (lf 16643981317) (lf 10268893333) (lf 10268893333)) (node (lf 34638576148527) (lf 117654187327542) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523604047) (lf 1022438072430329888) (lf 8523604047) (lf 8523604047)) (node (lf 3178761) (lf 7674701301061115166742) (lf 3178761) (lf 3178761))) (node (node (lf 1319057) (lf 1135032459349426276) (lf 1319057) (lf 1319057)) (node (lf 5973352521) (lf 14227767374) (lf 5973352521) (lf 5973352521)) (node (lf 1080990369708572840) (lf 1022438076188426328) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3227973) (lf 114359947362336) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605869320014184452) (lf 3359103) (lf 118759604551736) (lf 79791760605869320014184452)) (node (lf 1062944631225090188) (lf 1026915279752134700) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704738771141) (lf 1144050653250650190) (lf 134704738771141) (lf 134704738771141)) (node (lf 958515) (lf 96766553096206) (lf 958515) (lf 958515))) (node (node (lf 10805715085) (lf 117656670355510) (lf 10805715085) (lf 10805715085)) (node (lf 4094107685) (lf 8855419035764380090414) (lf 4094107685) (lf 4094107685)) (node (lf 51133398278171) (lf 1022431474018287628) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130777) (lf 9932603412) (lf 16712130777) (lf 16712130777))) (node (node (lf 14698111115) (lf 9060483150) (lf 14698111115) (lf 14698111115)) (node (lf 12819308705) (lf 1135039055815114806) (lf 12819308705) (lf 12819308705)) (node (lf 53332287299617) (lf 1022425978204897318) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211543) (lf 120956346138646) (lf 3211543) (lf 3211543))) (node (node (lf 774711505958748292) (lf 1135043454599921784) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535523139599) (lf 136353669906516) (lf 44535523139599) (lf 44535523139599)) (node (lf 1958125) (lf 6051207673089068548108) (lf 1958125) (lf 1958125)) (node (lf 3408215) (lf 7674674287159932289060) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 101166210285606) (lf 548875)) (node (lf 3825541159) (lf 1135001672419295276) (lf 3825541159) (lf 3825541159)) (node (lf 14027391120) (lf 16107044960) (lf 14027391120) (lf 14027391120)) (node (lf 7315693613) (lf 114358605185036) (lf 7315693613) (lf 7315693613))) (node (node (lf 2885787659) (lf 954857687928700972) (lf 114361960628286) (lf 2885787659)) (node (lf 131403519221903) (lf 102266258800686) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511432038389123694614) (lf 9372062998708729348180) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859763) (lf 118756785979406) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 954865384510095418) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655849) (lf 981886979388424246) (lf 3825655849) (lf 3825655849)) (node (lf 68725987057755) (lf 1022421578950361108) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050675347516) (lf 8191048005539336503318) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214813719) (lf 1135023663256404052) (lf 2214813719) (lf 2214813719)) (node (lf 11953868501719538221060) (lf 1144016568389845050) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16443547813) (lf 16845832248) (lf 16443547813) (lf 16443547813)) (node (lf 3522863) (lf 104463939911706) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597603) (lf 3375473) (lf 828759092486406192) (lf 1597603)) (node (lf 3020251171) (lf 119858310889516) (lf 3020251171) (lf 3020251171)) (node (lf 14295916691) (lf 138555109113976) (lf 14295916691) (lf 14295916691)) (node (lf 7449927727) (lf 7010438366023221690382) (lf 7449927727) (lf 7449927727))) (node (node (lf 1206973497100812292) (lf 11678031918) (lf 8117540284307098763344) (lf 1206973497100812292)) (node (lf 11215841098488869093392) (lf 125356003328046) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076770979996205891734) (lf 1080983764853325914) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114389) (lf 6789122476433113088020) (lf 16712114389) (lf 16712114389))) (node (node (lf 117657878806662) (lf 14362386518) (lf 117657878806662) (lf 117657878806662)) (node (lf 105015911276699) (lf 117653516173366) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701903) (lf 124804905009178) (lf 69825498701903) (lf 69825498701903)) (node (lf 140203773386943) (lf 91269531746326) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228046863) (lf 1135026961925505114) (lf 4228046863) (lf 4228046863)) (node (lf 118210990497987) (lf 1026922976333529146) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175128745) (lf 16845930564) (lf 16175128745) (lf 16175128745)) (node (lf 3227961) (lf 999887084515196960) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1171591) (lf 3449251) (lf 990893079265771576) (lf 1171591)) (node (lf 33538393350157) (lf 9150539918246993887276) (lf 33538393350157) (lf 33538393350157)) (node (lf 64327135043605) (lf 1117012562409111630) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510795824) (lf 6789122473134578204686) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473615) (lf 1116988374160179246) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 8043735274921919152174) (lf 1466419) (lf 1466419)) (node (lf 136903762043081) (lf 1144046255204073568) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114800375) (lf 91269397528596) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805780629) (lf 16912449541) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705583) (lf 119853210615862) (lf 69823216705583) (lf 69823216705583)) (node (lf 139652943790294) (lf 16845635616) (lf 139652943790294) (lf 139652943790294)) (node (lf 3293449) (lf 104463671476246) (lf 3293449) (lf 3293449))) (node (node (lf 11476967587) (lf 1080990363466727526) (lf 11476967587) (lf 11476967587)) (node (lf 1646791) (lf 15301640270) (lf 1646791) (lf 1646791)) (node (lf 909421) (lf 16846094424) (lf 909421) (lf 909421)) (node (lf 3227975) (lf 8191345248612301635616) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1384583) (lf 3473791) (lf 999903577189630012) (lf 1384583)) (node (lf 34637904994343) (lf 8855464070661142249516) (lf 34637904994343) (lf 34637904994343)) (node (lf 134705007206549) (lf 9298122900026426048596) (lf 134705007206549) (lf 134705007206549)) (node (lf 811091) (lf 101164599672846) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 8926265398) (lf 14027071633) (lf 14027071633)) (node (lf 11363716799950966112292) (lf 1035923578652721198) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 104576584825608357357895706) (lf 1022399588314824718) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114361) (lf 108861583835156) (lf 16712114361) (lf 16712114361))) (node (node (lf 981886983751221386) (lf 126452897726542) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12752191664) (lf 116560715481146) (lf 12752191664) (lf 12752191664)) (node (lf 12986944728738332016672) (lf 16845684774) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3490079) (lf 7674566195271317061658) (lf 3490079) (lf 3490079))) (node (node (lf 1026915284316102788) (lf 783720896786710572) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 52232104534087) (lf 14362083414) (lf 52232104534087) (lf 52232104534087)) (node (lf 1941675) (lf 7674566187574735667212) (lf 1941675) (lf 1941675)) (node (lf 3211609) (lf 855774093315112996) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 999890383050080294) (lf 1204357)) (node (lf 11342766245) (lf 7822257251347178405932) (lf 11342766245) (lf 11342766245)) (node (lf 131955422724240) (lf 126459138850916) (lf 131955422724240) (lf 131955422724240)) (node (lf 16175177901) (lf 5903624714399380570126) (lf 16175177901) (lf 16175177901))) (node (node (lf 9597722763) (lf 1035922481221517356) (lf 120959030493246) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 8043618181331607306286) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441649815) (lf 9371927891819419615318) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389599349) (lf 5903633724897170210836) (lf 8389599349) (lf 8389599349))) (node (node (lf 14295441557) (lf 1026922978682372154) (lf 14295441557) (lf 14295441557)) (node (lf 66524279136281) (lf 1135009369000722486) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853205) (lf 16845537300) (lf 14832853205) (lf 14832853205)) (node (lf 1139548161054703836) (lf 7010483406417541988374) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2214780943) (lf 117656670437462) (lf 2214780943) (lf 2214780943)) (node (lf 125908377182403) (lf 8855392020763685584954) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219142) (lf 124809065988156) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3309873) (lf 120956614574106) (lf 3309873) (lf 3309873)))) (node (node (node (lf 172037) (lf 3482023) (lf 11811651632) (lf 172037)) (node (lf 11745468587) (lf 131952938975276) (lf 11745468587) (lf 11745468587)) (node (lf 14698569923) (lf 116554675683406) (lf 14698569923) (lf 14698569923)) (node (lf 16175194343) (lf 8117243010447808053262) (lf 16175194343) (lf 16175194343))) (node (node (lf 11611021453) (lf 954858787440328750) (lf 120960238452816) (lf 11611021453)) (node (lf 97318524526737) (lf 138550143057966) (lf 97318524526737) (lf 97318524526737)) (node (lf 53332287348821) (lf 8855473103149164445786) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135043461982748884) (lf 87970862596116) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3825410071) (lf 1089632) (lf 3825410071) (lf 3825410071)) (node (lf 1126004372998013082) (lf 136347495546934) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 69825364451415) (lf 16845586458) (lf 69825364451415) (lf 69825364451415)) (node (lf 1148555359906676926) (lf 828744798835245078) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10551960982613844508694) (lf 131950321729632) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 8486466154191170060422) (lf 1144016568389992506) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175112393) (lf 13288366150) (lf 16175112393) (lf 16175112393)) (node (lf 3440955) (lf 8117423164328507850784) (lf 3440955) (lf 3440955)))) (node (node (node (lf 139271) (lf 3219847) (lf 7969876246530466807864) (lf 139271)) (node (lf 97318390292621) (lf 8855401020266358947884) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237843) (lf 131948912312398) (lf 121510599237843) (lf 121510599237843)) (node (lf 16175177937) (lf 7969714093854136991758) (lf 16175177937) (lf 16175177937))) (node (node (lf 5435957261) (lf 1144009971924451374) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 9298113871936450363438) (lf 12550824099) (lf 12550824099)) (node (lf 1117012018962530504) (lf 9372081021903331885156) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 17114783959) (lf 7231952420594004721684) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563942553) (lf 17046741118) (lf 14563942553) (lf 14563942553)) (node (lf 8523341879) (lf 1144034160575987766) (lf 8523341879) (lf 8523341879)) (node (lf 53332690051153) (lf 137999715631140) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260685) (lf 7969885235038023893014) (lf 3260685) (lf 3260685))) (node (node (lf 12013887651) (lf 1135033558995271782) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 16912449614) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 5903597691702104670220) (lf 909411) (lf 909411)) (node (lf 3490127) (lf 747687702123823140) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384581) (lf 116557158711303) (lf 999907975236206652) (lf 1384581)) (node (lf 34637770711055) (lf 9372080991117006307372) (lf 34637770711055) (lf 34637770711055)) (node (lf 9003002018649834406036) (lf 8855419056655101018196) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023669) (lf 9529950222) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 126452763508790) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930803) (lf 9298185929530488422446) (lf 34638441930803) (lf 34638441930803)) (node (lf 122610379350219) (lf 124804099702798) (lf 122610379350219) (lf 122610379350219)) (node (lf 2056315) (lf 8191327227616722354196) (lf 2056315) (lf 2056315))) (node (node (lf 10403094669) (lf 138547525812302) (lf 10403094669) (lf 10403094669)) (node (lf 12349472928) (lf 125356808634426) (lf 12349472928) (lf 12349472928)) (node (lf 1876195) (lf 1022435874480783408) (lf 1876195) (lf 1876195)) (node (lf 3277089) (lf 87971265249306) (lf 3277089) (lf 3277089))) (node (node (lf 56628540203047) (lf 8043564137036567134252) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929465358) (lf 136353804124246) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958059) (lf 8191093036038052151308) (lf 1958059) (lf 1958059)) (node (lf 3359067) (lf 999889283538452516) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 104464745218086) (lf 1204359)) (node (lf 11879653541) (lf 8412553061706957799468) (lf 11879653541) (lf 11879653541)) (node (lf 6107619411) (lf 139653278580836) (lf 6107619411) (lf 6107619411)) (node (lf 1135039063399366828) (lf 8191020979543525720078) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10403045515) (lf 1135001673023848492) (lf 8191345268403510935620) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 9150422825756193669166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 118211661586583) (lf 1144031961552781398) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566565) (lf 7010438369321756573716) (lf 8389566565) (lf 8389566565))) (node (node (lf 47832447000599) (lf 1135009369739460666) (lf 47832447000599) (lf 47832447000599)) (node (lf 136351858360472) (lf 14362001462) (lf 136351858360472) (lf 136351858360472)) (node (lf 1826911) (lf 1022413882503069718) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703836) (lf 8191075027137100775446) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6375612431) (lf 1135024762902249558) (lf 6375612431) (lf 6375612431)) (node (lf 8412670170696942895236) (lf 8412679170193105797178) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 1007676) (lf 16040911015) (lf 16040911015)) (node (lf 3473717) (lf 91270202834976) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1220741) (lf 3424627) (lf 114361021104176) (lf 1220741)) (node (lf 11745452195) (lf 981879282807193644) (lf 11745452195) (lf 11745452195)) (node (lf 48933972369429) (lf 981902372551442510) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040911023) (lf 6493947546356924235790) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723237347941498886) (lf 95666437881902) (lf 122060286967896) (lf 81605370723237347941498886)) (node (lf 16174686383) (lf 981880382318821422) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769417) (lf 9372063002007264231514) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147479) (lf 7969732111551181389844) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893717) (lf 15436128358) (lf 5972893717) (lf 5972893717)) (node (lf 8389107771) (lf 1026937269984591926) (lf 8389107771) (lf 8389107771)) (node (lf 8523604059) (lf 124805307662368) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 855766396733718550) (lf 3482023) (lf 3482023))) (node (node (lf 6509830169) (lf 1035953267547095140) (lf 6509830169) (lf 6509830169)) (node (lf 5436416071) (lf 9298239979323086733370) (lf 5436416071) (lf 5436416071)) (node (lf 16712081609) (lf 1022439175163199568) (lf 16712081609) (lf 16712081609)) (node (lf 3350935) (lf 108862389141536) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335889) (lf 3441021) (lf 8191291218610912624696) (lf 335889)) (node (lf 792728653582860428) (lf 8412697176895033917484) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510330785941) (lf 1080990361923141710) (lf 121510330785941) (lf 121510330785941)) (node (lf 1085498367919390896) (lf 738668408241160206) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9731956877) (lf 1105974) (lf 9731956877) (lf 9731956877)) (node (lf 3825623077) (lf 8855401021365870575662) (lf 3825623077) (lf 3825623077)) (node (lf 1117012018962432152) (lf 1022405085738827788) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1693419988264583256) (lf 101165002326036) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6107389979) (lf 117656804573262) (lf 6107389979) (lf 6107389979)) (node (lf 17114325167) (lf 138546787385398) (lf 17114325167) (lf 17114325167)) (node (lf 53332689952801) (lf 16845668388) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195157) (lf 114359276273686) (lf 3195157) (lf 3195157))) (node (node (lf 6778363941) (lf 1135039056553410672) (lf 6778363941) (lf 6778363941)) (node (lf 6107553867) (lf 14227865684) (lf 6107553867) (lf 6107553867)) (node (lf 811083) (lf 6051198665889813790732) (lf 811083) (lf 811083)) (node (lf 3342673) (lf 8191147092427720228900) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646737) (lf 94567060127788) (lf 999917870841004092) (lf 1646737)) (node (lf 91277957943849737030778894) (lf 954858784151748654) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 1144030862041153620) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 8191210130727875624974) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 138547391594550) (lf 10403094675) (lf 10403094675)) (node (lf 31339772698647) (lf 9298239972726016966702) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245001371) (lf 15234875406) (lf 122610245001371) (lf 122610245001371)) (node (lf 1007675) (lf 122055723565076) (lf 1007675) (lf 1007675))) (node (node (lf 14832378005) (lf 981901273039798279) (lf 14832378005) (lf 14832378005)) (node (lf 5570617411) (lf 138550948364346) (lf 5570617411) (lf 5570617411)) (node (lf 1876069) (lf 15235153968) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 96767358402586) (lf 3440941) (lf 3440941))) (node (node (lf 783718705347707014) (lf 9371729710346070769708) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 53331750412361) (lf 125358956118106) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056363) (lf 8191147079233580695564) (lf 2056363) (lf 2056363)) (node (lf 3490139) (lf 104464611000356) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548871) (lf 3440993) (lf 828753594928267302) (lf 548871)) (node (lf 1384489) (lf 981879282806997036) (lf 1384489) (lf 1384489)) (node (lf 12396716465226540187664) (lf 139652607492186) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389533805) (lf 999876089398919180) (lf 8389533805) (lf 8389533805))) (node (node (lf 1138699) (lf 11543830572) (lf 7969885257028256448574) (lf 1138699)) (node (lf 131403519221927) (lf 1116988373153005614) (lf 131403519221927) (lf 131403519221927)) (node (lf 103367511432038939215151126) (lf 9298239993616737894484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056419) (lf 8191291195521168441358) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 12483354682) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 102259816349750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 1022413882368851988) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 7674539171474529533974) (lf 2072701) (lf 2072701))) (node (node (lf 120957017735308) (lf 1035944471588290644) (lf 120957017735308) (lf 120957017735308)) (node (lf 14161600707) (lf 1080966172667134010) (lf 14161600707) (lf 14161600707)) (node (lf 15906676933) (lf 882806688678707256) (lf 15906676933) (lf 15906676933)) (node (lf 3440943) (lf 7674701303260138422298) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597579) (lf 3457387) (lf 8191345251910836518950) (lf 1597579)) (node (lf 1515689) (lf 11543363628) (lf 1515689) (lf 1515689)) (node (lf 14430150867) (lf 136355548954736) (lf 14430150867) (lf 14430150867)) (node (lf 7584210991) (lf 6493929531958414721038) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 837765192095219717) (lf 8191345269503022563398) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 117659421818926) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571270) (lf 9372081014206750490710) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958549) (lf 82473304375316) (lf 958549) (lf 958549))) (node (node (lf 963853893275631750) (lf 14228168788) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550600218) (lf 16643981366) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690001999) (lf 16845553686) (lf 53332690001999) (lf 53332690001999)) (node (lf 14093884496544365527102) (lf 90170020102166) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 4228079631) (lf 1026940570868416602) (lf 4228079631) (lf 4228079631)) (node (lf 56630687948871) (lf 8855419042361449857082) (lf 56630687948871) (lf 56630687948871)) (node (lf 16711999717) (lf 15235268670) (lf 16711999717) (lf 16711999717)) (node (lf 3473719) (lf 8191183119025716002848) (lf 3473719) (lf 3473719)))) (node (node (node (lf 188423) (lf 3375481) (lf 855785088431390776) (lf 188423)) (node (lf 1417261) (lf 954857685445673004) (lf 1417261) (lf 1417261)) (node (lf 51133264076821) (lf 119853210615886) (lf 51133264076821) (lf 51133264076821)) (node (lf 1657386792662171728) (lf 8191048001141289992206) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1187857) (lf 1080959577006932014) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 1135002771931119662) (lf 16174686377) (lf 16174686377)) (node (lf 119311441764553) (lf 1135033558256894048) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986798679) (lf 7010510426915794632724) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780631) (lf 16644087928) (lf 10805780631) (lf 10805780631)) (node (lf 4228341815) (lf 1035945568885194806) (lf 4228341815) (lf 4228341815)) (node (lf 140202699612375) (lf 1022439171941974048) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211529) (lf 7969849206241004863510) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 1135032459483644004) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 14362001486) (lf 13490512069) (lf 13490512069)) (node (lf 1117019166727536808) (lf 1022439175700070488) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3260741) (lf 8117540257918819696672) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1106053) (lf 3383707) (lf 8191345261806441168952) (lf 1106053)) (node (lf 1062946280693858444) (lf 1080958476085887020) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307415701) (lf 1144052852273938510) (lf 119311307415701) (lf 119311307415701)) (node (lf 974947) (lf 828740400788733966) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 117656804573238) (lf 11879456909) (lf 11879456909)) (node (lf 4094107669) (lf 9150566940944269787182) (lf 4094107669) (lf 4094107669)) (node (lf 50033349713947) (lf 1022438071088152588) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130745) (lf 8191210134026410508308) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698373275) (lf 125353251864654) (lf 14698373275) (lf 14698373275)) (node (lf 12819243169) (lf 1135043453861691446) (lf 12819243169) (lf 12819243169)) (node (lf 12986944728738600517712) (lf 1022431475763118118) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227927) (lf 122055857782806) (lf 3227927) (lf 3227927))) (node (node (lf 8412490009117514285188) (lf 1144050653720461432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 52232238784583) (lf 138552693194836) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941731) (lf 8117243009348296425484) (lf 1941731) (lf 1941731)) (node (lf 3424599) (lf 7969822192339821985828) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548883) (lf 3375461) (lf 855775192826740774) (lf 548883)) (node (lf 3288670245) (lf 1144008871808253996) (lf 3288670245) (lf 3288670245)) (node (lf 131955422724240) (lf 16643981408) (lf 131955422724240) (lf 131955422724240)) (node (lf 8389500973) (lf 118756651761676) (lf 8389500973) (lf 8389500973))) (node (node (lf 5033271307) (lf 981879285692973100) (lf 8191327250706466537534) (lf 5033271307)) (node (lf 105015105904783) (lf 837765193437495342) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311441748119) (lf 981902372954128470) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 8191345238716696985614) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 963872583764852794) (lf 1220629) (lf 1220629)) (node (lf 3825655833) (lf 102261024309302) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605909) (lf 1022435872601735188) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020088513050675216444) (lf 84672461881366) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2214813711) (lf 1135023663390621780) (lf 2214813711) (lf 2214813711)) (node (lf 11953940559313576148996) (lf 7896161328929044070458) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 104460248924220) (lf 15369543845) (lf 15369543845)) (node (lf 3211569) (lf 114359544709146) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 101166881374256) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 11543511084) (lf 3959791659) (lf 3959791659)) (node (lf 14698602707) (lf 139654620758136) (lf 14698602707) (lf 14698602707)) (node (lf 8523735119) (lf 7305586271203111387150) (lf 8523735119) (lf 8523735119))) (node (node (lf 1206988890263601156) (lf 11678048302) (lf 8191327260602071187536) (lf 1206988890263601156)) (node (lf 11216124826914795094032) (lf 126455514972206) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061472918) (lf 1135026961187078234) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549861) (lf 7674566191972782178324) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253401) (lf 14362402902) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 6443089974) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338127) (lf 1022421579353014298) (lf 6510338127) (lf 6510338127)) (node (lf 1148555360443678942) (lf 792716001816215574) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6375530511) (lf 1144034161046044762) (lf 6375530511) (lf 6375530511)) (node (lf 127008023044291) (lf 1035930175722487866) (lf 127008023044291) (lf 127008023044291)) (node (lf 16711999689) (lf 1022431477910601798) (lf 16711999689) (lf 16711999689)) (node (lf 3277113) (lf 10737909792) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1237127) (lf 3473785) (lf 12348522552) (lf 1237127)) (node (lf 33538124849165) (lf 9298113870836938735660) (lf 33538124849165) (lf 33538124849165)) (node (lf 102762089264516544363790356) (lf 1135026961187029070) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792661942320) (lf 720654009731645454) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5435957263) (lf 1135002772535476270) (lf 5435957263) (lf 5435957263)) (node (lf 450611) (lf 954858784957300782) (lf 450611) (lf 450611)) (node (lf 136903762043033) (lf 1144050653250650208) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130791) (lf 96766955749396) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393365) (lf 16912523388) (lf 12416393365) (lf 12416393365)) (node (lf 8523341883) (lf 1026940568519524406) (lf 8523341883) (lf 8523341883)) (node (lf 17047478490) (lf 1022408385884373028) (lf 17047478490) (lf 17047478490)) (node (lf 3326217) (lf 7969876227838769135638) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 1117019160351539302) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 15435874382) (lf 14027399365) (lf 14027399365)) (node (lf 893027) (lf 15235514460) (lf 893027) (lf 893027)) (node (lf 3342663) (lf 120957017227296) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646727) (lf 3506559) (lf 12751192124) (lf 1646727)) (node (lf 26941189316623) (lf 9298185928430976794668) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704470204565) (lf 9371909876321398472788) (lf 134704470204565) (lf 134704470204565)) (node (lf 811059) (lf 855761998687207438) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 9060483126) (lf 14027202705) (lf 14027202705)) (node (lf 11363716799950966112276) (lf 1080959575597514798) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 104576584816600607743361050) (lf 1022401787338113038) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905641107641) (lf 7969930269934786052116) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10805797013) (lf 131950321729614) (lf 10805797013) (lf 10805797013)) (node (lf 12752191648) (lf 117660227125306) (lf 12752191648) (lf 12752191648)) (node (lf 12986944727638820388896) (lf 124806381404208) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522847) (lf 7969714100451206758426) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 6862972516317008347180) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 125358687682646) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958115) (lf 87970325725196) (lf 1958115) (lf 1958115)) (node (lf 3227993) (lf 936838887815741476) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 11140562982) (lf 1335429)) (node (lf 11879653543) (lf 7896044227642150830124) (lf 11879653543) (lf 11879653543)) (node (lf 1728595) (lf 131956697071716) (lf 1728595) (lf 1728595)) (node (lf 16980484325) (lf 6124985643284297842702) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403029131) (lf 1080958477495304236) (lf 122058542137406) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 837765194645454894) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804250415255) (lf 1026938369496318038) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131109) (lf 6051207677487115059220) (lf 8121131109) (lf 8121131109))) (node (node (lf 954846693886673028) (lf 1035930177802911802) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11511308765289750265880) (lf 1144016568389681206) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16980353243) (lf 1022401787874983958) (lf 16980353243) (lf 16980353243)) (node (lf 139105000128748) (lf 7674566193072293806102) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 4228128791) (lf 1026938371710943318) (lf 4228128791) (lf 4228128791)) (node (lf 125908377215173) (lf 9150539925943575281722) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012121219110) (lf 120952923586620) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375413) (lf 122056126218266) (lf 3375413) (lf 3375413)))) (node (node (node (lf 303109) (lf 3539313) (lf 104465416306736) (lf 303109)) (node (lf 11611234467) (lf 136350985551916) (lf 11611234467) (lf 11611234467)) (node (lf 14698569875) (lf 1117009263874179150) (lf 14698569875) (lf 14698569875)) (node (lf 17114734831) (lf 8191029986742780477454) (lf 17114734831) (lf 17114734831))) (node (node (lf 774698310208405636) (lf 954858787574546478) (lf 122059750096976) (lf 774698310208405636)) (node (lf 132503030849709) (lf 139649654702126) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426882133) (lf 9298194960918998990938) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 738671706776043540) (lf 2023543) (lf 2023543))) (node (node (lf 5972893719) (lf 1106016) (lf 5972893719) (lf 5972893719)) (node (lf 1126002723126591642) (lf 138546787237942) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6376087639) (lf 1022407286104293408) (lf 6376087639) (lf 6376087639)) (node (lf 9408965512754617893054) (lf 7674674279463350894614) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613844508686) (lf 131950455947360) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1035945575462789254) (lf 8855464078357723643962) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175112361) (lf 16845946950) (lf 16175112361) (lf 16175112361)) (node (lf 3473723) (lf 8191210140623480274976) (lf 3473723) (lf 3473723)))) (node (node (node (lf 204807) (lf 3375485) (lf 8117450199120411656248) (lf 204807)) (node (lf 97318390243469) (lf 9150548925446248644652) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530437) (lf 138546787385422) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175177905) (lf 8117288046444081840142) (lf 16175177905) (lf 16175177905))) (node (node (lf 3288604689) (lf 102263507337270) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 9371900848231422787630) (lf 12550824083) (lf 12550824083)) (node (lf 977398781112287384) (lf 9372081023002843512934) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 16577781975) (lf 7674674278363839266836) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139161) (lf 17046757502) (lf 14564139161) (lf 14564139161)) (node (lf 8523341871) (lf 125351037239350) (lf 8523341871) (lf 8523341871)) (node (lf 53332690051105) (lf 1022421580024102948) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326221) (lf 108861718052886) (lf 3326221) (lf 3326221))) (node (node (lf 8338730055520019054755) (lf 1144040758115811430) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712329) (lf 17046683726) (lf 1712329) (lf 1712329)) (node (lf 1007727) (lf 7010402336126691033100) (lf 1007727) (lf 1007727)) (node (lf 3211601) (lf 7010510435711887654948) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1646725) (lf 783720902088310828) (lf 13288128572) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 837765192095285294) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9002984002601856041108) (lf 1035944469373648980) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056437) (lf 7674701296663068655630) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 131950321729590) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796967) (lf 9371972905825460846638) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610379350171) (lf 1022425976594284558) (lf 122610379350171) (lf 122610379350171)) (node (lf 1024123) (lf 118757188632596) (lf 1024123) (lf 1024123))) (node (node (lf 14832328853) (lf 139647037456462) (lf 14832328853) (lf 14832328853)) (node (lf 1597507) (lf 126456320278586) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 1022438073504071728) (lf 1892579) (lf 1892579)) (node (lf 3260709) (lf 90170288537626) (lf 3260709) (lf 3260709))) (node (node (lf 88858040197222780681601030) (lf 783720899605282860) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100949364644900102929432590) (lf 138552827412566) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1859787) (lf 90169349013516) (lf 1859787) (lf 1859787)) (node (lf 3391835) (lf 11006345252) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3506535) (lf 7969885243834116915238) (lf 1335431)) (node (lf 12416524453) (lf 8855274919476792344620) (lf 12416524453) (lf 12416524453)) (node (lf 5839151171) (lf 131956831289446) (lf 5839151171) (lf 5839151171)) (node (lf 1957999) (lf 81373390077966) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 1135001673158066220) (lf 120959433146436) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 9297996778346138517550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653068487) (lf 8855473100950141190230) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566549) (lf 7231799298206673846292) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838921751) (lf 1144016568860000314) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 14630469686) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 124804636573718) (lf 53332690034775) (lf 53332690034775)) (node (lf 2089087) (lf 87970996813846) (lf 2089087) (lf 2089087))) (node (node (lf 6375858209) (lf 1144031962022789206) (lf 6375858209) (lf 6375858209)) (node (lf 1026937276495052932) (lf 8855401027962940342330) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 2056252) (lf 16577781927) (lf 16577781927)) (node (lf 3522869) (lf 96767761055776) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1351813) (lf 3473779) (lf 118759067680816) (lf 1351813)) (node (lf 12550791339) (lf 1080958476085739564) (lf 12550791339) (lf 12550791339)) (node (lf 51132995625029) (lf 117654187327566) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114718383) (lf 7010456380421731205134) (lf 17114718383) (lf 17114718383))) (node (node (lf 783705509597364358) (lf 95666572099630) (lf 122060555403356) (lf 783705509597364358)) (node (lf 132503030849681) (lf 95663954706478) (lf 132503030849681) (lf 132503030849681)) (node (lf 103971162662587912732344344) (lf 9372081016405773746266) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121147447) (lf 8117306064141126238228) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825475609) (lf 15436144742) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860077) (lf 1080980466318344246) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418639) (lf 1022424878290599968) (lf 69825364418639) (lf 69825364418639)) (node (lf 3514795) (lf 990874387568099350) (lf 3514795) (lf 3514795))) (node (node (lf 6509830161) (lf 1080989263820882020) (lf 6509830161) (lf 6509830161)) (node (lf 5973286983) (lf 9372026955618059157562) (lf 5973286983) (lf 5973286983)) (node (lf 16712081577) (lf 15235416144) (lf 16712081577) (lf 16712081577)) (node (lf 3547567) (lf 7969930276531855818784) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598033) (lf 3473789) (lf 114361557975096) (lf 598033)) (node (lf 1062946280693907620) (lf 8855419034664868462636) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 117112149942421) (lf 1135033558256894030) (lf 117112149942421) (lf 117112149942421)) (node (lf 974965) (lf 90169483231246) (lf 974965) (lf 974965))) (node (node (lf 10805715087) (lf 8926117942) (lf 10805715087) (lf 10805715087)) (node (lf 3825623061) (lf 9150548926545760272430) (lf 3825623061) (lf 3825623061)) (node (lf 1117012018828214424) (lf 1022413881831981068) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 1693419988264583224) (lf 855765297222090772) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12550627475) (lf 119855693643854) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866543) (lf 139646433230902) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332555800657) (lf 124805710315558) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277077) (lf 8191327228716233981974) (lf 3277077) (lf 3277077))) (node (node (lf 88255274378863047984037892) (lf 1144046255673950320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698504387) (lf 125358553464916) (lf 14698504387) (lf 14698504387)) (node (lf 811051) (lf 6493920523659648335884) (lf 811051) (lf 811051)) (node (lf 3375445) (lf 96768029491236) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1384601) (lf 837764097616855084) (lf 14496235580) (lf 1384601)) (node (lf 97318524510375) (lf 963865983540707374) (lf 97318524510375) (lf 97318524510375)) (node (lf 48934106587207) (lf 8486529211176512684116) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056439) (lf 104463134605326) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 138547525812278) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 9372026949020989390894) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029675210) (lf 16845488142) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072827) (lf 5903651740395191353366) (lf 2072827) (lf 2072827))) (node (node (lf 14832377997) (lf 981901276059746388) (lf 14832377997) (lf 14832377997)) (node (lf 13356277955) (lf 139650460008506) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418382426180) (lf 11812167728) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457325) (lf 101165404979226) (lf 3457325) (lf 3457325))) (node (node (lf 8486285992611741450374) (lf 837764092583657516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62128917192783) (lf 126458467762266) (lf 62128917192783) (lf 62128917192783)) (node (lf 1663147) (lf 96766418878476) (lf 1663147) (lf 1663147)) (node (lf 3539291) (lf 108862657576996) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155659) (lf 3473761) (lf 8117396146029278461990) (lf 155659)) (node (lf 2751782949) (lf 94564442882092) (lf 2751782949) (lf 2751782949)) (node (lf 12396716473473078722576) (lf 15301640288) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584194605) (lf 9395732492) (lf 7584194605) (lf 7584194605))) (node (node (lf 1006739467) (lf 94566926106668) (lf 108864402407486) (lf 1006739467)) (node (lf 105015240155279) (lf 1135002771930923054) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511405016791359471638) (lf 9372026969911710318676) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056403) (lf 114358739402766) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 102263507501114) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 954865381221548086) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810525) (lf 1022418280415428628) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 7969687076654419230742) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120956615032972) (lf 1080980467727859796) (lf 120956615032972) (lf 120956615032972)) (node (lf 8338874188302428700867) (lf 1116994970222968890) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676901) (lf 1130525564609478712) (lf 15906676901) (lf 15906676901)) (node (lf 3457327) (lf 7969849208440028119066) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3539307) (lf 120957419880486) (lf 1335443)) (node (lf 1400875) (lf 116559775957036) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 138554572243056) (lf 14698586323) (lf 14698586323)) (node (lf 8523735143) (lf 6789077437138304417806) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 837765197128482862) (lf 120959567364166) (lf 1155085)) (node (lf 62125695672361) (lf 119858445107246) (lf 62125695672361) (lf 62125695672361)) (node (lf 8191327264458147414166) (lf 1026940568519573594) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980582645) (lf 84672327663636) (lf 16980582645) (lf 16980582645))) (node (node (lf 963853893275631750) (lf 14227767303) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178115550791936065562) (lf 16912449590) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701911) (lf 1022405086678351898) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457101795695841518534718) (lf 747680005542428694) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6375563279) (lf 1117012563281772634) (lf 6375563279) (lf 6375563279)) (node (lf 98530627489893313900199942) (lf 9150566947541339553850) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081639) (lf 16845881406) (lf 16712081639) (lf 16712081639)) (node (lf 3522871) (lf 101165807632416) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3408249) (lf 882806686598266936) (lf 319495)) (node (lf 33538393350181) (lf 8486457131592242069548) (lf 33538393350181) (lf 33538393350181)) (node (lf 48933972254741) (lf 1035947767908483150) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792662171696) (lf 84671925010446) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1140973581) (lf 1080959577141149742) (lf 1140973581) (lf 1140973581)) (node (lf 16174686353) (lf 1144009971320078382) (lf 16174686353) (lf 16174686353)) (node (lf 136903762043093) (lf 1144040757645852768) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986798647) (lf 8117315071340380995604) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393367) (lf 16643981319) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705591) (lf 1080981565829988406) (lf 69823216705591) (lf 69823216705591)) (node (lf 139652943790294) (lf 1130525562998865952) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227913) (lf 8117423158830949711894) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 1144039658604183652) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 14630469710) (lf 14027399367) (lf 14027399367)) (node (lf 1117024664419893416) (lf 14496325720) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3342661) (lf 8191327234213792120864) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1187975) (lf 3408255) (lf 120958627840056) (lf 1187975)) (node (lf 1433647) (lf 1135001672419639340) (lf 1433647) (lf 1433647)) (node (lf 134704738771093) (lf 963886874932985940) (lf 134704738771093) (lf 134704738771093)) (node (lf 974931) (lf 8117396132835138928654) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 119855693643830) (lf 14026940557) (lf 14026940557)) (node (lf 3825508373) (lf 9298140893534214635566) (lf 3825508373) (lf 3825508373)) (node (lf 104576584825608357357961290) (lf 15234859020) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775325369) (lf 104463537258516) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120409073868947) (lf 125353386082382) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416589985) (lf 1144052852273938486) (lf 12416589985) (lf 12416589985)) (node (lf 12986944728738600517664) (lf 1130525563401519142) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277079) (lf 720660606801412122) (lf 3277079) (lf 3277079))) (node (node (lf 1026913085091496068) (lf 1144052852743716988) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535523106831) (lf 139652204838996) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056429) (lf 8191029985643268849676) (lf 2056429) (lf 2056429)) (node (lf 3473751) (lf 8117396144929766834212) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 882796790993616934) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 102266124582956) (lf 3825541157) (lf 3825541157)) (node (lf 16107839632) (lf 16912449632) (lf 16107839632) (lf 16107839632)) (node (lf 16175177957) (lf 8191345237617185357836) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812062219) (lf 94566926254124) (lf 118760007204926) (lf 1812062219)) (node (lf 105015105872015) (lf 7822257252446690033710) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110881991) (lf 8855419057754612645974) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056518695862450) (lf 120955809267726) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10182981044251920580612) (lf 102263507648570) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8120639543) (lf 1026922976333217846) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057749) (lf 1022438071625023508) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020088513050138345532) (lf 6789122477532624715798) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 4228128795) (lf 1144030862511161428) (lf 4228128795) (lf 4228128795)) (node (lf 97926681115941660810297348) (lf 954865382027067450) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074083391570215076) (lf 124807320944700) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244337) (lf 118757591285786) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3441009) (lf 990888681219260464) (lf 1089541)) (node (lf 3020251147) (lf 125355869110316) (lf 3020251147) (lf 3020251147)) (node (lf 14430134467) (lf 139654889193596) (lf 14430134467) (lf 14430134467)) (node (lf 8523735087) (lf 7674521152677973508110) (lf 8523735087) (lf 8523735087))) (node (node (lf 1206988890464952324) (lf 95666437734446) (lf 118761215164496) (lf 1206988890464952324)) (node (lf 11216124826914660876304) (lf 131953073193006) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798001593970114710) (lf 1144034160576036954) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549845) (lf 7969714097152671875092) (lf 16980549845) (lf 16980549845))) (node (node (lf 1677910037) (lf 14630821978) (lf 1677910037) (lf 1677910037)) (node (lf 1126004372998078634) (lf 125351037091894) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8523620447) (lf 1022438072027676698) (lf 8523620447) (lf 8523620447)) (node (lf 1148555360443678910) (lf 7010555464011580047382) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6375858199) (lf 126452763508832) (lf 6375858199) (lf 6375858199)) (node (lf 963880284776317062) (lf 1080966172667281466) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16711999657) (lf 1022435875957178438) (lf 16711999657) (lf 16711999657)) (node (lf 3359035) (lf 7674701306558673305632) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3506553) (lf 8191210153817619808312) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 9371900847131911159852) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726248130400632852) (lf 1144034160575987790) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194289) (lf 7010483402019495477262) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214731789) (lf 1135002772669693998) (lf 2214731789) (lf 2214731789)) (node (lf 483379) (lf 8855392014166615818286) (lf 483379) (lf 483379)) (node (lf 136903762026697) (lf 1144052852273938528) (lf 136903762026697) (lf 136903762026697)) (node (lf 16712130775) (lf 828743699323617300) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563877013) (lf 16912449543) (lf 14563877013) (lf 14563877013)) (node (lf 4228309039) (lf 1117012562409111606) (lf 4228309039) (lf 4228309039)) (node (lf 17047478486) (lf 1022418281489170468) (lf 17047478486) (lf 17047478486)) (node (lf 3195149) (lf 8191237156723686408214) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 1117019160485757030) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 16107044942) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 16846127196) (lf 893003) (lf 893003)) (node (lf 3440975) (lf 122056528871456) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1187973) (lf 3539327) (lf 999906875724562492) (lf 1187973)) (node (lf 34637904994319) (lf 9298194935630231552044) (lf 34637904994319) (lf 34637904994319)) (node (lf 9003002018649834406084) (lf 981901273442500692) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 679987) (lf 990869989521588238) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252850316) (lf 125353251864630) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363716797751540088852) (lf 1135002771931267118) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 104576584825607806998102042) (lf 1022405085873045518) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16711884985) (lf 8191291198819703324692) (lf 16711884985) (lf 16711884985))) (node (node (lf 10805797005) (lf 136348368306254) (lf 10805797005) (lf 10805797005)) (node (lf 12752126112) (lf 119859250413626) (lf 12752126112) (lf 12752126112)) (node (lf 827491) (lf 1022424879364341808) (lf 827491) (lf 827491)) (node (lf 3211553) (lf 8117288053041151606810) (lf 3211553) (lf 3211553))) (node (node (lf 30239724216359) (lf 95669054717996) (lf 30239724216359) (lf 30239724216359)) (node (lf 52232104501263) (lf 126458199326806) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056431) (lf 7231862344203410636812) (lf 2056431) (lf 2056431)) (node (lf 3277145) (lf 972867685371576356) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 8117423167627042734118) (lf 1597573)) (node (lf 12416524455) (lf 8043618180232095678508) (lf 12416524455) (lf 12416524455)) (node (lf 5839167571) (lf 136354743648356) (lf 5839167571) (lf 5839167571)) (node (lf 15906676909) (lf 7231790287708884205582) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476770955) (lf 1116987274514333740) (lf 108864805060676) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 8412553062806469427246) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976631495) (lf 1080981565830070358) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 6124994653782087483412) (lf 8121131093) (lf 8121131093))) (node (node (lf 1237015) (lf 1116994971095728186) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 639030) (lf 16711622825) (lf 16711622825)) (node (lf 16980353237) (lf 1022405086409916438) (lf 16980353237) (lf 16980353237)) (node (lf 139105000128732) (lf 7969714098252183502870) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 6375612439) (lf 1080981567239487574) (lf 6375612439) (lf 6375612439)) (node (lf 954873085387358340) (lf 9298113878533520130106) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108203214782563297027211302) (lf 811068) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391797) (lf 6789140497428692369440) (lf 3391797) (lf 3391797)))) (node (node (node (lf 565253) (lf 3359091) (lf 107763951239216) (lf 565253)) (node (lf 12550774955) (lf 138550008840236) (lf 12550774955) (lf 12550774955)) (node (lf 1744981) (lf 1135023662652096590) (lf 1744981) (lf 1744981)) (node (lf 16175194287) (lf 82472901722126) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 963865986829303854) (lf 8191345279398627213400) (lf 1171471)) (node (lf 11879702697) (lf 954858784151945262) (lf 11879702697) (lf 11879702697)) (node (lf 66526963769431) (lf 9298239996915272777818) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523817079) (lf 7010501419716539875348) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797333) (lf 15301910628) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 139646433083446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451407) (lf 1022408385615937568) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162371) (lf 8191183113528157863958) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613441822734) (lf 138547391594592) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1646665) (lf 9298185936127558189114) (lf 1646665) (lf 1646665)) (node (lf 16711983305) (lf 1022435876628267088) (lf 16711983305) (lf 16711983305)) (node (lf 3506491) (lf 104464342564896) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598023) (lf 3391869) (lf 108863999754296) (lf 598023)) (node (lf 130304007577765) (lf 9298122878036193493036) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530389) (lf 139646433230926) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507057660081) (lf 8191075022739054264334) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5436088337) (lf 102263641554998) (lf 5436088337) (lf 5436088337)) (node (lf 102266595197074) (lf 8043744282121173909550) (lf 102266595197074) (lf 102266595197074)) (node (lf 1117012018962530456) (lf 9372081032898448162936) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 2039929) (lf 7969822183543728963604) (lf 2039929) (lf 2039929))) (node (node (lf 7969822190145161576596) (lf 116557158711374) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819325103) (lf 126450683084854) (lf 12819325103) (lf 12819325103)) (node (lf 53332690018385) (lf 1022431475628900388) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162383) (lf 7969930271034297679894) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 1144040758250029158) (lf 1351717) (lf 1351717)) (node (lf 1777865) (lf 117661971955796) (lf 1777865) (lf 1777865)) (node (lf 909387) (lf 7674485122781442850828) (lf 909387) (lf 909387)) (node (lf 3244369) (lf 8191102056431446442020) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253521) (lf 783720902222528556) (lf 999913472794427452) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 11677384750) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002017000365523092) (lf 1080980466318442580) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007267) (lf 7969849201842958352398) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 131950455947318) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 8855473078959908634670) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510733439131) (lf 1022438071222370318) (lf 121510733439131) (lf 121510733439131)) (node (lf 1040507) (lf 8191345242015231868948) (lf 1040507) (lf 1040507))) (node (node (lf 14832328845) (lf 963886877416013908) (lf 14832328845) (lf 14832328845)) (node (lf 4765294659) (lf 131953878499386) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 1130525564072607792) (lf 1859779) (lf 1859779)) (node (lf 3162407) (lf 91269800181786) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120685952419553286) (lf 8855220876281263800364) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100949364644899552838074382) (lf 139652339056726) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859755) (lf 747674507984289804) (lf 1859755) (lf 1859755)) (node (lf 3440987) (lf 7231979450987862016036) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597575) (lf 3539303) (lf 108862791794726) (lf 1597575)) (node (lf 1384613) (lf 9150422824656682041388) (lf 1384613) (lf 1384613)) (node (lf 5839151123) (lf 136354877866086) (lf 5839151123) (lf 5839151123)) (node (lf 7584211047) (lf 5682272792713718054926) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 1144008872278605868) (lf 8191291226307494019142) (lf 13624270987)) (node (lf 1450033) (lf 9371783754641110941742) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 9298239994716249522262) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024117) (lf 7674521155976508391444) (lf 1024117) (lf 1024117))) (node (node (lf 84023517546404981246148614) (lf 1089614) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638710399003) (lf 786486) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690034767) (lf 972859989528608790) (lf 53332690034767) (lf 53332690034767)) (node (lf 14093884496544902529118) (lf 6125057705276382412822) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812127759) (lf 119855693693018) (lf 1812127759) (lf 1812127759)) (node (lf 1026937276696404100) (lf 9150548933142830039098) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15503777959) (lf 972881979761164350) (lf 15503777959) (lf 15503777959)) (node (lf 3359031) (lf 828750296393383968) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1613957) (lf 3506547) (lf 8191345257408394657840) (lf 1613957)) (node (lf 12550758563) (lf 1135001672419491884) (lf 12550758563) (lf 12550758563)) (node (lf 51132995624981) (lf 1080981565829988430) (lf 51132995624981) (lf 51132995624981)) (node (lf 1144046262788341934) (lf 7674539167076483022862) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 79174434898054) (lf 1026916381478387758) (lf 79174434898054) (lf 79174434898054)) (node (lf 11879686313) (lf 1035923578652573742) (lf 11879686313) (lf 11879686313)) (node (lf 103972048106303450790821912) (lf 1135032458745249888) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523800679) (lf 90169885884436) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972959257) (lf 16107217008) (lf 5972959257) (lf 5972959257)) (node (lf 8389107757) (lf 1135023662652096566) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 1022431475360464928) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 999881586957058070) (lf 3547567) (lf 3547567))) (node (node (lf 1297089471455625232) (lf 1117018060839911524) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5436416069) (lf 9298276008120105762874) (lf 5436416069) (lf 5436416069)) (node (lf 1117024664420122824) (lf 16846028880) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3178821) (lf 8117504229121800667168) (lf 3178821) (lf 3178821)))) (node (node (node (lf 335897) (lf 3506557) (lf 8117540271112959230008) (lf 335897)) (node (lf 8707655931444491223180) (lf 9150566939844758159404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510599237829) (lf 1135039055815114830) (lf 121510599237829) (lf 121510599237829)) (node (lf 958563) (lf 91268994875406) (lf 958563) (lf 958563))) (node (node (lf 11879456911) (lf 9060335670) (lf 11879456911) (lf 11879456911)) (node (lf 4094058533) (lf 9298122879135705120814) (lf 4094058533) (lf 4094058533)) (node (lf 1794139) (lf 124803965485068) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466033208) (lf 936830091722719252) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14698111123) (lf 119855827861582) (lf 14698111123) (lf 14698111123)) (node (lf 139650796044462) (lf 1144039658134208566) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332555800609) (lf 1022421580158320678) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326229) (lf 118757322850326) (lf 3326229) (lf 3326229))) (node (node (lf 125905692565667) (lf 1144046255808168048) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698504331) (lf 126458065109076) (lf 14698504331) (lf 14698504331)) (node (lf 614443) (lf 7231790286609372577804) (lf 614443) (lf 614443)) (node (lf 3424597) (lf 828752495416639524) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1646745) (lf 11543085061) (lf 999920069864292412) (lf 1646745)) (node (lf 97318524510351) (lf 981880382318624814) (lf 97318524510351) (lf 97318524510351)) (node (lf 48934106488855) (lf 8855464092651374805076) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 107761669537806) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 139646903238710) (lf 14161191059) (lf 14161191059)) (node (lf 34638307680279) (lf 9298276001523035996206) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224371956933029675162) (lf 1022399588717477908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089211) (lf 6493947550754970746902) (lf 2089211) (lf 2089211))) (node (node (lf 14832279693) (lf 116557158809684) (lf 14832279693) (lf 14832279693)) (node (lf 13624713411) (lf 954865381221711930) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382426148) (lf 16845766704) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522861) (lf 855768595756974106) (lf 3522861) (lf 3522861))) (node (node (lf 1035920284480454790) (lf 11543167020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 53331750412305) (lf 131956025983066) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224444023323630321834) (lf 828739301277106188) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3318163) (lf 114360215797796) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286731) (lf 3490145) (lf 8191183122324250886182) (lf 286731)) (node (lf 3288670247) (lf 1116987273641377836) (lf 3288670247) (lf 3288670247)) (node (lf 16107839688) (lf 15435874400) (lf 16107839688) (lf 16107839688)) (node (lf 8389501029) (lf 104463000387596) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812045835) (lf 94567060324396) (lf 7969930293024530235454) (lf 1812045835)) (node (lf 131404458762415) (lf 1144009971319881774) (lf 131404458762415) (lf 131404458762415)) (node (lf 103367511432038939215052822) (lf 9298276022413756923988) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1859795) (lf 8191327224318187470862) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 102263641718842) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 963872580610506806) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 124804502355988) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020088513050675347548) (lf 8117261029244364079126) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 120957017686156) (lf 1117009264746889300) (lf 120957017686156) (lf 120957017686156)) (node (lf 1613893) (lf 1135009369000886330) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 12348842040) (lf 16443547845) (lf 16443547845)) (node (lf 3506479) (lf 8191210137324945391642) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597587) (lf 3285391) (lf 122056931524646) (lf 1597587)) (node (lf 3154485291) (lf 117659287601196) (lf 3154485291) (lf 3154485291)) (node (lf 14295916739) (lf 139654083887216) (lf 14295916739) (lf 14295916739)) (node (lf 7449927759) (lf 675618013457858574) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652990688889487364) (lf 837765197262700590) (lf 122059079008326) (lf 9887652990688889487364)) (node (lf 62125695672337) (lf 11677728814) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061571222) (lf 1035947767908532314) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114405) (lf 6125039689778361270292) (lf 16712114405) (lf 16712114405))) (node (node (lf 117657945956486) (lf 14228185172) (lf 117657945956486) (lf 117657945956486)) (node (lf 94905178124557991190806554) (lf 17046683702) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510338135) (lf 1022413882771505178) (lf 6510338135) (lf 6510338135)) (node (lf 140204310257855) (lf 8117315072439892623382) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375858203) (lf 1135026961791287386) (lf 6375858203) (lf 6375858203)) (node (lf 98531217821732469624815622) (lf 9298140900131284402234) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175128777) (lf 15235317828) (lf 16175128777) (lf 16175128777)) (node (lf 3211577) (lf 855771894291857440) (lf 3211577) (lf 3211577)))) (node (node (node (lf 581639) (lf 3424633) (lf 936849882932019256) (lf 581639)) (node (lf 26941055082509) (lf 8855392013067104190508) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995510293) (lf 1080983764853276750) (lf 51132995510293) (lf 51132995510293)) (node (lf 13577312605488510795824) (lf 6125039686479826386958) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731791) (lf 1116988374025961518) (lf 2214731791) (lf 2214731791)) (node (lf 8855234388183685070992) (lf 7896161322331974303790) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441764505) (lf 1135039055815114848) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986667575) (lf 8191102047635353419796) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877015) (lf 16644104312) (lf 14563877015) (lf 14563877015)) (node (lf 4228341807) (lf 1135024762163740726) (lf 4228341807) (lf 4228341807)) (node (lf 14967062742) (lf 15235022880) (lf 14967062742) (lf 14967062742)) (node (lf 3260681) (lf 8191210135125922136086) (lf 3260681) (lf 3260681))) (node (node (lf 11208532131) (lf 1144039658738401380) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 786510) (lf 14564270279) (lf 14564270279)) (node (lf 1117024664285675688) (lf 15235481688) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3162439) (lf 118757993938976) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253511) (lf 3441023) (lf 122058139484216) (lf 1253511)) (node (lf 26941189349391) (lf 1144008871808598060) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510330671253) (lf 8855401042256591503444) (lf 121510330671253) (lf 121510330671253)) (node (lf 974899) (lf 8191183109130111352846) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 119855827861558) (lf 11879587985) (lf 11879587985)) (node (lf 4093943829) (lf 9371927869829187059758) (lf 4093943829) (lf 4093943829)) (node (lf 104576584825608357357961242) (lf 16845471756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114393) (lf 107762072190996) (lf 16712114393) (lf 16712114393))) (node (node (lf 120409073868939) (lf 126452763508814) (lf 120409073868939) (lf 120409073868939)) (node (lf 104465954111648) (lf 12482887738) (lf 104465954111648) (lf 104465954111648)) (node (lf 12986944728738600452128) (lf 15235072038) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408159) (lf 7010483408616565243930) (lf 3408159) (lf 3408159))) (node (node (lf 1026915284114751620) (lf 1144052852877934716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 52232238784527) (lf 119861129461846) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941707) (lf 82472767504396) (lf 1941707) (lf 1941707)) (node (lf 3490135) (lf 101166076067876) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 990883183661121574) (lf 1138821)) (node (lf 3825606697) (lf 837764093925867564) (lf 3825606697) (lf 3825606697)) (node (lf 131955422724240) (lf 17046683744) (lf 131955422724240) (lf 131955422724240)) (node (lf 16980517101) (lf 122055186694156) (lf 16980517101) (lf 16980517101))) (node (node (lf 2885804043) (lf 1026915281966759980) (lf 8191345265104976052286) (lf 2885804043)) (node (lf 131404458745999) (lf 7896044228741662457902) (lf 131404458745999) (lf 131404458745999)) (node (lf 122610110881943) (lf 9298140915524447191126) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 122055320911886) (lf 2007157) (lf 2007157))) (node (node (lf 14295408787) (lf 1026922978548154426) (lf 14295408787) (lf 14295408787)) (node (lf 66524279136297) (lf 1116994970222805046) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766869) (lf 15234924564) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852565098911132447113276) (lf 720658407778156566) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6375612443) (lf 981902375437156438) (lf 6375612443) (lf 6375612443)) (node (lf 11953940565910847266820) (lf 8412670162993851039802) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1892455) (lf 124808529051708) (lf 1892455) (lf 1892455)) (node (lf 3260721) (lf 8191345245313766752282) (lf 3260721) (lf 3260721)))) (node (node (node (lf 106501) (lf 3457393) (lf 999895880608219184) (lf 106501)) (node (lf 3959808043) (lf 126455380754476) (lf 3959808043) (lf 3959808043)) (node (lf 14430134419) (lf 981901273039798350) (lf 14430134419) (lf 14430134419)) (node (lf 7449731119) (lf 7969669057857863204878) (lf 7449731119) (lf 7449731119))) (node (node (lf 11610988683) (lf 95666571952174) (lf 8191345275000580702288) (lf 11610988683)) (node (lf 11879702701) (lf 136351119769646) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 8855464095949909688410) (lf 1777753) (lf 1777753)) (node (lf 16443547861) (lf 8191075026037589147668) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214797335) (lf 14630838362) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998078618) (lf 131948912164918) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 52232909938767) (lf 1130525562596212762) (lf 52232909938767) (lf 52232909938767)) (node (lf 1148555360443547838) (lf 96767089967126) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6375858191) (lf 126452897726560) (lf 6375858191) (lf 6375858191)) (node (lf 1035937878814244998) (lf 1135009369001033786) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712081637) (lf 1022438074980466758) (lf 16712081637) (lf 16712081637)) (node (lf 3391803) (lf 7969849211738563002400) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3187075) (lf 104465953177656) (lf 1630343)) (node (lf 97318390292645) (lf 963864884700430380) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400518164) (lf 126450683084878) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507191877809) (lf 7674566188674247294990) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473613) (lf 1144009971790233646) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 9150539919346505515054) (lf 3959873587) (lf 3959873587)) (node (lf 136903762026649) (lf 9371981942711529554020) (lf 136903762026649) (lf 136903762026649)) (node (lf 17114783975) (lf 7010591491709087449108) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416458905) (lf 16912539772) (lf 12416458905) (lf 12416458905)) (node (lf 69823216672815) (lf 1135026961187029046) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690051161) (lf 124805576097828) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244301) (lf 107762206408726) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 1135033558861054054) (lf 12013854883) (lf 12013854883)) (node (lf 1646789) (lf 16643981390) (lf 1646789) (lf 1646789)) (node (lf 892971) (lf 16846143582) (lf 892971) (lf 892971)) (node (lf 3457359) (lf 6789149506826970382372) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253509) (lf 9060139013) (lf 13153894460) (lf 1253509)) (node (lf 25841409253391) (lf 9371981911925203976236) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117540287063797563540) (lf 8412697198885266473044) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111830139851395718072385586) (lf 999877188910546958) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 125353386082358) (lf 1204243) (lf 1204243)) (node (lf 11363716799950563344404) (lf 1144009971320225838) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 122610379350227) (lf 1022413881966198798) (lf 122610379350227) (lf 122610379350227)) (node (lf 1121531563521802424) (lf 114359142055956) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14832378011) (lf 138547391594574) (lf 14832378011) (lf 14832378011)) (node (lf 104465954111648) (lf 12483035194) (lf 104465954111648) (lf 104465954111648)) (node (lf 843875) (lf 1022425978875985968) (lf 843875) (lf 843875)) (node (lf 3244321) (lf 8191075029336124031002) (lf 3244321) (lf 3244321))) (node (node (lf 56628540137507) (lf 7822203208151649861676) (lf 56628540137507) (lf 56628540137507)) (node (lf 100949364644900102929465414) (lf 131955757547606) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958091) (lf 7305649320498383061004) (lf 1958091) (lf 1958091)) (node (lf 3342681) (lf 990882084149493796) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138823) (lf 3424615) (lf 8191210143922015158310) (lf 1138823)) (node (lf 1384615) (lf 837764095133827116) (lf 1384615) (lf 1384615)) (node (lf 6107603027) (lf 138553766936676) (lf 6107603027) (lf 6107603027)) (node (lf 16980484269) (lf 7674512145478718750734) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624254603) (lf 1116987274648551468) (lf 114362363281476) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 8855274920576303972398) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609976631447) (lf 1135024762163822678) (lf 122609976631447) (lf 122609976631447)) (node (lf 991349) (lf 6789077440436839301140) (lf 991349) (lf 991349))) (node (node (lf 5838675991) (lf 1135009369605242938) (lf 5838675991) (lf 5838675991)) (node (lf 16711622809) (lf 14227767350) (lf 16711622809) (lf 16711622809)) (node (lf 138553297944788) (lf 1022407285433204758) (lf 138553297944788) (lf 138553297944788)) (node (lf 139105000063196) (lf 8117288050842128351254) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 4228128783) (lf 1117010364258517078) (lf 4228128783) (lf 4228128783)) (node (lf 1026930679425286276) (lf 963872581281824826) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 1859644) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 90170691190816) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155205) (lf 3391859) (lf 108863462883376) (lf 1155205)) (node (lf 11611234443) (lf 139649520484396) (lf 11611234443) (lf 11611234443)) (node (lf 48933972369477) (lf 1144030862041055310) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114718439) (lf 5903651735997144842254) (lf 17114718439) (lf 17114718439))) (node (node (lf 5301985295) (lf 981880385338818606) (lf 120960775323736) (lf 5301985295)) (node (lf 11879702673) (lf 963865983540903982) (lf 11879702673) (lf 11879702673)) (node (lf 66526963769429) (lf 9298276025712291807322) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147495) (lf 7674584206371291693076) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410069) (lf 15301927012) (lf 3825410069) (lf 3825410069)) (node (lf 4094124077) (lf 116554675683382) (lf 4094124077) (lf 4094124077)) (node (lf 6376087631) (lf 1022413883174158368) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 101165136543766) (lf 3416479) (lf 3416479))) (node (node (lf 1318945) (lf 138547525812320) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 9371972912422530613306) (lf 4899528773) (lf 4899528773)) (node (lf 16711983273) (lf 1022438075651555408) (lf 16711983273) (lf 16711983273)) (node (lf 3522875) (lf 107762877497376) (lf 3522875) (lf 3522875)))) (node (node (node (lf 204817) (lf 3416479) (lf 7969930289725995352120) (lf 204817)) (node (lf 130304007577741) (lf 981879283209945132) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330785989) (lf 1135032458745249870) (lf 121510330785989) (lf 121510330785989)) (node (lf 16174948529) (lf 87970459942926) (lf 16174948529) (lf 16174948529))) (node (node (lf 5436219409) (lf 1089590) (lf 5436219409) (lf 5436219409)) (node (lf 4094107699) (lf 963865984212058158) (lf 4094107699) (lf 4094107699)) (node (lf 9150562459341049888920) (lf 1022395190134030348) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 66528305946681) (lf 8117396136133673811988) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269787) (lf 117656670355534) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 131948912312374) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018337) (lf 15235055652) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178773) (lf 8191291199919214952470) (lf 3178773) (lf 3178773))) (node (node (lf 3020202019) (lf 1135039056419192944) (lf 3020202019) (lf 3020202019)) (node (lf 1663051) (lf 119860995244116) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 78074720927756) (lf 909355) (lf 909355)) (node (lf 3260753) (lf 91270471270436) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384593) (lf 94566925910060) (lf 13959299132) (lf 1384593)) (node (lf 91277957943850287122137102) (lf 95662746550318) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9003002018649834291348) (lf 1135023662652194900) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007251) (lf 8117423154432903200782) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 136348368306230) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930775) (lf 9298194936729743179822) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245066907) (lf 1130525561790906382) (lf 122610245066907) (lf 122610245066907)) (node (lf 1007707) (lf 120956211920916) (lf 1007707) (lf 1007707))) (node (node (lf 10805747853) (lf 981901273039798277) (lf 10805747853) (lf 10805747853)) (node (lf 5570601027) (lf 136351925076026) (lf 5570601027) (lf 5570601027)) (node (lf 1859747) (lf 11811971120) (lf 1859747) (lf 1859747)) (node (lf 3260711) (lf 7010555466210603302938) (lf 3260711) (lf 3260711))) (node (node (lf 127005338427555) (lf 9297942734051098345516) (lf 127005338427555) (lf 127005338427555)) (node (lf 1712209) (lf 14630518874) (lf 1712209) (lf 1712209)) (node (lf 2056395) (lf 91268860657676) (lf 2056395) (lf 2056395)) (node (lf 3473755) (lf 8191210142822503530532) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204363) (lf 3359083) (lf 114360350015526) (lf 1204363)) (node (lf 12416589993) (lf 9297996777246626889772) (lf 12416589993) (lf 12416589993)) (node (lf 6107586627) (lf 138553901154406) (lf 6107586627) (lf 6107586627)) (node (lf 8523751535) (lf 5903633721598635327502) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476885643) (lf 95666437537838) (lf 114362497499206) (lf 11476885643)) (node (lf 26941189365801) (lf 11677581358) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804653068439) (lf 9298276023513268551766) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564565) (lf 7969669061156398088212) (lf 7852564565) (lf 7852564565))) (node (node (lf 118207768879251) (lf 1105998) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558541550665770) (lf 15301640246) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701915) (lf 1022438071759241238) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902529086) (lf 6789140491931134230550) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228079639) (lf 119855827910746) (lf 4228079639) (lf 4228079639)) (node (lf 1630279) (lf 9298122885732774887482) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 1022435875420307518) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408183) (lf 7674674284960909033504) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3539315) (lf 120958090969136) (lf 1105927)) (node (lf 12550758539) (lf 7896161321232462676012) (lf 12550758539) (lf 12550758539)) (node (lf 46734814781461) (lf 1135024762163740750) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 7969687072256372719630) (lf 1974385) (lf 1974385))) (node (node (lf 95667176464518) (lf 1035923580733145134) (lf 95667176464518) (lf 95667176464518)) (node (lf 11879686289) (lf 1080959575597367342) (lf 11879686289) (lf 11879686289)) (node (lf 103972048137830297584074776) (lf 1144039658134208608) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800663) (lf 6789149498030877360148) (lf 8523800663) (lf 8523800663))) (node (node (lf 5973155865) (lf 16107233392) (lf 5973155865) (lf 5973155865)) (node (lf 1564735) (lf 981902372551442486) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 1022435873407041568) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 10066821142) (lf 3383707) (lf 3383707))) (node (node (lf 1319065) (lf 1117018060974129252) (lf 1319065) (lf 1319065)) (node (lf 5973286981) (lf 9372080998813587701818) (lf 5973286981) (lf 5973286981)) (node (lf 1117024664420122792) (lf 990910671921840216) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3195205) (lf 8191291205416773091360) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598057) (lf 3539325) (lf 8191327247407931654200) (lf 598057)) (node (lf 1062946280693907596) (lf 9298140892434703007788) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510599237781) (lf 1135043453861691470) (lf 121510599237781) (lf 121510599237781)) (node (lf 958547) (lf 7010555459613533536270) (lf 958547) (lf 958547))) (node (node (lf 14026940559) (lf 116557158711350) (lf 14026940559) (lf 14026940559)) (node (lf 3422855189) (lf 981880382721572910) (lf 3422855189) (lf 3422855189)) (node (lf 52233044189211) (lf 1022421578413490188) (lf 52233044189211) (lf 52233044189211)) (node (lf 13872496543863466033208) (lf 990873288056471572) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12550627467) (lf 8926265422) (lf 12550627467) (lf 12550627467)) (node (lf 12819308721) (lf 1117019159478976566) (lf 12819308721) (lf 12819308721)) (node (lf 53332555735073) (lf 1130507971215212582) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162391) (lf 8191345243114743496726) (lf 3162391) (lf 3162391))) (node (node (lf 125905692598437) (lf 1135043454465704056) (lf 125905692598437) (lf 125905692598437)) (node (lf 119860392116362) (lf 131955623329876) (lf 119860392116362) (lf 119860392116362)) (node (lf 109412288176133264657432618) (lf 81373255860236) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359063) (lf 7010591500505180471332) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1646761) (lf 11543814188) (lf 14764703804) (lf 1646761)) (node (lf 105015240155303) (lf 95663954509870) (lf 105015240155303) (lf 105015240155303)) (node (lf 47834326425623) (lf 9150611997831264501844) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023635) (lf 108861181181966) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 139647037456438) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 9372080992216517935150) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029609626) (lf 1022405086275698708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056411) (lf 693636810013884438) (lf 2056411) (lf 2056411))) (node (node (lf 87971266199692) (lf 116557293027412) (lf 87971266199692) (lf 87971266199692)) (node (lf 14161584323) (lf 963872580610670650) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 101161714024504) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359023) (lf 999883785980313626) (lf 3359023) (lf 3359023))) (node (node (lf 1035923583082487942) (lf 94563234922540) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62128917192777) (lf 136354072559706) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941613) (lf 8117396131735627300876) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 122056797306916) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p34205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a41b8521d8bf20b041b8817704bd486e058825ea43319ec3398d9b062e1bbc6c4814d05c6344250cc33d1431485e69881891a45268e2a28dce9343268c4d08080a42b24444879200a427439c3cf47478e8e0434413875aa42313048a6c061229a1fb2907c74510821f52906c5f90bda44dc04080490535271e4e289c70101482e20b850709c9482643491ef23ad481e0a98080a40b0ae41b752038a6a30fa900c2c5058602028ffc635052d11de865869b0b9a1c1a237c46f0cee11da8fec6f7059e056487984e70f6f1edc3dd87faa3f71bf436786370e5947e637c8345235943fe87f87f0a3b31b1c8ec50e18df61ab487051cfa39e1cb23f1c8490fc516fe21285be8fa320243e851f78f761eda8fac2af052547ce1578296a3e31e8c8f7c8311031459637c834522c947b637c82cf06860c7a38fc8610f5a1bd438f8667063d47ae8828852a3d3191414e8292a3cf106428d84e4a3cb1be40ac852109d1478e42b8800a3c3058c19851df82c6434a8b5c56f22d5477635e86250e39476e2f986870a01476608d8304a3af0e8c2c8518b900e462a8eac0dd01791c4e3078712a3230f3c04050fb83e209e2199c701217e0ccc86082d105a6464238ac7010e2a1c5c33c90faa3a7453403050bf8e0217ec11e823f217d1ea642087a8a3a3106424151bd8c3e46f28e7c6810659473630f871ca39718d432c48239046177a8e4c6330e55471e368872aa31f1c0434582d105a6463c28151c58e0213f434583348e6f1cdc42a473f8e7e214c38443318e0208ec1aa8330a38708ec2fe51bd8dee201c8de918aa347468c3f151c18cf21a2c23851bf8e0208ec1ad863b065a1a0439951bd8fe21c7439f865b10a61c1a8ddc8630fe1462e37b84e909ce17548c551b98c5a443a391c6f50e4546de35685150e2946d631587228e331c0438c51b38c661cc28d8c0b71cf146be08d8f46a35b1b0439048078de62184432873f0e6e214c3f991ac8e771cec40351ad89d2139c2e6865f0e0d46ae07f8128a353187c88751a78e020cc28cdc4b109051356183829d06cd1346305919b0e3912ae268807d09a9109e213842900551296255867f0949469631686f50d820d3c38f51a39092219a8d0c6f50e0e467e39c919d8dea1af4312871e8b2b15bc2ca519b8e721c328ccc5730aee07ea8cbc73f103e177a3fcc73b0ff146563808332a1ef14d437a91950e0e214c39f87f110c243da8cac53507b218ac37a865b0cbe1c7420684e4a327215c3f9519187ba463e1ed802a881b10343f9518da2e6219a8c5c6650e3946262ba85770055461e1fd9088a30b1afc29d871ca30719148c0c85510ae20aa8bfd0c5105145f63bf8863105145ee30f91798dea1c7a8bbc1cf04011ebe2b8861522711e2615186488e73456443043eb8ade1ebc3d987370e721e0440a882304f216541f585de8e7b1cf43c451758b261e0c8b9c849102d45c61178272a2df17c42f0825aa2db17c42f6832c904320842ef516b874616528b4c81910621f928b3c72522aa09ca8b2c2cf063d099e2e785dd0c92099c1f85163845e0b3c1935161828e04828afc41509011c7637a871ca2bb037c05f515b8fe245664318852a2af20c43c251558f0a20c44344123818202fc00f80750245454e0fc863903f9454607b8112a29f01340fc86392249453641387468b330dec1d74283809a166414181faa29700ec10881c703c94526026821304fe07e28a3c42b09f9451607e80fb0d19450e340868b0945450601c814b010144fe2ce83c9226144f60e381e2a277013c1c083aca2731c0411a85fca26301348985137809a0854040513589f217f2899c8510f1544c60fe8029076144be1e2840ea25b013c1e48080a2570d7c7cd51298ae61bf4367868ca24f0d841b29032a24301348905125842201340e381fca24709fc88f512183fa004c040511f809a084c0ff47c7909e1f1a88ec6fd0d92445a88dc327036a1ebc42b8766a2331bcc3d687b50e7e1cec42987f909ce13a432f85cd0e1d445e31d83590e5906ce1a380b70365445611a826102ea0cca889c6fb0c261aac3895111862a0c5c040510f8dea1b041a88724a21b0f4c040510ba2161c3c429873f0f5a20d418f85db0cdd442e2e585cf0cde0c7c884c83910921ec2883c07509a5441643187aca2071bd416786c1064e43a438f5101a1e2158a87fc8630ffd103639b8864880f101c03c840ca17b42f428150d38e02434a87ec61704bd43762b686a10c12437287dc5e9065943e625885628e330cbc19886790bd21c6287bc6f50c560f6438e866509c943d635286fb0a261c52879c159064d43c686287fea1df1a94876c6fb0e2943ae34e860b067a1c22872c6f521d5436e37a90e50e7e214c86d87af0e6e2194875c7210e46196c2e48708a1b70c8433090daa1d32194873c8570f5d439637a87ad10c20c843338720a1c70b3418f50e18a2a1c6286fc6fb0e2543760ec857ea1b70c8c2e78708a1b31c0419650d7879e171286ac6f50fe21fcc39f873710a6219438385c90e39434e11a8330a1a3056411784e70cda0c9a410c8571041433e1678324a19b0b440fe50cb8dee105c28584e4a1930dec1e186a70d520e62863c6f702b20c8a862c86310c1430e3568718a18314043458332a17f140485ec431086600aa2dfc50f09f516f62de807f0b7d) (ReplayFast.packedGroup 6 0x36a62f886589b4b455c3d94ca39092104c6514d85a21219ba13bc6290d8a07c48ba82768eff218c3bf4d4583b2353a40bcd4500c11fc60308d4501591f36319872c8de3218c3d6831e8bf3109428884748bdb1fc443187ff0ac5134640b88490f9904ae0958037007617e42f6865704ba169437f86fd0de21c042684911898a128a339c831102113464a889391202252c43f892d0d7a189419d89310a1213422f6c12b007200f42d289110dfe1bf437886850bda1c04339865912960b0415c8d85124611d428289511272240443f892d12621af4312833909a3147c2684d858d321bfc37e86f10e02254449c890110fe24b445486bd0676142c20b834922160b3c46b49198c4a16423a2c8410e8a0182473d20f00c119ee407884910b115160a2808082572444095854511ce17b432c85b90dfe1bf433d8673058a480488889190ddd29ae53584be9aeb486453686ee8ebf213c3af4a6d829e482a473c6070092013c47386ed14da36146ba483790ae20dc3374d859b7a36cc1f28cfa9aeb1a14025804f0cf612a44ac8dc908fa36ca536c04b1a45239e02586ff0dfa239c6918a6d05f23622536c04d1ad1239e47388dd11fe23ac28490f68a8b04ac2dc8a6d0cf619cc2a286ef0cae35d488847478e8e01826bacdc91afa1a1433d85f90bda012c024804d009e348c67d8d69052a36cc254826b08fa22d26b2cd2f021a357e3f4875990a21d62536c5b9122204ac2a286570b4a1b5403280c301ca03a406f8a6c8e9b1d3489982ac9ab30ce450b4d5186722882697c3bf098129b634c86070af215b43788d7d1b9235246738cfb027a00bc042804114da34bc383885b106220442be857b0416091c1df8061014e351690187429a5f10d46e4813d0d0a19cc282855d08da16646d983bb09821fae3f5884118731dbc0de4a6d8dfe0e7428b8da91b9a11042ae8bd88a8b1bfc53680e90a8a131428b8d451b9e37346a48d2f18722fda6a2c6ff0dfa152a690c5091871151637f86fd0a8929b637686570b7629b267bc2f91141324628489329873142c5ec4a6d94da17b402485f9009a0a540258d891afa348c67d8d6905f209ac4504a6d8dfe1bf40408919899615162a28dcf0dfa246450cca190a36147428f8c409433286462a852f1931286629885351875246637f86fd123232b44d1cc430a76322a48cc6ff0dfa0aec44dcc910a46313215dc5250a5230e2095c5a50b7624442dc85ed0576196444d812a8fe73004606850717c504ae33d86730dde17b42fc86fd0dfe253c4d186850e021fcc095829503fa00a40108025075e05a42a5916114d904ae132867b0ce61bbc37f86fd0c7e1b5406f828d010204ac2658151028e152450c8d851aea34846a28d65041e034c17c82ab06261ea43c647f38cf619cc37786f10dfa1bfc48c894f0fe6457467b4d2f8aa637323f9c56d15fe2b945768af70a3e189435e872510d22194418885710321fcc6978ad1098a2b748eb8ac29a5f141c20b84e507b22b0a67bc94f03fe35a467d826b1af929b653684ad143129b637f86fd0a9633dc690819d1a5d268e33d86730dde369448cc33f1232268c040815106dd268e19f80e906dd226e2f682bb0cb216e444d8919067e17e42f689a3052e037c88849a38dfa1c044d18a6d177e0d3c54d4a6d868a0d0457f49a38dfa1c045888d5f16c9246637e870113ce24641a288fa91371bb415d85a50b7624442bc85b90bf2226c4d191110036079412d49a38bda19642fc80e504bd226e2bc81e913461c0448c8d511135268e2bc81e90ada1bf437886850cf6268c1d99225244604546ac8a6d133229c2912c6ff0dfa356452f8a710a6a28f24d1c6850cf6268c08a92230a32128c50c5223860e1bf437887011ab2488a6a8c33703b235426acc1d91ab1488e50f8a6d141229c436082cf0c4a1c941818867243b21243d049a38dfe1bf4342867b1345483628b8186a4131a848b3c849194720e433749a3895228644d1479590ae1e52631c8410fd51d56427875494d71fac420876e94331bfc37e91671976318c2978ca2857724442dc867b0ce629ac37783170575266635e86250952129c28c839f0e4a46342c842bb8b76169433d86730dde48742b686ff0de21a1450c82bb241a0204896833f0096274425486250d7a459c90489989433169433d86730dde4874380835f2402447c48c89d1119a23ec1a48a18a44347bc3d9521d8dfa279c18b9200a2d31b0c24091690b2129ae53586fd18594826392920912e1480e428874ca2cf459c2989202a2cf323c29d8c4a94d71bfc5358cab135248742948c4a94d716942dc8a6b198648842658c970a621af43128701175e0a7437882c105722994576822b0692459c0f88b58a44326dc9004a6b8b4a1c0428f86f1122215b4535921d8b72373c37f86fd0a8a132c900521982a2482e07380809abf0d245424a6b8a3e24644e886250d7a23ec4b8834507b21c9443488651062215c40c87f323ae2664262920b131528660f88d5e922316bc2dc8a6b2432286490e87011b360b144884a1994d617e42f687010cb2305c6cd891101ca097c19c8a18922324448888339121d244619c8910a43f03a40404a6ba43216ec2dc8a6aa43b27044e19200a42b06dc1b84a6b9b12366c90a833706720b8c535921d1a2148562f687011222243c90a80810cb2)) (q (ReplayFast.packedGroup 6 0x218241cc6f310710cb601d832ca1ef184488450cf8dfe476a866c04d2331432601e90c8a0170cec0ac9119218d1cd612482451be5003639a800c9faf369413c409d8176026c04e85fc9d873dd47cc818b1cb93afe2fa823f047a1a34753c42d085e00aa74acfab20ee158483d4e138bea384a6b2c139006a3592709c5f3014646226dec027003e0f7a65dc1870302024c05949c58c4a164a4d6c0df116126ae11880df01ca0a54892825c917f0e041d748b1813a02f2448c049009a0a52430c6f70df22e9a42ac62d0a8202dc887915504f1093630481d9049920e637b86f519750e0e1c1804f0949207e2bb85f503ca097240cc6a9099e1bba3d0ce7b04d640623ccc7a10f31204636684a70cee1bba407c6cd0d52131437747ad8c5a189457b43838d9a12942538383075d1e86294851f18951e66629853519551cfe37486e702a91bc621786f08e3f0f1c1e683848e13051c0a286ee8de3132c25443e98d521094346432d80d2006c0f242ef9eda3c5c0ce8e5280c704ac038806312960bbc2d2832d135a0fa2270c6f30e7d0fa6095807100c60bbc2d2832d223a252c2d787090c160fa448788ed13722714115869d068a1c7a1f4c06d00e201bc2d280732242018c15c8635065a44743d08293044a17ec1f487990d3215b430586f303b20b34378857d24660d14407886311e221243d688350d7a2164192866f0e1e055c27084130a0a140447247998d3215b430586f311fa274c16586c503b215f4919880f10c621243d6883510b2433c337870f02ae138420985050a0226aa1f4c6990ada182c37989131236234c0ec86bd0c4a0b2c2be9233120a204443188311026207c43087991232164c2ef82e907d20bd439247a18d32182c2d2911d0de60cfc37886990ada182c489891b11a60764312857d120a202c2a0886310c2443a38fc6250e3d1bc611581d9059a1bc49194709825601c403182ef0b4a0cb4884894b0b5e224444786070d3a447444e887b0de61c241a5919e865b0ae431a823b06aa0a4c866832c8f2721dc439834110f515fe2b786290d8a3a521f5c89110ee21cc43d856f0c521b140f8822f1b790bbe09582ef246a252c2bf89ad0b5e1a741f5860b0f2622f448789c5044e0d2440c47938256252c2bf89ad05de0fac0ec92350f422294467834b0f251e8609592350f420d1c1a9891a8f4300ec3cdc1d91ff10fae01b803b07d63a9a3c2d1e310a90fae2bf8785068e384a177c12b129615fc4d687a10b4a0cfc37985af0f36182c17788bd121e26e411390e303e21b1431483eb12c50bbe4a5812b0afe26b43d0879b0c160b2c34e85a5067e1bcc01c803d0ada076475f88a5117e08ac18f86c50f5a1ec4431884910a60bbc41c870f116219bc28286a9082611d275fc12b129615fc4d687a10f360764009860b0d3a018c03881f9067e1bcc75f90e30f5a218c9194ebf83b2169401d90f712253a9e89988729d2b07c42c94e13806e00ec899887a935b00dc01d913306720cf443d47a18afe1e843cd48198c5a1c7e379871e8f43182c19f86f30b5e1a7446988ed113e438c2b681d90f5a218c918479b867e1e162bf8037007644cc34e86f30b5e21cc43d888f21c6181c39f477d8cee122c377457f80c601c400981f90b4a00ec01b92370b5e1e1491a877d0afe0cf401c803b10e62274448834f03e23f4c1738ec28aff018c038801303f220644d6806300e2004c0fc857f117a1e844dc457f8c160764165869d0d82018c038801303f200ec3c9834f0afe0ba417a8fd68aff15b43798039007a1e643cd88310f76204442f883f0afe1c3c3378505082610ec45886a908e926b601d88cf138a48e44e9481990e6227444887a1869e07c4805477d807600dc91b88ed113e21dc30381d9044e0cf43be824d113e018c038801303f200ec3c982691fad1df6379877d0f76217c875479380763fe23c2c06300e2004c03781f90b4a00ec01b92370b5e004409092410f0a0cf4007806d00c602ec01c803b10e622440f88fd705c20b9c75f8e131d2a0d840c88ea68f0b16bc01d8037246e16941ab923d067e1bcc3c988bd111e26e411382cb03e243ac31686c110b6216442988311092218c3c287a110c209e491f83048f2716bc038801300c600ec01b923703f216941ab923d10321b0419f803b03b23f443c988bf0c5a1a6430386f32466218c43087250a5a26b23c9c6c1067e18940f886990c0e1bcc919886310c21c9429688b885df1a64303856d0de6202c3c988530afe0bbc223870e90331a6430386c10b4a1bcc43988910c5a07c4384856d10b620c440c8592a48b1a6430392438de61c22920c03b006e48dc031800f00da02ec476889f10ee0cf40ec88db016e396291fc1ab0e4948f60318071002607e401d88cf138a23f444e89d324770cf491cc1d903e23f4291bc2c1046a097291ac6c90f9948ce2b69231901615f2917cfdd1e420be47e8522d8f321dee418877aa4573fcc914cee105ca412a913c3d921951c2e379870aa1c708bc8715225853a09ca911c1d91fe5456620c853109cd1c7e38491590e3d1f3e41887cea41f14c438e520b89e605a239fc73f0f5935962228d64a2eb0b54346515d8df208bc1a0831ea2670b04131510b85d220444188798a21300dc01d82b30462097287bc1f11fad1de640788490ef136f62c99221063d) (ReplayFast.packedGroup 6 0x1632972c07509b54b8e30b8710a5c311d40a883cd09b14b7e11a90d8a5bb1f143ee9167089a0b6c36e48e791ce100a96dc6b50d22435296cc8650e6e1c1a96bc6070d321c1a96ac09b01814b4e11e92d1847e109a967c417257d4b360a78080a5970dfc1ca52c98d9e18dc39552c786aa498a86ad0d509ca17342ea87070e721c72962c6a322cd4afe34d850b08ee43542728865257d4b0e8d18482900320043ff8737218a1c1c2e4871ca583431427292bf8baa1c7295ec7f909cd4aee11a816323294ae605b8e7aa56f109423652b58e72490a959c1cb03c14ac60b18332a55f0b3419c92a8a55b0dec1d652ab8312120a954d24323d60c82953c7e710694a9631b86cf0b3e085c2e352a3884611b2950c1891e914a7e09084a8a53b0d648fd529b9f823ee41f28e56a5330f7c2fe5297842e07e294ac85d0e0d4a4e0e781f8a523464c272528f87121ee4030528d8c261aac388528b92321b64944c7df10854a1e7e38fb908fa3c6a942c7370fc149f636684c900fe01f403c86a9084644b41e7927ca507110438742dd85ba15f2287c6ad0a1e43b2940c099017549fe35484cd0ddd49f623984a924f703dc09052798e6e211293bc0ff24eb051409043838d9a0e0c0a2812122d2009c1d7527384461702938c235232949be3488509096e11dc42286dca4db0f6420c88151036464c3e887e709da0fd40ce8488a4d70a5c14c823903f949a60ec87928f23026406047498e921e4415552679e9211f48465265a2b61c3a931c23b21b149860c9856488ef464c39b8476a4bf047492ec75f0e814566366807b0996456437751b7813246da92dc0990179496631d92578d921caa92ac2b7056a0202929c61321c1494621284faa49f0d64926c63b0e61490635586132481492e0ac8f8ca4930b341935247a1fe1592920c5130e2148fe3689108a47b037c05f52378f9e1fda91ac4b5217148ce25b85070ac5159e0c58566a463123426c50f98a1a43e290ace57032638d28fec21903d1479e11085c0a3c7105c8edc3d909c9475e15f82bd010147560138120a39f03fc09051c98d2a12dc36c51ad8e921e441565169894a128c2178120a2c748542b251598d4e1702899c4b50db144ae1178326a23708842e244818fc6120288ac0dd017d440e1138822a1e700343a050e389661b623c9c6a124650fae3c983ea93331bd44cc47f1805e1fc2133c62f04cd43463809114a1831be488d500b868e43424d5c22b20150276024809c85630ac44d5481f8ae2207a85ec56f22d129b61a191fc88ef1bcc23b49c58dfe42f242ac34d10a909de2b7827692331b0c8eb48638dfa473a42bc7012181214637c90f2909f0d1488146f18ade271208fc11f0de11df633f877c87d31bfc1f448498df2438a423c56f123121063089132907f184491b483d843e29b241dc6f522b120c637b91e68247012c091482f8682458a413c6f52359204e1e88408901b0d8489543238df20c8a2bdc56d0af516462b7859083b700cc0ed438b806a0e2a1c4c03507110e3601a838c815700bc05540a7805e029a054c02f015102b601780ac823b010c08e40b9808202e20f9c04503e50e3e01a838e83eb01140fa410d806204321d3c047074d0e9602383a48e431bd439045938ade164a404c85710191d2e431874a8fbf218c40947d790c61f7a3cec8630f391f0e41387c28eef209c3bb4773904e1dca3a8c8270ea11e3e413878e8f93209c3eb47c190821f023b1c8410ec51eee42087c88f4b1eec3d2476b8f761daa3f3c8090fcd1da64048768904720c441147fd906220ba3eec849108d1e5e42487968f8b21243ee47b98f721f123f7c7b90fdd1f663dc87d88f971ee43e547918ffa1e423dfc8510f7d0036427800c8eeb213c3ba466f907e19ba41ac83d0cdd209641d866e8e9720d433745df904a177a030c74b00c11d263a480608e871d0c03047418e8201828dac6f523690c7e37c831e864f1be419343218df20c82192c6f906491c1e37987068e1f1bcc387470d8de61c32392c6f50e4913a637b84e889db1bdc27644e58dee1392273c6f709cd13ae37b84ea8afb15b42be48bf809e22fa458c04911611c7e2ba871ea2c3012c8b051c78dfa48d23e6c6fd0f9946de02491d482571bec09551b38dfa46ca389c6fb0e2546ae37e91c8a33f1bf48e35177809a45da141c2130505453e108914ea2a701348a950c38df6430a8ccc6fb236d454601c91508b33013c2cc5185809646aa8a3c62b230944fe37f9146a27b084489e5117842e44fa884c6fd222d07e602681f883f701340fd41fd809a07f2100c04d04010ec602783b0875f013c1d743ad809e0eb21d9c04f07651cbe37e872e8e5b1bf439647318dfa1cc2395c6fd0e551cce37e873283ff01340ff41e38076078a27fc6ff09fd13f637f84fc866b1c0419a45038dfe140a27dc6ff09f5140637f85008b7f1bfc2df41d38aee074a1c2c5750709030602480c08b3f15cc2cf412580960492094c04b0251049e0258126817f012405f40bb809202ea05ec049017902ce01b80b2822700e40894121809604820f0c03b03c107a601d81e883cb00ec0f241e78076079a1cbc03d072d0e5601e8394873700f41cd4399807a0e621cec03d07390cbe380832ea1d71bcc875458d8ae2163238bc6fb0e2d1c4637d8710935b01244d648618de6))) (q (q (ReplayFast.packedGroup 6 0x505c2be478b819e0aa405392030f1550dea0b86d8a86b45e42eb831e88731e5c3ee916705d610e436e54338db650c63ee882ca85f18cc8cf542da5960e541bd84a2a85708740f45429879e0e723a5c2cb0e95509e1e78396a84b198432d865f0d1e48743f1830309060c1c25786eea8470e8c85e542184560c7aa0fc1c703f1507630f86b5281a45e2968c68b28064b448ca541ba82a21a2404c80910554e9e9d38866a833108c26c541790122112a0ac7fd0c89504e862871ca8231a7419c9242a81f43c438e540da2fe190aa05c50d25271a6c38347a58afe07c440e87a50609292e2d692930b3d290e521940b14821424525540b8a0e143452f54098b76018c0404a439486295c2858a648dc31b9c370868ca80f0494a02c10302021a329a0c5c12682171aa01c2d1047a4652a00c3b706ea04349f28388a7ff051410a8318a7fb165c1d7405d80be017402c87eb09754fee30685c2a7f311149fbc37507114fd631b8732a7e7158485c47b987121d4e3dc8752a7e317149f7c07b09b14fb60758410a7d701d426c53e981ca103a9f3d3e50219294e1e483b2949319c433f8470947f292425b84b5147d292652484b114a54f963dc875ca7c7054426c4ab7956e146c2918ab8956f2b5428e8ab6a7c31bb42e251838c06460a9efc11b273e3d729eec5e70bf6096a9edc22307aa1bb42e353d9827203c423e811c88c3114c230868ca7af47bc41253d58b060e5a9d6c0d927594f4e12181e0a7a3162c1cb53cf820a1a329e6c0f102194f2e0e581e4a79316240f253c78b16171a9e2c6ed06314f0e3a780a6a7834e3c08653bf81e604329dec49d07594eee3ac810c8173021405c53b9a40602a29dbc09101b202f29dac6630cd64ece8bc90e9063d4ec610c81e4a307460c38353298a12147c9945191807a46429d7c58b07394eb604880b2a75714342858ca6a75310ac25353a78fba1b6a9ccc6dd26a31d2c42146678cce0c7a99fc5c90e0d4c76305869b2485466e93c870a993b3a9c25348478d7a46748c6884690c308bc13a48558fba219a1bcc25303c507b60f68c08855b1b049a841eda73213cc59083310a22144c28288610dea0d4436081ed055a1a749a887210b9621945ef8bef0596105441b42ad8d82320c57c8c9d26e6046c43387e3233507b69cc84f31642218436083510dea0cc4289850508f24cfc434886522ae1f3c39b82cb184a1a7498e870724fa2f3431685cf0b96173405b8855263e20dc1fa83f103e207b406b82ad06f20ee41d387bb0f1921864308c26a74b07c442a53a38cf246529d0c39f07e54e7e0a18126a73b41ac1b0904a9cb3076472c539b81b602fa9ccc8610a954e5e0ce8e4c90c34dac43084f3272b0d5c9c85393882a4cea9c8c32f234e1a042f8872ca71f1d443ad538d8d6a1c8297bc35b25ed4e2e07f81248ccb19942ea84e4a7130b2c1815387844e4c7a9c2c7230e42172432d8706a707046c1815381845e431a9bfc6b526a14dc63fd87f923ee21ac9b8537d8c2e437a9bdc1d90d4215f29bcc351104d4dde1659166a6eb1774193537386a61c829b8c34b0e461c842eb8667064d4db61a9936ca6df0ce4424536d8c5a1c8a9b5c35725f74be497d90dea6d31adc8b35367868e08bc42853658b9e1c3a9b1c23104bd4d861188296a6bf0334056535d82b20c929adc41709cd4d6631d835b0e654d5e31b859ea6ab07c48ec53538f4a19ba2efc73d0bbd46c6570834d23621ccc3688c8d262246ba8d8d1bf15c217c48d387912362311a9a8c7070e721c82981c33926053afe75f9194a69f1b4c34643838d521c0421186cd101e1314253831702420e0c16985730d194d362ec84e4a4fb1a749a24383901e131493e8382a6970d5c8b6c72f0e621a048b653498d921cba9a3c09100554ba631d92e8a68b182c3835343816e09da9a0c6cb0b3d4cb6312932d10ce443a987d30f09d14cfe887933d0c5a2afa99ec62b221d4cee08d93398966120a99bc14102412186430854aa66b1b043fa87f922ce21ac2e8910ea667182c5185331a31a15fa8f8c6c503e215fc8f88300a65f1b04967532d8ade1b148b3532b86862eea994c8070e4149f6039927ca20718bc8815327847e469a98ec5050e0e2ab42ff860b04760cc4518817526394c961a182cf2647056419385dd23c94c86115833b23d94c7e05b862f04e94c76157825ea63706240c68f42a633172c383531182524614080832ea5731d2c429486190c22ff262cc2cf23b1294603f807b09b5218643085051642316495c8c2502b22c841a1850513562ab488486d116423e240b7918506da3d24157811b14a14ae637b93111811316662c8b7525ee2ab262ccc5916e945de1bd847298b30d3413291fb0a8e1b4439685f1234e43643c891772572316498bc1f120314c5688486d10a8d49be35d926e90c321845fe5313a54e120a986c11b0d8e466e20a919a90c30d5c430850518120d64590930d155a4c460ac882f0f6a1fe48f2930f87b22f32986c35716e94c2e2fd825ea613046c36391d0a60f0f6405b862f07e14c161678320a60744641905301828e049a97fc34d06862a5a97ec21503fd4bee2f085e910c54be6338867922da1cb297bc63b0476218a97ac47108de4bce3578396a5e3108c23852ef847a4362976c07508214bae0a18120a5d30d6439952e78c2a) (ReplayFast.packedGroup 6 0x553e10c81e0aa9b08842e3554b878a0ecaa7ec3cf29f9552618c86cd02490e2e23e80f50239076e0e281da815b194c12a82c680b3017c02c80ad0ea60e2aaa3c0df24b54ebe1e793aeaa8b162c0f25543827e1d12001c0350f821d140018388aa830374940440b8c7e102aa9fd2a50b7954f60a880e923214436110910caa77028404f85fcaa730664713553781d6088432b82c6aa6b037c204521f8286487a909c2cf060a484c18f5479a8f20e22a99c6d10f9954c60af815b231154be13e952d81ba0272a95d1810c9154a633b867f0ddd1df625286cd0efa128aa93c3c5075d4fae10d8258853301e49f54291853217c41485525a5be185c33c8710aa4713fc280842b0a9943c68e690f10ad1548606d925aaa3f52ec9c58500aa3b10ac2a184faa3ff0ae48ff551b87f6546605b8e84a5171b0c259928aaa2f180ca0855158d22515a9e6c12d2799544e24e8124a79f474c3f684be820f041c9e75511810a0314054550f806a0ef48e9550d878e0202a85c6e50dd64512a84c0ff02fd541e31f8406aa0b1d1c21a8394aa07021c0689501902e53ba328c3d30c2a19442e354ff82a2136a131c3d529fd096612c85e904c54f461e793d0a9ff054469053bb804a07e225ec4bd27761fa2a7ec58b0b8551e6a3c84baa78b054c9e254fb8b3a07f2a7cc1530dda0f5426b54f787920eb2535ca6b037953d61bd83c3072953ce1e684d2a9e318ec8fd9471052553be06880a8a9db021c05454eb84460202a74c51129cf109428054e5817e0d642a654e381b602f2a70c03d079a0202a6bd4d70eda06f2a6fc0f70249537610e912ca9af480c3df94d6a9b7109427e54d987a21362a6bc389001202a2a6ac01100320202a69c1cb05a953460078017010151f61e8947ca99f0df41cb4097906e20542ca4095812a025c2fe54cd891e5322a37c21128dd1d1e0188746a9971ab487654c9828e4e2aa63c4230959348601b80e101011fce69087f317ee14345eb4d219a421fca13ec27d051217f2a62c0f3088e5002a61c07500fa1022a60c07b00fa16742e253c7879e4f1aa5fc147091e0492235c07b00fe11ac1cc8027022552f601481e49abf04346af84baa977125c0818124a97303fc8b0510780f2441aa5bc423098a1aa423952ad87864ab2886c0eb221952d614081fb2967008405d54b1806a0efc8e954af8d560792a56c5f5295917b620b85ec9a0b34046a68d8105ce3412a56c2612762097aa55ccff027234faa54c67521bd529e1e893eca94b04f409a8d0a9b8703646e154a3807600dc13054a1810e029a9d8c5710aee4ec2680d4a11a0e0b8468054a185c60b946a74ce1819a03546704dc3812202ea6dcd4310c89350e6dc8d3f1a86155469e4db99b8636d42ab8db89b8715842ac8dc2a93f03cc6b2541d8c025072a4ec0c523a5526e2b885772901526606991aca91319f434385730aea0ebc2544d41a9323504a448d3ea93352642b0855f1b8152666db855d1b69525e2ee84eaa92b15c42bb821d03c9524e10e825ca923369c2228dc69a7734ec2228d3ea91f146c20c84e6903f01b403b80e501d6207aa46cdc71b7615846a3548b87960e5aa44c55b1a7951fe01c947ea90f15c42b9806b00d21702a42d14b0525520e07284088eeb1dd43a04c3b8a8230eaa40c21b03c9268e38d8a19134551fe07c8093231151de2b8857328eb01f403d85c0a7ff1fec8fb8320a29b0f4c32b93ec82c305840ae802aa263187c35a917880a7010c0298e34a22f453425d4053808e011473f8e5d0b3a014a438ce5b09330b847384055839e0b52029c0451cba011c73f8cfb19f201540fe8025039e014c24c91310249014e0238e7f00aa014c35486af0792170a02ac0451cba449472d80451cba0854734807b05ca49ec70d4053a8ea011c73f805500a639f42c3947a80a7454470d8055008e39fc88b84911d121274747847928ea011472e844510e251dc02985792296396c1728e690dd24ffaa3bc04b0aae155472b8e85028603a40409137042251dc734547d81d21022a3dc37b0731015602383c91cfd014e001805300aa12ec1c694798f861fb2a3bc2e51cb51286a02812089331264250868ca8eb011472e80471cfe33ec67c9117093212843469405039e51d40fe807b024151d60238e7f008a167472e5473a80a04a288bc0451cba011c88b8e7ea26301f403d9130a8e308540fe515182824542a37c1c703c14bbe16892eea8db4a5c2cf546b843a1632a34c3fb153d519e0b39326a8cb1a4c2bd52338d9248ca7f8c0e901d60db2701ce031fe2091c817540f896e1ad4a078564a8c7036c940518f8d16463a4e2c5fb047a08fc4e2546186ae46ca2ddc5bb01014afe20b8535257d517e3609178a827504c421545d804a0792a2dc8430db9516635f841928a9515e95a871ca89f1064a2754558a12435248cc56f1231514e3528712a8a31a2c27784f7217e0cd2a27c50922b71c1c8ad91daa4670d5c39645ed8bda476a87fd0ff2465513635c8509096a1c1c93c86d88acf0fec1ec86210c061424383885b10a621743e791bb0e760fc42b384e8a897150c399528b8c4215bc9455449828a049aa23c7df10a5511642d87fd0c85510e1ab9348a31f140c1ee918ea88310ac251520f8d7e483a61cc745187150fe30a825ea87b219c3ee86d8a87747dc4369178a873)) (q (ReplayFast.packedGroup 6 0x2f1c9458c06acb34edc14a565790ce209aacbc2312b2d5956a8e85ef2c41594e2f7964aaca3150ca17564f845647b2b26c03d00723b42b24d0ed0cee19e4b24564b8856150c281564982c6144c8ca96478bf61402a25c6d1289559163408732ac8757e442c537182b214e49b884e6a1373bdc85b8445213559068b3963fa3264d32b1ec62d22f158ee7e38f5d03123e3261dc53f187558de3169636a86b1ec44339434a76b176c9da5639ac72150429c8c42ac7332b429b8c54ac6f18ac55d555faabe2122b1ace7103323eaa8e1c635238558ce83d906f088a3b82b18c539259d561631a9584ac5f0f3426d562d87921292216c4a7094a10b41d741678dfa18ec8e1416582ce05948c455b1972e2e04ad88baaac571b442a1872eac533f1cb13ce8903223d72b12d37716b1588e21c8858ac43150c8cf561fa10239c40d58f3eac3b02dc738561b974257ec5c05539aa724c7a7d8ce771e8a06447d85619a5ae3012b0bd5bf28d9491e283924726b543fe1fd851d21fe58323a5c6bb0e955836283960cac2b1ae49a890e2ac270f341ce56118a324fd2b07c03d00761632b06c51d23c54da62b79368a44f14bc913560b8a164d6aaddc50b2b75582635395ae8b0b161430c53838d8e4e0ab03c19d1d1558163178822ac071b6421b9464ac030134027859eabff187432255fb8a1657eaafed5f910b21c2aafdc53723c5577620b95dcabf31aec1658438abef071c0fd45938c3a1adc2c955f58da25102af9c6b70db557c60ac95d0abdf18843225175804e00a48ba55eda3de2462af5c56f0c4e208aaf4c42b0d19438e34a90e2ab871a54ae150e38d72438aaf3c07d00f6171aaf2c6010c852026404864289d71ec427585d922cd578e08a84ac9b7318046dc957eabc3369498f55df8df21fd43fd916723ee176c19344398d2a10e2936c3cd0729414e0ee825a9e6b0e8c93689189da33cd47689052abbb0f64275486190521dfc43055db807600dc12c53398d724ce2aecc601182d575e0138168abab041c0b453778d764ddaae9c0e30165559698f95d12a73464c3c050519c963c3c0d58fa886fb0df41ef4f35a0a6110c22390509dab394c78b81ab1f91392672495391e7939260ca81911cdd38967128e489da33b442208ed49c933e8c78681ab1c913896ab28f3503323892708ce911d5e06ac70855d1882e14dc1ec84ecab6707c4ad955cf8476469a4e2c9c5231e4652ae6c6cd094d1e763ce8842ab970f341cc55c98c461912ae3c18701c632eaae2c37d0729570e35c84b30db957060a68112ab7f013c1d5802aab7b01fc26b47df8fbe20a282ed25b0521414e82e8ed7088a414aaddc41709d556e6a7a83c928d547168e285fb09fd56de8a19161095956d601180bca8d751ac2e255b38d6e18742c992890db5435e10b90d70b1956c634a928a906b27148c78334812f1b1c2b783a3012e20d417f87e7091156be2c6946b03c156b68f78594a523483c20c8531252221928cbd197105156ae16095a98c221962ad3c30104e656968ab87a2ab473fe41258e06ab4319cc3fe857d048a1912acfc63923d156763c880c12b37026c8ca5599831639c2acbc2b30c22096c0ea95958c0e1a642be4433ab22058427e84ff0866564e1ee802aab2310c41ed84faab1f00ac0279568a3db490c8f591ec8bbf0f642ef931eab1b1844ac5c23504b54e9e9d39130ab13183c3e6867121bd506e30f8601283644c2ac3c6c90e59556e95a88530bae556aac2c2310c2217f2ac1d2430e724de2ac0d0eb0e724db2abfc6a12acd55f638b90ed0bc219c43965433a8661912abbc3372aed505e30486a12ace505c9bd557b869e559c42a9130a56b4ad48bc5579a82247ac9b75421859a0cdca105577859a08ac18f87b30f621dec3cb86a103b20934174829d060e0da2ab3c30d0d761b6a04bc56f012d50262dc94089d7f1c0475f49998ade26622fbc5f72acd4b6630192d8aac7180cab15479877e51e225ec1390979292e3408a4aa4db14dc936533b8d8e4cea99ac6f526694cb637a932ca0171be4805543b8d8250eaa8ac6b52a294fc61ea93f08f4b1b143d245678a56159a9dac5d127694e4e3639392a2b301f48ac556b859e55aaab4c6372ad1517e30f945eaa930514aa4438b82660e2a056c2210159487e025921ea7d7087c9f554b581ba52d2abac13502194fe61dd93f8a7c3088c9f041ed8a3207b2ab9c52d26f111de2858476a9fb0874a7e5545843a55129eac3d327a94f2610e93c8a9bf0504a6f53c7843a4f1a9e2c223278953ee10b94fa903f178c40f54658c025192a56c5e3295955c60a58112a7fb0f249fe49198c4e2462ab7c10122c14ef61e293bc8173031405c437984320de2999c60326654cf62a0933c8de31af4378411f8d9a047a417c6f9105d507e108941e80a70104029547b878651ea9fac6cf27e955b61e288be82571794095514f838e453a2ccc3c30b3144f601d913ca8770d14a1d9164aad708ac1a2831eaad31b3ca365567820e02840b455658322065473352d9a5b2517aab1d2b528bd55868aa931e9abf04e46af536385664d8a983c537260d557e8fb885f0e15557636491aaaab7441418f5559846a218e1ab8862aaaf1edc192440d89d2103439253b38b92173c9d9555584f217741fa555387aa136a903c21f240d55461cb80230165) (q (ReplayFast.packedGroup 6 0x55c4f98a6515da32ac66382a3044e0d34ab28c5293e7055ca3086950de6586c20b850b13e6362c301870710b2214c8dd92b92b75362e5319697067a0d346c549f3882e1a544f990eb2d2e214c2ec91bb2b75586e379928b14ae2b7c18690eb067a0d34b214ca5aafe3292945d461012e4bbc16c81630662469c19785e90be219e4a25961b2b5e4ab4ab4928aac37025c16c936b181a0b6404b8163065e469c2f8868b0bf61404282944b2c3221643ee966b192755fc6495461812e0b64a309533272a57460b185469b4342447b082ff20490b6616c8c0e8e3301d416342d99b420b6438c85052ba2025c34a961b065e0b2420b86bb0d2a2a9c31685392c81586e20b815705964cd2ae8c2d91b421c642828097082e1a5419892c702ae0b2499ac53926691c6604b84170dea1aec34a871902ae0d4429c872110ce21948c984ed257317649bb4da1812e0b6434a8da12572144c6549525861a51b635d8351274d4ae6a928719251a058c652941714ad368616c943b17ed364e19e927d1b265a5216cc2d9181d1e662b692b925ad0b663cc82d9082e1bdc34a946d0d762bb41a7963d1b425894433546d8d7658c23ccc097258e0b24198815705b2105c26e86bb0d2a10d43f996310f324cd699a84e6991721948c995d118a50b6616c8bf7012e4bbc21a816321a6469c19783310bd217c42fd86790d0256bca7a946d0592025c86986bb191633345338cc50de60c34875833d0ade588a645c68b0a06146435d969b2c6d0b6604b961b195a322cb2382d8ac37025c0b1832f0d16469c19890d30d76586c6668aef14ce4b5462a9227867a58728e1c4db0951367638092c70d12470a645c6951b3a20e46528c8b244e15b4186874b1086570a6cec0970d2a058c869832f06620b246ce8ccd197e299c64c856d082a5a5a6cec6f50daa10d425586bb061a2a9c1a7963d1b3a28ac43395f92d460cf464b563d869e58f2b1bd6370e395a6e34a968790ce1f74ab35647812e1a2c35d8bf72c37058c65391a7066214142fd96370a06146438e88650e6e5864606558d85825632653c1632c8e469a16cd2ef0d76498c86c832f0be208fc0b1815b195a267456f83510c5a45e443491ef0afe329c3699616812f025c88982d8a95f0c34ad942d985b252bc60791fb0daa16f2b08c5132af90b6658e8b6f05b22fdcabbc6b50d2a5a6aa1ac2312cd94d3eb3d913085b3025ca1a82d924822d4a5abc42b269d0b66a57943516ae2dbc16c9576a86b025c9209610a76b0c341a282cf0d6a1be4a1a93b52bf15846a578b6f068a302489882d9180956c61a282cf09f6140428c81572d421c82ad6d603226152be04b9589181e1b5404b933b16de1a54ad694af140a2d2420b968722262d4aa57cb6f2b5a1ad404b86952d3652baad6c0972877144cb42534d845650ea99dc2c106da0da40a7933984460c62913c417082a322a6cec6d5086a12ac2b68d9d0966324a5d5c53f27250bee3388712812f5aac17d809685fb2164429916723764d3217dc3431639025eb558baf16161bccb5b80971742105c17d91b32d5254cc28c82fd172e4ce43f09193244d0beeb558baf2d6e025c5d08b0b0d761bccb0d9610812f2c2c379962b172e105404b8bad2b624fd428c933b0fae210c18695c2812f105458586bb0d2a46cc8fd851917562e0431383a3012e4cec17d95ad0fc95ade5d88b0b06a25aaa9b2d0e70e6e4d9418f5221905e48842bf56b58c6a0a4410b926aad575aac5b756b38e96516ab4bc6f32d2d5ac619e92b4a74b089c9d256abad563032b57c1c12d5b0f4c20456ab867241aa96cc61f25b15a8e34a96a2abeb150cafa56a9882e2ebc35d869523f62eac9b487f52c2254cc5cb9227a44e2e02a4bd497064d5a9e8fc964110ce17448b35611882e1a545d78bad0a16180c383885910a6459c9b491bb0bb22eacb0884e4ad4b08ac42856439b16590a21dc43b286d4c76115833b263a47ac18f5437a86e5192b0dc695059e2ebc5d08bad0a16180cb0d8706ad4710542598d9d22cd5a868748326ad3714e4b4d569f842e07fab4ec1f10b255a6e1a182cf0df2105c0ac969309da5a662ee85d91b0a2142b4bd0eb2d2b1d2c429569386860b3c0ac95dead231ad48e656418dee1c74433964110c9585634a84152c2921261a38848ad1f15cc2de47798ef20932b46c35322f15a2e1a59420a3970ae48e552ab8a7e4aaa16cc6010d6a1a5443488672c0619cc3ee857d05b21b6ab44d1670fea1392b01c56d0d6a1bd434a886910ce19cc3ee960322cd55de1a59130a95f444c65296850e260d2cabb8a57058259dc1b4817b27d6210487e8233295d5a1e16686b50dea15b430488250ce64deab42c60f0e2d5a0e1929681a20a202ab3fd44b0bde5472b3ec1991cd559ee43290e7284158161ec9604acf3151c397567785820db2b3ac2b9052112062408866ace717c412f55158c56182ca8a5593ab22564c27d56718c56150438e566f8c22097ab36c2af04be4edc9b052db8a724b6a2cac6250b29556e1a58339059a4eccaad9410a54b01e4952566b8fba438a98ec33b2639557e19c955eacd3151c9fa5667859a4ae4a085665a20a4d72b31c60b2af159860c08187012605a2a5ac2132969586e42991bb2c35597e1a39578acbb05a40bf565ba76e05fa9c0c34727014a2e34a8be91812) (ReplayFast.packedGroup 6 0x51e45ed941d2c6e0ffc2ad840d0d260d14a0e941b01ae44c4434867328ca18042b688670d760b3c37c93a722ce0c4418780030f1a138c63682a8a8f356845ed4977a2260d14ab3913110ce1f7443486730b7e1aec16786f912ee2f6c2b68693274e5194b1b916706220ddc20c9478ab431a4c1a2913110ca439c434861f0c0a5682ab3d1992acd55de8c990e72649559e2df8c2f10da2f7c2df851f23f2219487391932d0a328e282932490db1aec34a886c98db1be4316822f104530be95a8bd894d31a4c167830d03b2508419b8d8b0f6125deabb85bf8b7e31b4617919912ed25e62b68693194658f24bbc345226221ac39d8977251a14145eb84b72ab62f124bbc345059e2fe4ad6897712f229a2617c5bf185e1aac3898bfc985f466463685bf068a1aecab38693185e12dc18686dd108643148bc862b178930be34985bf0d765a1c1a291790c5630baab3cc6d0b7e1aec6378695096e0c3436e8843218a57c2636c5bf256a46646364c758d2e559a534c345226221a433988670d760b3c37c856d0d26506c9d3941d28ca459c06b8311061e0ffc1bb928e90db0b3c37c85070a3e105cb5345bfa876490428986bb10da1ab487084250bce185c2df95b10a3208ac8fc886910ce19cc3ee8a692c7a28b2534c6bb084a56c4115957f14d121b6920834510da31d489888670fba55fc5ed4c75868a44c443387dd2c861aec34a84b72c8d21b6a1d8bdf287631d4289886d02ae59342f385010cee43b2b26c4b70d2a144c35d87110cee13f428c964923f121b625b8695068a1aec43685d722f2592643387dd2c8f0c3436e486d868a0b3c4368326ac87025c5ec55a1ab4255aab1ed4652c6e0e1c257846cac6f1a4c36c562587f62f22b0ec3cd08e9586e2d09124881b0c9c2eb85dd081958661c3847498eb025c63a56038d5a1c4aafcc23104b521b68fb886d2be314b48fc55b9a3ee21b43da87f9083214c439285d509d956ce25386d30b3155962cc8472aac71aec3488c06aab714a41fd8562a76718ac29d8724980f0b3c1a293b32486301c8f954af84620a52a4bc07700ea0c62a30c24f04aa17f2a1fc2491c0d4ed61ae8368a7570dc48a4836aa71303e4ae053878ade4f5c2bf537785720d724f9c35113e54d3e1519386a64308d4a1f52b5812e2c72952c30d27114a7eb299620a3e74ecc95a4c0790a6175c882916496af08bc66445db8ae62d5a04bc0970bb60d5c6078c070bb6025c1aa91f30d762a9c94f862d082e1a546028539251a14141659640a53f15b420b86f50d761a54b1e937710cd4a2e20b9334a3e7301c2ed8bf722db144cb244c07812e176c1ab8c0f180e1aecb188c0c980f025c2ed8357067e1a5421a8c0722da32ac3f98cad25b232a28b6c0970bb60d5c60785db012e0cfc34a8c0d181245b428292d8980f2fdc04b85db06ae303c60685db012e0d5435d833f22da141418682cb180d45b649989312561301e553963d10ce219490e8737060258640f885a1180d438e00c92a489d70b3c37b81592d2613aca4b4db9820204a2664ccc9063d364e19d9321199347ac38745db8bb62dbc5fb86bb0d2a105c5e396932be1298618693988bb7176c5308c0d1927144c531c6170e2d29862ed8a6114c633246068513248243b438b86710cee17842f3872b0a0214640ab8a2b059e025c19f822b064e1ec43f187dd2726324a664cc0d1757144cb2a4a6394c2298c04b83590bb6285c5498bad175e0a8c31192411b722ea2531c09706b2176c35d86950daa10d4a1d8633175e2bb4b1086f9059e12ac64b84150966046c6e293df1f8e364c41b8f8d0fc2063c9c94a618bb62eac5b78c0f14c629849208c0c94c30b3c04b833f2262580c9a78a6094c73324531833727692eae2ed943b181927ce5d5853f0fc6595a2edc9f316de302430186f30d2a0c3419c941123da21642ed95f8a04b15046284da18c3e558a6c9c2cf02ae46144178d1d1b0927ce37986950daa10d44f984ab17d2105425990e31b8a1d2c42149f3aca22dbc4f98c0e9b171e5c17449f38d761a54aad437da1d6285a16cc5132561025e58e809713e60b649b5837d061a4b7c34087cd198e1a546c593f526b2330cad98aec9b17025c4f990d302be0b649b5837d061a4b7c34087cd198e362c16992ef0d2a364c5768da12b66330a652c63b23e50df616c809706fa45b252bc6030e0d0df604b89f305b24b7c34087cd1b16364c9b592ef05a6434c0ab815f1b424a2c10085190d1619e436a84350a8e145c65286152b724a7c1be87af14ae4244812812105ea0514832529fa8d601f41ea929e994b586442c88530fba46ec9ad8ca4a5730f2c20752a580ce044a945c6950a164eac56f94af1951368631b95690a8e1b5421a9617091a01c40378319061a145cb264d93812e27cc869815f1b160b6496f86810f9a0b4c11a92ef0daa18ec1578293052e4edc6c9912504b1364e31d82af052e576c2a3966d24b656fc30a92a49b17025c8ef89f294af18dc1008da093e7025c16c936b181a025c52b89f3234e17c416c832f0d021ccc28c82c926d64a2c21a87f328c21aec34a86f326661c1c6c5841705f9362eb0d8a57812e0b649b5928b086a1fcc28b9461237e0cc428c8157181a1a5437993330e0e216442991bb2c16295c1868d93067a19a4afc49f3a516518404b82d926d6))))) (q (q (q (ReplayFast.packedGroup 6 0x31362958c4caddb025c59356eb812e2c62b74c54117892cde5c6840d166d4b068dd92c0a207182488156e787b22f42b72d31f16655b8e2068b24adc3103459042a98f1e0aa2b6fc40d13f95b7630f862d15991dd635a969110aa58da0fac77503e9199e1a58666adb714b49b6502d8e721c8a191c347064539b68168e6d04d6403a333c7230e42175c33356d9845e5812aefd5df09d95b5e1ab87ccabc71b043925165860a0e7caf14d858dea0b3c6c29164adab12c464f56d38c3e1c8a989c41509624c4a87cc4170a16456a3c2c3fb28161e1487c53138df20b3c08d86c72625430608d90c09e6b1b0c79a55edabda1fdab68c6c1180d0fce31180b7269e0fec1f9500ba376441480556cf86b21f32b46c62d2d195b361e4821d0b8d5b2e301940aad93194c2fe5539aa7257eab63c0b71cb95b160b58370ad8707c41a69018a88f18ec39645938c06164ca238706a46f0fecb069237260d5b0606d80baad7f1aa437756bd832e3a32829c23320a5503630f940d23995aee160966ead7311b40bc8472ad6f1a742b355d5aa76575294ad38f2799462e403918b26521c8c3fc865b0b924a52b55c11b1ec15aa604c8168ad4f0f947ac56a59f56062cb51d3b71ce153ae1e994eaad433a3c0c88f62ad37144c38b56978a4a1afc8e6569587f6180c2b187850e0d5a3e35a871cad0f142496b566d83a20b52967c51f259d59ae16586a3106d595e28f84778e4611dc432565387a649cab26c423098a129ab23c213039a09ec0fc56438f9e0fd2b1ec12702421b34a02560f8d4a1c42afed03b1d96111481a55f985a60cd2af8c6212305579693e833d03b2362e6c58858abb3106429791da8cf7565433d92d6ab871ff43d955bd81e21d1aad8c5712d1d516628f9458a7671afc9d945db8dfe176a2cac6bd0b29558e30195d8a6f718249bd53e187aa4f82a40c1cb2901215e2898163232a19e4ab18856a5bb1a5c96e55ad855e57e2885c60926f6076488550c38a2a185c86150cb826a1d1a6e2c3d32a69361e3e887b48e631cbc39886710bc2437a530c22f2bc24dba2b5c4170a160bf438785cb0b9a459c3fa90ca89d7105c275443b845e57848ae40978df20b3c35d856b012e0c3425984150d2a10d436a8d86812f2984282856b0d760b3c37c8097096e14345f99685251a2fbc21d8bea9b0f570c42288371b0e37140a995bd063155de19b8a70aacf0b1c1b852ed80fa4bb2530d56714c219a434a86f9061a0ce4afe556794c210542b586d5086a12ac04b84b7216e2fcc2898415082e2f9a9d0c6332b5529868cd86d50ad610d42558a60a33712dc95a4a618d2a1aec16786f91b8a2982418d193106120161a183268f1b0b3c1a18189064d15ae3c6856b0a862014282951d0bde467a402c695100a025c25b919a9757184cb0748058f1a15ac2a1942f0f1a15ac5d585430da24ba404b8c250ad61b445588343045e4a2460f8637096e30945e89289100a307a2b5d3a10ad61034ab38096a743025c34a856b096e4e826c9c60b1b2515ae2b5943b0f194b9603c92e4aac7179c388456b8ad6025c20695632acf14346165563812e15ac25b8695274310348cd8c2ca6a30fec5e952998ffa200a2b5c3430ad5296e30096372862200a2b5ca5b0f1a144c9208097096e103435d82cf0df2101c2b5843b183115ae2b59625216115ae25b86012c6e15ac5e94bfb83ba4f7252dc40d184d296630192a8900718841fd86428f1b10d416795670da2558c4018097096e1e34381850d0f9a0cfc1ac942f263a145c85b8dcb091a4d4452c8a5b17f5296631986d1253216843088a58a6a3143435d92d72aee21623c6c803086a1e3428296850fe51e36ab18c012ace200ca1785190da21f3419f80970c66558c8898bf9096e1a543c652998dfa55a42cf80290042073494c478d8d760c3453486dd145221343c695aa94b71aec8e4884b23de15fc55248039006296c28692b494b7200c28295672ac61aec16786f914b6025c25b843b26a24e84572862318960fec29580b72392212c3e787fd07e2173432143f387e656863e88786a7434a345fc5351a47e559a21dc69508764d4252dccb52afa4a3438b833f0c2e296a401c695012e12dc8cd956317fa200cad048058c460fec29580b72b5a158c0f588050b3e1f3c9d055ad8a5602dc2b182790efe1ffa944c6bb2d3a4a248e455a1aac63002401c0972ac61aec167911317f20d0c25b86012c6e2f142b5c7dd07f615aa250c6fd0da21a342569143028e12822b5c82d10061ec42b186430ad6175c0c78326aaef1f748e444eb8a1613aa8cdc6bb061a0ce48cd86dc89d70d0c275515d859e4572ab3c40d1806558e04b86bb0a0e4724abb8844a6a315b49a89636a8f308bc18f54658c420fecaf24a5b995e29a452d479d8f3a0c02a0ec37b072d138e873919309c5506e25a8c68a74f0fec3245375868a5082651c61f0c85103634b840d2d0e57c2636c529144525e63038a2c92ef1424514486d9002158a3c6c73b07ee158a2dfc51129b5103620683392ac5138e9ba84ec881b30341a286bb059e1be42df9567226221a44338673081a1ab428a90e1251a185c2718a2d2262219487396a489c71f744bc440d868a559c898886521ce464c2df8977081a328c946440d8b7e25dc436851f068a559c898886521ce219c3ee86bb059e) (ReplayFast.packedGroup 6 0xc240a08d5b03fa08041469123224a01ec6788d6b1a9e341493d8d1b033a34a4a3f8cdd048e02143c541418b7636042b8857705f2346c69d812100f605040f28d009a7716ec6c080f7292a3402689c04b009a3572669c9d50bd617d42f1857319a635b4a568d13055e34ec12d4d138bea1a2457f83391a262a726b6c5f50d1235449638d139a2646526a8cd512aee2efa69dd1252cb1334e2f194a893ab15cc2bb82650402359c66981f10ae6274c13289d514dd334e66985730aee09941008d3b1acd357668d82f91ab5334e2f185730cea35740f890df1b2e0ce46694d5d8ae615dc13282011acd34ee5b981f11539349e6b38d5d1b4533462b9857728e1333e23e93ce93ab23fc4ea81f111a1331669d8cfe997f35b46b84af3a93e349a537c5f50d12334240fcb6506722c4a2ddca6f067e15c440f8cbf0b7617d42f1835f06aa52545d8825b2eb6299a537c5eb0b7617d42b98577044607f4149881f16b615c465f83070d12178c33a82af21be436453382cb0d4233346a8910a903f16ecad386ed0ae615dc11181fd0bd617d42b885e30cea0c5c40f835f06c2224414a90df291a037c1e9940924e5207e2b98577044607f42f585f50ae20a4c40f82b92ca516eead385730aee088c0fe857114de0c5ca4a8cc5103e0f4c9398ccf0b7635d46d145bb8ae22bcc46785bb1aad35d62b8857307a649cc32b8d5d84d235e2667c5730aee088c0fe8d66998b1a242b88573198a32fc5778b5b03e235746a5834103b22ec496f8a6694df0c1c2fa85710bc619d41af949521be096c5378ccf197e2d6c6668a6705961a8419e910a999f569ca4a8361062e1bb42b98577044607f42b88ccf291a359c6ab83d303e249cc57988cf0b75333e2b88b5d0bea178c1af949504b6355c0ec8a0a94df15c42b98ccf245a29ba538c2230cfa15c42b9867524e635d4baa481fab4e525437685f50d1215c42f18675291a0d9486f90d904b6365c5388d568b7723440ec85bb103e27e2ad3c5730ae216f4111972d0b860f5418385eb0bea1a242f195ab0cb2472c14e836506be523486c8c0b14ce33145d88aef16b61adc167822b0c5207c41a095a6aeb74decb409420aeb30f54babc2212e095ce62b885772e7129c65388d51867a3542baac5eb0bc61962a48d4911a1d5d4eba28ccc9a27233c468953099d7344c67581911a495d4603c80772e095d3e1c3847289d30f64274574d8cfa19d4377574b8cae0dc2ba4c50d17c95d1e279854a9a8b0cf46a24cd1aa624652538ccd103b229c2ba2cc030a12303aba1c21d22ca0f549a0573b8aee15d4b9d4d6d9a0611146b657418bc619d40bd8710ae7f15c42b9973d80f201dc2e0573b82c2433ab9cc21903c548b60ec8d5685d30b34350822b03b2093491682e8ae6f1bbc1ea91e6ae6b19f42b885730cea16f410b97338dde5cc61ea85c09fdf0b8c1728feeae5f0f442074c7998f2302ab96c3d32e0931e695a8c78ae574ad460557299f9642c42ac90ba9ffb3f2c85b85612161382681c8ffd048e3822b93d2b512f95c962af855d2159516e35a851f0a0e1a548cd92c128b55c8e8cd86dcae4316e42dd571fa15e3a2c1f290a287db3a141f6909ea14f42cc85383e51d1d5c6e368842b20495a3e315968eae33181c8ee9299a53221a2a6ec6370d9e58028b2c03b29b9276e10a81f8936345944d889daa04b012c02784ac93b7276c296902493bb26c48b289db0a7e150461e49db8a3227744ed971aab6f1a04adb564b8afe2dca8b2c9b1177615045c145958d7a07c48d2834f10d2219c8f7921d22ca16524d8d72106ae5c7c4d889b382c6592a4d8c9b10a5614f464a49b19362149c61e49b18a3226c44d99718ae3f5c7cb158b9aae432e0c2958bacae3f14f45c1533781ee4cdaa86c04f2a19470e09091c2ae3b14842968cb8ae37058c4e2571982c620d2ad2d1d92b4a09e2b25d64b0bde512a860c2cf21815c5e3c88e82ae2b21a4b89c67326f509ce3148272ae23087c163570f8c165ac262cc34318b14c9e05d9281264d5c360c58e78ae174e7c1b755b98a621064adc84e3064e21942eb8724ae1346748c686f0ae0f0f141d8520586b2481298ec2cd0d3a3322330c6612485484e08d9212a2d71b0c8b552c5859a4c72863c417258913a629b84e89b4b08bc98f8da5218d13862708324864708bc19157058ae615c42e1545f868a517ab81c60324855c062cf838129ed09ce1a0915d03e2369413956ffa2ae4c7a8fac23123e908f6168823d066939ae7358fa703223ce2b7ecf3f032239c2b7dce6303223cc2b66c39108e945ae313916aa1ab14c435f90d490c718cc43151f58c7647d2af4c0930055332e37f95e89943466c66584b11941226e50c889aa8f35b342cf51eba3d651e2b7ccb21012e2dd2aaac62f016e14acaaa56f79cd23cdc0c88fa4968f2d1c04b8b9e8ecf1be43b356f586b2512a9aec15926ba19b427344ed883205642765103a59216f23b3c53702b20f64b6c87b30fee440c9b341b38a560d1c0ac83d903661d9c3d987f72de9440e33684ec8ecf06e405b862f07b20d1c11786f90ada455c3e796d922064c7c13c93070c02081c1fcc3f9293106ce0ac83d903661d9c8c990e72deb13b4336912aade7058c9ca51338d7244ca881c56d22054d8e3089362ade3181c87c4b35812e2cd2b77d15722e1)) (q (ReplayFast.packedGroup 6 0x263e20c92a7261126361248fd8911b01bc01c803d00e619c444649758a2a11d2486c4d90a2a11ba474c6030e19223633f86d109b211ca1adc35b12ea44221adc039006e0044007803d0a2223a4486898d02fe05a41ad92630cf21a2c239888d095e46fc28c835b24c61a042828ced2dae263c0f686912d2a0cf4442488d99da0cf4446498d926226344c7d11d12852636282851111d224344c7835b24c61a049ac8519007200f4345867908e612bc0378011024201b400780710daa1a4418c870b2dae21740f680bd0e765a542b2898d2df5263e01c80370022003cb2e490d8a2a252a474c5151296141488e8ced02de0cc44a18691131e24344468d9311d1263e2888cc90a32149c29092e90da2263a664c5050a224474676816f0662250c6648853220a46ec49689011a3a4c9419d88769a3b47942ee935c99931a446644d19834a067478c4d179caa068470f4d15807200ec7548f9505ce3e724cbc68b08e925d601c803d0ce219fc23a495f8d1611ca48dcf67272e3c42224c449223a2542489d3ff09cd1e16301878490af08ec42b490b8d4e4b9a224c95f0892246a472c039006e05fa224c95f08922392482c6d12751112631d806f0022003c039890b120a245447b812102d2588426b89972e56046c01c803d0a4e12c468e8e9f1e9611249894905921618ec008800f02d2588468b807300de18ec008800f02d2588426b890b2e4e241404b88d6921718ec0378011001e01cc48488df02d20d0cb1084d712ea242c4be48e592be2394484897d00de01cc26d88df0686242c91f8974921701bc008812111be261c25a811b06b23d0a472c8e518164ad4472c06f002a01cc26d8d1511ca11e41d68905012e236c485929d11e1242e25b890a920b01cc00a8479075a12dc482835923f6244c485c3a321412396472923f1215239625b863b012e2384b10924b11c9345e47080971215345647b806f00da004400a807100e60d6488491fb0da244844e583b1024a265c258896d0746406c7a882ff21051e16291878499934d1443f49e391da2eac47c499d8d6e47224afd2f712bd2646348944c931b236c186896c92bf23f44f1898d061a01c40378319007200f4039895f09b63b424afc33100e201bc18c835502de0daa48dc8fd131a278c04b891a92b7182c664495792b6255c292895e92b714a429d89908a6b14d44ce852912b514d628f853512bd33fe4e3853b12c51de69bd83370ef133f64c7853b12b533b615795da933714e4299899a97571aac5d54ce986960b3419c91f299cb08c430b94a28537013402485fb0bde0a6a4aec5390a8225721e1c3c3283932fe017804129391dde362938686f30c34937405794421a1c34485710aee015c65f8d1502ee05b467e81091a361ddc67480c91a320de41738d16997f015c65f8a2102ee351a65fc057144232fc0b68ce51a6e03249db8cec99cb288469c8cff00ae15c42bb837905ce34ca65fc05714421a1c34481090eee32fc34386890212015c2f9817b2e8214046728d25033a34b2692cda7070e19d434384750fe5339634385f302f614046d383870cea11d4ba087770fe633d265fc8ff1a491dde01b85770aea1dda02bca2100ae369c1c386870cea339406795772a8633e469d95a71ade34dc68c8d7108fa5ae46b981791a0632fc07894009ae7369ca448d72ab4f3634aa14cf98cfa1a1c67c84a8aa87550c672557799ca03446dd947d1442351aaa1c0d11b7552262208bd499f30f14a444ce1878e0eba510ccf9144236346704cf9818e4edc67c54a98d820b3cadc5495850a02ea6c6c3d31b19336e1ba83a49443336c9db8a20a71f4e3ca76547f8772474aa38c2851b85369e6c08da6950f0374543540999a235829e7c22323214e2e1dd8c3899b7034c0668cda9ac3011c0228d609347268c6d74091812202640c25347a212152a93dc207049209ac3c5522d825a56f26c6c5710ae63632866c3bb2a85363632b91e69b0315c42ba94269347370423e8d1e91c70be447142bb8576268a6bac14327153576600815916f1353633e86870096013c2544977946a25dc51547118bc619d4388477780924d1a0f9c13105f207cc18987770f55351607b94be9a7715cc2ba9706897f12ec8cd84be9a0315dc2ba80372bd133be10982812199334e04380cf014d2a1e142928083e7082417c81f29443031c0698cee91ff334c0c4818b19d116ee29497188283050447f8d3b067e17d42f18343069a2a7468085bb055e096a2ddc141067e34ec47f834d06862a7468085711a8a16ec51081d9150d35161a18bb69a77050419f85f50d124362693c049009a0a6a680c5eb0bea15cc89293b105252a1e6a682f513aa352a47fcd0102820cfc2b9857711fe08046938a8691ff050419f85eb0bea27541494141828234ec6ae867d0cea16ec37783d511fe15c45ae85f50bc615cc86f837116ca05446b68d450b8135b62f585e30cb203a4a044d5d9a7615c40a08b5d0bd617d42f1867521be2d94ad886592e5a351610e825b1a8a282a69dc1411a0323f447f85bb0cfa15c42bb86751a021bbc67882210b720b04162808103c6344e0a68d049a0319d42f190df16ca365cad882c1067a282a678c67d0ae215cc33a973699a734540ce8cec999308ac66449d58ae615dc10b81fc828327546698d8d0b76360468985730aee) (q (ReplayFast.packedGroup 6 0xd6e1ad8015006e00ec461893d115221fc4768349107d23b64918d1d126a181c00a88a9006e00ecabc883f907e2402461c60b002a235c36088ed11860d3c316869d2d6123b60388015002607e401d88ed0b4a16bc4548935247624e2476c94321d6238642c87dd18e90d6e1ad88d68e2b1ad4b46435b927a0d6c29ac01511510d6e8d286c10a6a0d6c4a14535a34a219439b90eb0a6a1c0c03145358c2221fa1adc8670fba1a6c186972283fb16bc2d289b8802b07f400a835b0a6a1c5499788d691270b2c6644885a39a1bc639c8a568a6b1bc429a835a8e2b24b4378d1e119da0d6c0fe801512021bc443f4667a20a431429686668de30d2c96242eb9d5e3bb42b08ef083fb07f48f086f1134e005420b81fd19da1bc444c82eb13820764351835506b600e401d803d06624b1c0ab88f905924cd41a88eb5088e3fd2175c01503fa1bc435182eb06b6168c4e78715134e105c96388f9059214e49964715a3c207f2378c1fd06aa01bc036807100e62eac38a86f113c6221428989a0910b0054351835b258e0b241aa87150a0a0cc40ab928a8de307f496382c906aa1c54282833102ae00541ad869f10ae235c945892c83fb07f4480443990d21ff465141fd91ae0bac67686f103fa2264a29889283fb00540fe869f0ada0d6c3608039007608ac442833703b2361421c843f1d65221617586a50e2624f20fec2eb03fa2eac352871313751bc6676887f06b6517c1ad83452cf517e644c8bab111d10e644c956b2d024372153c6010c890a9601d803d1215005621c88d71d7200520fec9c10b5e275a00ac06f002200f417580390bf252dc09286a908720d6c0368015007601c403981fd138216bc2c685a313ae17842f485ff0c2a44841d8861f11320a9448b835505260a7415342a58c3e517c9a688690ffa0a9432241fd8bf210e40fe8cfd05d61aa401e803b0b1a185443f41fd8bf210e40fe8f4b10ca0d6c378862b007a0bac01c94b711c2168c4b146f186b61b0401e82eb007252dc38d806f00da01c4039871d0de20d6c3609179068a1c7401e82eb007252dc2d789dd133507f62fc843903f90a9e4428644854b00e401b803b007a0a941538245049237b46f08dd91bde0edc46dc0432459221641490c511c107f61ad861f0c16090c360803d05d600e4a5b90eb067a1a7442d9457180e36843fe833f110a0d6c30f8645053a07f2442c2eb002600f42f4823b2c12243a0fec2eb06b61c6c037806d002600f4038807303fa582437841fd85d60d6c38d806f00da004c03880730bc20a4c0fe85a30de333fc4c945f988720bac1ad806f00da00ec01e807100e6237c4c08bab0b5e1a9c2d18989130a163489086030c3e17842f48615111243ac19e869d10b636843fe833f23d110e621c85f911ae0d6c36082eb0d521bd43788865110a46644a548858ada00e401e869925ae141423a84130f370b2c41b46f186b600f41758039296e255c470835b0d820bac38e91cd0c5622148cc85a521d6275a2fcc35b11be17e446f886521ce35bc1ad835126ea00ec48483550f3517e636086f10bf21c72378c97d0a5225522fcc62b12a910e621c835b0de21b0417586a9007a00e4a5b8853218a238446d88ed0c3e1c742fc899a91db0d6c42990c5132a451c4b548e186b6255c1ad86c10e3a4774315896691b7169417546f185d600f401c94b710a643141ad88e1228e236a21ccd6f2e26216a175c90d19ca25b434889a505d610e446f90eb067a076418682cb1b1510e646b82eb0ada26941ad8ce512da1ad437a90eb067a0c34165962285d726941ad8ce512da1a4435a890d0dea01bc01e80711da221643ee831908722604476830d067a0bac36e44399da2214c88289a506b65a2c37842eb8f2e0c34165843905d611146c146f19da221643ee835b19ca25b434886b5121a1b6437884b318ea237a378ced110b21f74672896d0d220d6c35a86d9095e1b6c42990c510b61ff437889a50c1601bc009830d11a623c4470823b06aa168436988f30c3e5a44acf851929f645a2378cce5134a1bc44328f4b8e6e43aa378c6f11da3339487589a48de30d6c4b686b52ce221643ee885b23de0d6c672896d233a1a4435a86db0de20bd446d49a5921a26946b7cced111126964d28ced06b633944b686b50662058cb18888a934b25b41ad8ced10f6103443b496d92da33b444a496d99ca24344c3869b06b635bc47b86c1180e24544b691e1134925b647b8ce5121a261c1ad86c1257e25b26b7c33d19cb252c6b78ce510fd35be4a58d6f1d732eac49a4d6f9286243475c8d6f11bd3ae60ec8943121a01bc038831900de00e401d807309b6466c75c8fed05c63f8a6b7cbab130233b4a0b8888852f0a5c8a9829099fb33b4447499b8e36266c67e490d9262250c6b7835b11ae1034480890d12963b4428491e112593b4630386930e0e216474fc7dd2afd3826021925e910b25ac87b88849ae714a44b64d6f928624c41ad86b500da00dc01d803d00e624d45d586af0b1a34744ba8615082214144a5887f127a1a449a2861f23062164429829d0fba431470486d90aaa5a42486c6ad12193496294968e889314a4315945686b711241ad895092eb01bc01c803d00e611bca0c8474921b01bc01c803d00e625d4211890c92eb00e401e89749a3b00ec01e86af0c1a1632664c56d2411) (ReplayFast.packedGroup 6 0x24cc268850d0d3a14a43158067009601a42158927111a251c35a968f19d221a448187cf02c6548c18c88d907ae0c341f887c71e65220e21588ab23c222723e3c42b0a52013c0258191035246d4432886b0e6e1cec2b484af09521a04875889d2576220a268c9330a52223c43980490f8e153444c83fb085614a4315869d127e168449d86bd23ba33a4434890322ae329c8f0833f1156236405b81f109a1226644c8e80913f1534853489d92062364493840d111a251a44cc04f21620f94852489588fa4272447c88f251a27843538933112a15c443988990b5e276244cc5290dfe006400d804900960fec8598f591d0a153405b81a908561b3446690890d1a0d5416a488f911e22569468970911f24cc69288670fba223c63a88fa911f4904439488d809e012c26286cd0951222e35a943d2ce121fe215804f00964adc33884a890f7065c0c98e3290ef156c7df487392a6152c027804912ba429c48f47c7809e0124b8f47938b4a44923a0c48f260111a623491508c9705140908127093e50122fcc24919a5151600791108a6b003ca75438d86ea0edc1c6421b84365174ab844ef877a00d406a813b0e850e9601780c50e810e560a884db2a1655c21b9c02f0e821f1c1d283730729134631282790b9e4682227c4230d9a2442225c07900ee17121f7c59109a20fba21fc00f2a52088c96643eb8c420fec4ce94310c950a963548470852314ec3ba41fd855e4d84148914f22dd01ce8cd972b09622e72038c44f0cbe112a037c61704b2097c0e481e480db003c1108080807b003c886402d801e012c2a240158d36142c93295ba802700d41de928e80231414386400f8a6a003c8fd802d002600f403880730b8217140fe95870bc25822007c3eb059614d4037801102420d5c19f82a5001e01b400a80bb005a13bc039840f087e232c45688b9114a1a7430183fb06723d64954819d1d0910fe29a8357054a13bc4a581d712010d6e34e835a87d714d41ab82a509de005447c889f03ae234a1adc33916ad0a96016893c83fb01c403982a50b89075e301965e80c7180c01dc3412af100e6a1081d9220a1e4a01bc6072cbd00b601684ef00c6178401b803b10820d6c01c81d713ca22649198337122d075e1ad8339067a21ec919889c8073235c0388015002607e42d285af006e00ec42084ef0072232c44c89c12472273a01cc2cb002a169427780630bc200dc01d884106b61bcc01c889d24660faa01cc071002a004c0fc84ef00c617842d7835b00de01b401b803b00e600e44e381fd117a48cc0f8890f1bea3f441238272807300ec911402d806e00ec42084ef002a01bc008801300e200b444a89df067a1a740fc831911ee0b2c01c89bd03b20484917403989de277c3798015118e00e401e8d1d0b42261c4e586c503e24e1c806843f1d8100b601b803b108213bc00a806f0022004c038869703ae07e418c85f91a3a2234b6b802d0242243c48b887b11a60cf40ec922e8bf301c403783190bf201c4037831900e6136c825830d11be466c83d41d7806e00ec420835b113a13bc1ad89e5067a0054467806f00da004c01d807100e607e447e8319061a3f7480181d903e2271c2d089d2805b00540098037007621043e6833f00de0044090807103f213bc01688f9113e598c43b402d801e005403680bb09de0c3435d8097005a226443983392df6400c7318d1504d60d8c814402d859a1be419f8039006e00b401d803d066e50849178dfd208a3b346bf90031cc63cc43d881d7048e459c022808501e240a41bb800d06c61d5caba8f9c89df01bc01d807109de21fc4458ff305ca0c64825488b89de23ca43fc4ef00de00e403888f11dc113be29a86c90d4a437c2f0872b0e5a514c5d5801500de004c038807303f213bc1b086ef23324d0424684d289df14d49b58011001e1b2435290df0bc21cac87685e30df6004c16a868d09de05a447245f991da22a2139c22f04e514d64a8835b86b621fc38a888b0c2e528c11a8915181614d41a48bab137a17e461186012bb60a74316941510d235ccb69487f90fe14d42fc890b06b6223c0ec890891133f6c4448dfa921701b42fc801500e20b1c01c803b1fb63b2c1739030911f01b400a8071058e2eac01d89bb111e0a8c7ed9031007200dc12582e71bb5222e03885f900e60d6c5d586d50b8d0d6e1ad894a9113092c81845f9911217e401b888b1216091c702490b8bf22224484c88b00763fca445c03700761cd2444c8891116514c479c06f00e223c64768319115123b601c803b05c20b8c75e48a9807200ec7f382e71db1222e1ad85350bf2089c1a989b52db621a48ab931f12dd22261ad894b0bf200e401d803d1756514c3898d951fe63b84837868f0d5a076437a89bd13020b9416f86b5088a10fc9cc483f8d261b6a2fcc0370076210445488950d6a0d6c2fc856d0a6a20fc30786f50e265a14282969b2d1a219c35688891116105c8cd92dc907f00dc01d883e91530d6c01b803b28a620fe42088988e2b1a949be435b92620d6c38a883f10ca1cdcb658922907f0054b6d88a88e2b0d6c00a8039007a20fc42990c5115224c4b4b8929296e1c544a1483f907e14141ad88c38d3a295a41fc039007a24c441f86a9296e11d44948425125a1a74a2c483f926200e401e846f095e0d6c4ba89430d5e1ad449a8a5b1239)))) (q (q (ReplayFast.packedGroup 6 0xb7616e8cc8907714145f4869d21aa2fda400d45917e11eb628885150846104c41c87ff181a20046148bf30d7e20ec2d787ad182e21943cd8b249077144428a8423180214145f98c250c3e5b9c94848018a4a147c64747ada3ba145428887ad196e169465947ad8d7e1c8419f871d23ba1a2c20985150a0a20042d287ad24c64dc45b94801a28e317a3ffc5110a2a2004209842317e622f428287ff10ce219443587e323261cec41d95d9180122f62928531195520ee60684b50aca312c45e883a8fff451c62991470a0a312c35a85250e3a175439084b5258213943ff87f50aca1f8c0c98482900314442118c9d17ce1444400869110ce1f748998bf690031a4435a84130a0a329429288010e3a214c99f4ca5a28e144462148018fae1a4435a84b50a4a120c40092610e412cfeab98b3e993b141420992da98ff58742384c7d8d421a8c63f437f879e0dfc1cc4c33a9ce140407e8112980f00bc06791d28717010c1c583bb24b92eae09983bb08fa12fa5abc6b50a3e1c72441c33911052cde28992e28ba317542e896888f731ee4a774b2f93da02dc511483582c620d2538c5710d4e1a32537c65b0a3e4af2332c51f0cb61c8439187f90cc9291e0a6846329e5217636086cd098a203c2118307060604544cc45d98d82196c3fc851f0dea141c20b84e50baa1764392966b10c9196e28f886b0e42147c43587230c561b0428f886b2da6217432d8b2e90bb21ac42e851f0a124e12413c3c52a69196e435851f0e46196c435851f0c56209c599465bad0a196c5388a6f0a3e21acb69871528a62cdc5234b3b856e151435286ef00260daa523d1132332291c5c88c7d16761b0439296dd258e0d5416881e703b207b47fb4b3794e2147c43596d30cb6514c38a8a6f0f6a4664523822b10a20b3c59d4a7194de147c435938d14e246d46194a718a2a196e282851f10d6217453891b50e421c8c32d85c90e0e2cca538c51f10d6209a537c51f10d64e3442e8a71236a209cb698a6e94e3595c2e4940a94df2ccc59794531661279628583d9002a57742e7955693c7178439549df842257da4eec09501651b7e34994390dbd276615195c893af0d5c8e349d3838206fc4d449cf8d921bba4e3c53f02364b0c4e349cba28a5702498c34f1261271e29f910e938b1bb41b84071806a00c48cd8070938314f474749bd8a22261a40bc0cf040e205c669400f801e54c24ddc00f14dd26e60078a70936b003cb9d49a9801e5c824d3c00f2a1920d60078834934b003cb0b49a1801e271216cc00f05b1267600795929337003cadf4995801e571a219c00f0865264e007958e9317003c90f4989801e481a4c3c00f256105860078160930b003ca284981801e4b4a4bec00f25a125ee007918e92eb003c75f4971801e32724b7c00f1d4d25b6007925492d7003c65d4967801e384a4b1c00f23ad25760079218907b003c41e4957801e42fa4aac00f24010cce0078332884f003c2134951801e46224a5c00f226d250e007912c8057003c0154081801e0202498c1f1126124f670282471fe524ee05083de92731a1cb0c8da6926b31d42fb8842926345ac8c693b28f3715b4350879a8d0b1a1c33f86850cee51ca496c5cf0bae40b4383463ba05a5c0a0fdc63b0c6e07ea494d2150352065c78d49238686430248ec51b289d245e293931287e714ac1f9456b8de615aa44ac0471129245637b90c692230d349aa435b859a0d6a487c047219907ce10481f2921b0ce498e490b8d7e56e2484c3471b49241634595b692031a7cb7848fda56a2cda47cc6f72db123de34e95e491e71a6c87c44eb8d3613aa3ccc6990f311de6115877885d30cdc17448f18bde5c02476c6271e69239629993088b271a442c948df8e2a4cea46bc3b719b5234e06e9494919f150c48248cb86b247d244cc35911312236211888c918f150cb8d45df8dee177a3ccc6f30f310bf637b82fc917b1afc95548b98d2e55ea456c47927bd22a6350910a914b1a4ca1b489f8d3a557a3a5c6f72c0917de34b874a8be717cc2fb489d8a3e515244cc2311949004e00783d504424862000c0030e9e02a400080090025225606a947e911741ac889919911163fe4ad182452066574c00f82e105ce413cab88ee4911707a40f380770432008481980b3287d220e39b90e7059a50442e7831e90ff003c0b19451106905960078165219d21ce0c58e3090af1b4cb0047c78f8e1424283898a8f8f25ec28689a889a3108c26282a487af254c499891f07ae0fec49f806b09a200741cb89370a5221cc027804910ae50ec4a7850d124e1f1c44f48579132219439b92d72876253a3e3c42b111a21fc4a384af0d26222a1ebc06b09a200741cb891f07ae02dc499852910e61f1c21a885700d6134400e839707ae24cc48f852910e6013c0c881a9236a21ac39d8569095e21fc2a688951255215e0258f57110615323e3c0b711561f1c2948067009601ac493850d129e215c481834b236a21ac39d9097088215a40c88f5521de136a1ebc933123e14a43158873113221a43e783f10bba0f5ca9188d902ae213c0b1890291334cf446c488f8ce219dc25447c780922262268c91f1266223c439852909a2143434e87c70ab622742158927111a251c35a968f10ce1f7436e830d11b122760278049113d1f1e4998529009e012444f888f10e6) (ReplayFast.packedGroup 6 0x15f23c4c07900fe0b1a350c6cd2c99184e5ba843796de0fec5b341ff867e1a9486f85e90bc2444c38a86a10d4a437c2f0833f2b0e07fc17e8b7b06862c9a0ffc6a521da10dc3c490df03fe178c37d8613062e58f41a88881066207640b78f2303263e5a3c4c6a52226437c2f0833f2b0e1e2417e8bb706862d723c4d1130f11226e296889a95df15642ab90ac8c2707fc35290ed067e0dac0b7833104ca437c2f0958712962c9c1a1861292970d44440c34b160121f62f485e11a4d07fe37d86a50e2a43b488990df0bc2178c2f481ff067e21f48d3816f2a820dac18b963d125121f635290df0bc20cfcac387152226220443e894a91030cfcac388809117222c5d88b5b06822bba445c88b15260d3c585488b86920d1453f48819fe630ec43ec34d068e0d4c58941ff867e561c1b4836d062a0c5c0e0816f02f258f48d381ff110221f45e4888b18772a741a189e903b22a0254eca9d06a229ca445c3471116404a5e4c94b068e222c1738ec8929723e41a18351153923e64f4833714e5222e5b98b0d03e207644fd48818d9658042cf83c90a8907fe0ff85ab129521f67b9819f1e451a86ac381e903ce1a8418a821925de4ed23c4c351163d1a86a3781e9056a0a4a21bc715086e2834350835105f910de38a89fd068a0d0461d43f38e2a0fcc43290e7086e50844fe8a2b0d4a43b428290e72842464c38a8513264a28a221bc3f310d210dc16586a10ce6444c9bd8b1e8d431c544fe443787e621a48f788670e2a1e245158a0d05fa1bd488989fd145a1b043508cc9086e1a0436592c7145e15fc4f6443788260bf438a89fd0d821a9486f85ff0bc6444ca298a310c3e219c90e88690ffa19cc37d868d11160c1c1818725145a21f4518888127b615ec322864306ee081c06b83ff11f210dc099928e91f3423419483611f1a06247e3488b8d4a437c2ff90ed0a0a1c54a298a3105fa187c435873b10d21ff437784af0c8a0a7429691628f130fcc434867328a6444c3c4937b18251e2630283f310d21c543c48b7105fa187c445835515520a8ca0a4789ae2a0fca392c6c10601184e17e8b7b223a2a221f9c8f907e62f1c309933d1639184ea298c0905fa303c5b7911d0456508455387b305465bfa1f9d45311f21a941f99421220a1c945e6860524d2184c5e4472591f2514c1f9872528421ed43fc94530f1231b487a8bfc98db514cb068c41a3322f7a3c4d421220a18149348789222630623c4c6a528424414302926907f6188488e87891552184e30990de8f131814a1087b30ffa1e221f9d453188231b417e8b7516f644743648a89191e2dac4c08b01044e18841f980b7073e0e8cad28b7303d64d5a647d11d1512514c5ba83fb0d4a4d3c1f98787073e1f449838b6d085658842a185eb094131b6a2987258c5614a4b6987250d822c82620d453179a2d9c49a82fc91f3514c38a8a2b146223e450682fd18da5b4a47cc71528a628c435290ed21be444c2ff8a2d0a2646642b68a29144a288cb06851d0fee5b4c47c8c3b946e44744f64b518a56149c6204a198a5a30ea15dca1905752d0e22e9612967f008c0148240967701fc03d84d285770aec44d8cac961b2c340f88a9493030b2c580428b851626b42fe497d86a62a32382c35313d513962e6865f0e0a13924a9c69d06725b4249ac52d2da522f67f4904305ca3b6a428c34b21b520ee1a5852d02b2462a41cc3db07ba00aa400c30d0bed1fd648a87f48fff07442fe47ad83e218a41a6822f059e3f5c4284799841e30e23b5c16f1f351d4e3468d8108d91bc635c91730fba4da42c8847b0db117de34a972289cf466c92342fda2260bf2244c23521f9116618686bb0db90bf68b6936b18064dac59391990912116417e86a521be17fc38a945326d628dc2b68c271566089c151862315660d342ef8bd289130bf435290df0bce43b49b58355258e0cc497786810d160b4ca14815f02de0db44a9802b16760f241c24459a6d6306217ed36b183211642b682fd0c2e45b49b590e1164e300c5f286f7082e24d217ec2fd26d645b460142fda6d6306417e85150d4215b424486f709ce105c22c919b061a1aecb5944e7a6d62f92244d36b164d0bf617e936b146d0bf69b58c1905fa11669b58c2a85fb0bf49bd880b0dee15b49b594cb17ca105c2fb8b2685fb45b49b58cb926f619cc425957f16a10b7e36487cd23f65cca16ec2dd181e122422c86f105be0b7420985110a0a300c5938b7b0a360b3c34e833905fa1c2a244c2dd0a2a30b222cc2dd12a626043cc86f105be0b74288845108ae108c22c868b082614142a4868512fa43640ab8175067e1eb428d84e7164e1fd43fd811b0fc61dac7508f5b1bca3d3424481b527f21d4ca8847ad96a2046c2938f628f330b7460746f185ba108c5fa42df85ba108c5fa82dd0d8e2c9a16ec7ad10761ffc28884230d3a0b744008bfe85bb1eb441d85110846104c16e82df0d821afc58c42df8d3a141444e82df0de22fe42d78bfc8de31bc4b4b42df8d3a22745f342dd8f5a1a7441d84230826144428292d710a6431416e969705be227459f42df90761eb428292d710a6431416e969708461b0458c42dd8f5a144428a88390846116420982dd0d821af435f8bef0b4a2d0a16ec5050f324b5c42d867310b2181c34e867b05ba0b7c770483b8f5a144421184131075)) (q (ReplayFast.packedGroup 6 0x2364481cfd1030523663648547219e0fa41649301099a539c89d863f080e10947898729067e133c8cc86fd06c64e5488e81c12736292c8c685b7043a4f747c58039aac610dc776912100723fac5118a270f4628ba031d1990102240c4a788ab00c623628d0ce711e7e06747c04f8b9d0a3e2c0ce8f58a33b0a1488a406d81c601b28b1d1631ee23c6c0cf8fb4a2c7458c7c481931e15458e0c692a089b301ac03384d89fa34edc64e4f69831639ea789c72d2cf217bca734e4fa07e3b2c223903492a325442fe4c9d9fa2327472281911e1532760c581891c6921ce7898e4f033a3da2177d163193a21cc177518f833e39ca8c6c08129aa170400d82d514e116b62d68080a3173e3c0c48f5e9ca73c5c0d48e529f5b3eb4789819f1ed1462604980b2a2eb13cc28b49518d121a1c4a8516b80d6019c2694e2b808638aa8b1cc9d1e0d457eac890c683f7071c0fd514f82a60c628a4c07f27dd44de1108c3aa25b178c2fa826090c32184324512584a2095c2fe5121ac4a3012888c5e7261544362f096729f3b109c8864e919f3a3a421d9c3c70765435e3008693287258da2cdd0d70b36073c346510d8d5e5b34015510b87f62cc2884cb5907f62cca7f5cb1d07f62c5276ec8eb07f62372229c4530aea0e5a769c50917fd3ade75b8ed31dba0b947f54eb79da60b8c1708eb6a1f3180c3028a34a08f180ca228fe18d3a5c0a769cfe11da60b9c82350f7857a0d9a6eec031006a00bc6ee4f0da92e496a754c43721ee0cdc19c8a349c57011c7154e919e1a3a440988ea8a1eb43d4781818d1e8143de21b8eed059a188c11786452b860c9287ac19303123e0a86ed6a901d9171e1ea85c72a7e01ec84b50d58a8605a2866c3df218f008caeb50c183263d7a85fc45f02fd4276194868ca12f0f1c918508380fe0c62822c48d0b3d410e6e1891a927319d449c5029aba6384c97349978cf2265a6eccdd90481406e21484252cc1190632084371dda0a8cb2f8a34a01b15d41d74951821225422bac57522e9400e1e893e89ecb067c7b24e21808638827fbc189032606547c34f9d826a3e7205cc0410171002601a87450e9e02a4004928e81730214017874501721d3c15180a68eab54ec01543a596b605a205cc3a50eaa02e2798c6fd0d1a059cb3685fc9c4301140208e209e43013410980809e3f3c8478f82e71e613c8617182e51e413fb67f68f789eef18fc796c72518153bf67968f7703523bf27face611ef206747974f2d834606747964fed9f3606247974fe987f6247a577c9291cf63ed40c88f4887e72bbc1f94fe39e0a064c7c24fdf8042376601281689237246c4948dd89fbb442488a458584aa1612786c137026a04b47864fd9a06240ac1718eca9d3703449c74e159d36064470a4c3b809230ea7ebc04d010137a60e0972e9bab53440594dd19baa37a406880cb1ba137a66f480c51c9d375606680d5018e37527e8cf711cae067478d4fbf9d0a06447ac4f9d827604bc74b4f95809203640404f5ba5d2370a75cceb91d613d5e1ea84d89ea3157c81c4f4d9cc23e6c0c88f2e9e973de479781a120813cd61e7837b0786168c1d74e9d86c259e270bceab1d3a064470b4f3394560fec5114d8b9db23cdc7008d8b1cd13bc60988ea29db73e2c76d8fc093271bf431b953b13253bb6a348aa69db706247ac4ed183223c0a766d27702fd38ae0208e2a9d83007c0594ebf81e204726c5c0851b153ae675181911c353ace146941e9d5f12740944ea782a253ca750c43529e93a062848b10989b14846264e63877a540a720c6fd0dfe15223dcc3bd06ea1ee2709c2532ba5380e8048207205537f60e391489beb02143dc4df185c60b9c7ef4def8bfa13e4aea438da7ca0e326f6c2532a9d379614081f9842607e26f0c415138f1afc4e34ddb882e516a537c2d3120922a61a9835114e91de620b8a6e8e4b308c1fd8bce8dbb0c340f8872486230c4418181330db9135616683370ef213544544dd99e023d9c0c88e3a9237246c0d1818d033e387a48dc91b031606247144cad9a2e32b40c4818f1c65323e6478f929a2f37646568d169bb338dc77d81ab1edd36966b28445000a002c3dc4d8ba52a029a6c2c1370e8d360e73083e5206d0f9e85383e707c639fa6c0ce1b07ca3ba26bfc20d041e3f6a49ec3bd0fe100061de80009113222439ac735127935ce70d8ea5033a3a8a6b7c5d12c811e8e0f8853d07461e8a411c60b044e1bcc1ec862f1ade208c3fb885b23b6197c9a24d6f8cd219748ad4d27905a200a68ec5bd07921664a354d198c4e508a330c33b0456182c330831e9a2b0564a544cff829e33f6074853499db08c4672c5710c2a17f266dc1ff1815334e99891a48f4702dc31791d92b4a1e8c2ee96429993036cada83ac997703941e584089973071c14183cf0b1644f4a679460996f05442694cb38de6599a656c18b1a311c6603d8718994b0e8c41b87e122bd2d6e0108b5a949f281408d8a4e993b0454177818903223902647cf8b0ab23dc2636d52908e50d262b08f8a86830d041a48b26987703740404bc99f4a41842b0905a976f162ca154b5d870e509c6d3917496b7007c16a4b1385961b04b20498da1d25b4a10bc04d042e02023bbc2cb0eed072e0e581e69103380c4408245049637e2440c98d1be10fce9f990b283ff07fc1f9469f8d3e) (q (ReplayFast.packedGroup 6 0x16dca1447ff8ffe14a428f8ab88fff2b9c28e8ac48e2f1c5c283850d15c91c5e56f850b15d918661728ffe8afb20242be45f3809e00ac213837b08e9121e35f871d2346121a2c6c32906b9114e76f8ed705c23aea1f6c83929cd0b7e16f918b031e065478342df9eda3c5c0d08fc8820b04147b88f1b03423f320b2c0df250104160b28189031e3d8a059d0ed0e2e19c44f1406d82e2074201cc0b30c3202cc01c94df00da04140b881770ffd0416059806d0072537c082858d02f205cc0e8410580da02cc92b85eb0bde4d2436480390dfa0b7c1ab81052712060a082c46508aa4944346810503050b7e1b1934880db02cc01c806d02ee4b2431f93e106e10b560b88c9c80db02cc92b85eb0d9200e437e806d08be05e41b886eb139501b601c94df0166053403682d501f2044c92b85f10bc21bf42f586c904be4d2492c87912c1e119422a868d0652114a16ac18300db362c059925724b217c42f086fd00721b242f5825f2592118c23284550d1a0b2416a82df0be5018e44494a080734c0401c806d07da05d403180b30fff16340e8472f87aa446a036c0b30c320fb431f94a700d913fe0cc81951c6901b605992570bc2583c2f585ef259200e43648f5b26920fb403186fd0c7e01b4049835722be0f5437391e7020e40a4b30925124d901b6177887309fe345c3f9855f099e1334499806c8c8305d464e43ed81660fb430cd2c90c310fb64e28063807202cc03183630e5e4d24338867f02f64b84255406381664b2430c803901c20544059925703fe4d2431f900302da362c2668357249e370c7c58f4b0c82018c10e916e87cf0f9c1f690a6807302cc96480390c3318fc9f845c19e363f340d58e568b1b4674926911489b30a2c04e43a5819e034481c4257882e244a128c3a5203900e6059934904ae53241288a87259249641d984d90c7e101c1b181ff06ae0d7c37e86c900721704715858d1c9238947488dd11676441c16382431e2610dc19c82e3221238546ef8309127916362c68e248b830f349658b4324da1a9c2ba458da0a20b8c70844d981664d241288363030d094612889c488a718fc203845288a304d409d8ed884af05fc128c0391b15074668b8cad02cb3c2c0ca8f92807302cc9a481650d52495c2f586c90dfa00e41ab818708a21444082868c807302cc92b85e102ca4d2487086c90d5217ac37e81070c7e101c26684cf0bde17c419f9259259205bc9288e9d06ae07041b1816929a2097c2db821d1d6e10dc166803882cb05fc0c280b324ae4c042f784510a0618fc20384cd099e10d4964934924b21b2437e939b1d3a0d5c0e08363231a240c7ec40b3816605940a68f5682cb095c059817104ae02cc9c4825702ca44743c841658c7e094437e825701661b243ff858d0c321364394845508ca05cc07c85470b8213e42b994dd225254ec2fe816503a23cc412047ff82e643ba2e0c0b308c6095c26c854709f211541d983850b1a133431f85c100d21ca412884650d9205cc37e8619136a05843ff868c82cb059484e45f39112289c51189fd145e1e8c4f6458d8166094437e86c908aa29c412b84d9065205cc94684cd299a055c31f816b0b1a0a749f6911d21f23aa478945c7adfa3eaa2c6c0b304ae05ac4e244d98dda094426680b308aa119423186c90dfa18fc8fd872d0bc217ac34682d523ce0da216ac5b725661632128c0b3029a095c31f86ed04a21ca416a84d90bc617d4b9f8cf12e6a5d0c12e44d984ae02cc31f825105aa133422a84650d92053437e868d05be09648f394dd12c50b7e10e93ca85ab095c059845508ca118c36480f90dfa29c4973832929a5094637684cd08aa119436486fd23f61cb42f085f10bd61a3412882df23ce524a128c46508c603e497395d129a502ce12b8f4102ea0b5425589390c7e095c16a83d51e82024c37e80b32ba6446c128954d23f618dc3678ce50d5e13e42f9902906521182059c2d504ae3d0404984d9053202ca26cc2d504ae3d0431f809312721bf426c85c727e21abc30a86cf020e414c7ce4f419e820b545254fd19e5e064c8194fbf8f222bba7c1c28d0f211b8606380cd1bad0e9617c8f5285ab18fc1ea86ed05aa2cec8838cb7074a4474ab343a584ae1bf431f83d505aa134ca3b8cb70dc21bb41d287290a8e0dc427c91248dc3095c37084f30a8d1b861ea82d5196e061a229cf831e250e96376836a820b04141d242d59f7e0d5c39486c904ae1bf437383d50a8e13dc279893908ea041c370845305aa160c0e88dee9f7f1bb41b586ed099e1b24b3c82570dfa13dc8fd83d50c7e57440e08369044246327c1c6411e993d0612b854709e6061a3d1c34d0f453c4e7df8fc09e072cac05b8a7e9da33e9478d82f91f3133ae09681371e6d15ae34d856a91ff23fc6754e3d825e04ec79b4e2d85fe0be482748d99e923ca417a8f3684af236412b84aa90e721cc716818b1da138b671e81891c59095e46c91071e0644747898b3b260202fc31f82c722d607fc37e891b0e520f54269814d02fe094412b4f139e062364a7c83709e0723646c5495192a23c0c71e81a91f0525464a8918f1c5925460d1819d1e81095e0c0817f0a2e02bc12b84f112a1362e1ea8cb691b32364288854692073e2c8d080d71ae6087444482e31b15236646c818129be240a46cc8d9149705447ab48d9a602) (ReplayFast.packedGroup 6 0x40f2428ce0d0486029c04287911d1520e611a96ba86433f241908355211e4c448604321830e370c8c2891285bf08dc16f94df130e15346e383212ea628ac606833d1f523cf40c9906906aa560455344e19cf23d1c0c88fb2864308dc16f81710726537c0af832087271c041aa82af258e0d9c12c9111221a33b4a404321818215342e042df846e261c2a682df030e46143f98b3b23824b1c6e142df846e261c2a68dc705be0c84521833d192e33341c9835526222d641a891ae8727371c521833d18ee333464b86bf1956055c38b8c8b26e50c8611b82df030e15348e092c71b86056c8c48075024a170216fc187046e261c2a680b1230a1fcc8e092c705634a042e042379b8e1c8411b81810a9a0ac47bf8fa929be062479e42b1846e06042a682b129be0b7a158cdc70a9a08dc1588b6f0672299c27042b183060604a6d915121d908de6e382370562153415d8d5920fa5d4c5b782cd16de055c1a590db121508de15882bb0a9a371c11b87f320fa42d489083931072598477a80ff088a3d7c84c847d29ea428a11bc2b10576055c2a68dc7046e214483e8c092ea60c845b748518576055c27090ba907303e4b5490e889c35d4c5b782cd06960ce448542378582184411b86af20a50e4e64b8339172d0ac66e3854d0562101c390908121660df6309833918190ac66e3854d02ae0df41588d590e420e4c2d790792b22057483e839b191241b41d684410b4a41c46328c31074631ca158c8390c220b04b3b83710b4a0c5c1ae863523960ac44d44393981631e495a8c7710a22e321bec1570a9a371c2128bfb0e42356483c8fa9027a0df435792b708e24ab41c9817129be044483889551bf23cf43f58baa86fb494439084e106fa302a390ca19193214f462a44e19eda16e4a67437d9ab213846ac837d0e412fee928959105824444219817117f6509c2374e539cee394c7d8516b8dde1a9ca145129aa520c5c0894bb196de303c2068b1c89c313845d8437d86960df2485ccab1216325a6acd129067a3562894ca65066e2eba1cec39d073601fca5e437d8d6a0df2428c851224331dc19c8b8ca1df094c8fe50a5a16e3d8423e90a4a1db4edc0e84f199ede067c78c4f418caa0b047a050e9a9be244a854c67f08d9210616086111082097c9f5823303c908de11b901b08e1429e03b8408a0a71844863942708de08de0b880f904be08dc0b44bbb9776414a84ec425054910e621c96d2a0a74cac5904bbb86a22c8257dcbbb15f54146286835a95a70a8c5695003ae9230b27ffc0e523112b6e7ff84b709622b6a7ffcacf096a2b1a7fec23b06aa47fa436c6b5096e21b27ecc3cb078a0e124bcc60b12f13f0e0fb82949f7b0d2c1a88b109f770b041b84f8f96f25b8c6144dc78a9a154a382cdc706960cf43824dc78696371a7adc69126fd371e1a98a9a99431ad4a0986da90ef372c6e3855d1a8d15462a8887686430b341904c8980f201f4089896a98d7328463584b50962322278bcf171ff9154e2a98f5a9edb1aa495b487790ee3db42ab8559215121de7e18fc90aaa3ef22a8c55110ed3db6857856121693d6e7e590b70aae42ea7a5c4251e8b153427e4f31a11a15747da4f17ae4a3f1c2ad8fc090ef3d1443b8fc48aa73c5c79845518a9e154c2a88fba9e8b15742af90aa9e8303944ee4f319f9a157485c4f178a9e154c7e34f0b9caa06a478c4f078bce17bc32c4efd881a2c6a5ddc34b17750d06559834116f53b7e31883d50b853b5e296834b1da935be28f85071add3b56a1090e9271935be20b8d6e9d7f18ccad44ebb9ebe581c7c747559fbe431c07f87549d532a942848ab094cf056465544e1999a13845334721975e285ca8a8b8086fb1c8443290e70e6e0df4441942114c90df61be8bae89c31a4430582cd0456138273bcea90326064473b4ea99e8a065c7184df981a603346fc4e9d829a0f3423184da9d230d1c44f4e5f8d6a1a5cb2495729c935cac63b4e398a865572715d0931f6a1564844470b8a4214ac62344e58e1a139438545ed8a0e17b23d6c0b70f592eee1a98a9695f72eec1a38afa9c4b141c65a4e238a1231c270ac775224109f6458827c87db14441f6428985124452708d351181d345e17b8ed8850f0a1c13f859e9a2b5ca468a8fc10aa642ca68ac5510abe3f32674c6032379244e76a89131ebe06447454ce58c0654ac4744cad834a393254ec343069e2a723d0c7a104d209b472e4c4d989a32b40cf81a31c6932b672281a91e15313673d8f49033a3e224c6cefd131930be6178c0a84af056412b45ed8a3a17b222ec45d2c5d1c463888b439686372a2e0c5c109ff13fcb504b51a1223d840d48e8c968726d43f9400181a2000231dc61f0c752cee72490508ef3141c3bc4ae782ae32b2565c3451a2916163298584958b14b45a8483b8a1220ea4ecc60513b1288e301880293c704b475f41db840a076a0fdc21103f50dce0628372936f188ca0a4627869a56922efc62f0bbd0fbe31383ee934b1a74674499f8da626924c6ce5f1c46067c71c497f9f323ca40c88e5c86430d2c190493d86a60d2c54e4913832a066471847ff8ffe58e2481c7f31b9523f6b1c852d18990c864c683208e2f1c5c5658ad10a122b221bfc6cd0b6e0dfc47e47c78f8e25fc4db850b133d186677c861920cd23f6a3d84ac9073302c47e8c789013)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x368c6d380350bea178c2bb825f03ce35e46cb831719a2359c6a591cf008a33e469d8d350e925264132826b0492059466b47ed801e05fc6c680e50bea526c18a83170bc6096c6ea806b1352101a007ce231b4e36d40078d410fda222c6cf8bd90882111c685488b9c46369c49989b50daa178c680960f01de1fcc6818dc08fdb003c8678e230daa37640ff87f2801f388c3f681ff001e45d46a1400f83fe05d466e94ad1266003c6ac47ed8daa17ac2fa86890fda07fc1af9195291a561c6848cc511160abc6ac4af3893a049a3f6cd372eaa36d436a948d044651dcb9f8cd11286526ca048af30fd934de5108d3d01ae34da69fc04911fd34d66d68da69a5f03e4341811302e61d4a694cd33040a34d2686cd39027a364266ecdb50daa369c6c88d8f19ba36946834d039aca3432662cda71b22341ca4f8d288fdb368c36a8da7006a474c61c87ed1a7e33146974af39b4e352c6b88af31a0533ce023804119e536d66d383bd077e36d26d1d4a52955367e36a8da71b8236dc6868da519c533166d383871989342636a8da71b3e3424a4f8d2a92fb369c1c394911af225f46d14d63843a5cc26aacd63040a35526a5c20b040e352a899c4ab046d44be03580692e09428e31990a2a2433d7474481a92119091e7038ff9048e40ca884c42525c23d1a473c3e511cd43d68448561211926463488990a1db1934b6448d991b20bdc80650e9826204ec78d50db869a0d1c5854cb18c6632c271fd2ff1641109e21384709c071bfc89a4a199c7e380a0c6ca19032e063472247afa21a096488887af03c93d965418a7b096a29fa79cc3c123593c3e074912e9dff3ce477f8f651e1d0d261a48f8c9c5b40647168f48a18312d45e15083a0fe41ec2ad90769efb01f48414eff8326063477f4f399f4e3ce40c48f7ca1474fec32c4dad876e0efc6d64c89991242327c7cf8f18592b4e97a83cf08dd25f6569834b12f9423e2638154a0f3151ca99854aa0db45248a7505391520d02817c423298e269e4d384a680df444c0374ef199d63bc2808c031006a3b9a806c2ff201140063708e251bd53f8e2118fad22ee12927ecc679084655948a14fcf8c5a09d23d0c7a1206640041388e609cdb1b34a9484a89b5317a46d447ffa0fa39b43ff4f6bad5a3c1a24ac49b092a3daa236c4a9078611b27e1c59d04010e6e231839a92eb129c7d6868b12e92d7e35a86c116bd3ec6105820f040e3f3a7d7c14b267110be7ec8408821310bc169810892e3129402789709f5b19c433b84a696bf1af45af4dd99b4e3434696949f1b81112e6ec859d08953b3e4cd8200966b2cd45c445ad8996132404045ab8b5616b275ac3fb13fd37c66f88eb505c23b3a7c3d48123293e1610e81e09eff08548a9463d8b2e18f27b8cad1150a025c54d4f6b879240327a3c42508e12d868848b609a4f45cc2e68d2697872f0c1fd8bee9323295c8c08a22906344cc4c888450b9a20c23fac7f523c53d0e2038f1689ab1354bad4c85846a59dc869816d2d75116634b845891cf0ee44734ad3990a2b4c526457d8c0215f21d8c02907613d0636388929963183432c4caf995e168c65844d5867e135264fd6df146531a65e7840d162907de1cf81f6968f327c5a38c68847308e47e14c61add62f5236cc6910db130de0a29406966b318459a8c369e7b2fc42068b1883ef18e40fb859e8fbf1f7caff493b870224ea179d5f305e61bc278cc6810ddd245643388652c7e24521f7c3a307dd1d4e33e87529e2b10549eb4cb38d3a32ca76fcedf0cb13c1636382cf22cd3bee31a82b32b5114be2978c509d33073c94b4cbd9986168c65e4ccda4fe085a485cccd12163eca73bca671ece06b477d49db93b64eaa73ac08524f538fe104820f2001389637080c51cad07260e493c89b0b083c0648d849c4719d4343974f1b4d37661e494c1042d320e641850d1c49028e11f80a2930b26142804c87990e12dcb6a4c87a836321a3a9c6750d121a1c3a94b93949e388a04fc09f1bb12e2e5c984b5171538be87a8fac9c472f5425b8bf09907388c641485190a23dac7d7819f1e29195632a8e2f1e86067473a4e2f833e068c7174bab975638fa719ce771932067c719434986923dc2728cced046252123c5c20f0f152eae1f98baa9c7f0fcc7e345b18b6616c4040432186423ebc1908f6b03463942046c087011a375a32ace3f1f0a06a4782464f935a1954327952e9cf341ec83082e31de539de0d18c989bf33be48408dd385c6419a6e3c2490e9a17e2666c90b1e31326673c8f87033a3d1a493c927129d322e2d78840991342242ad909098f30f3c10b4c77819e03246e949278a1a249a639c13302723a62632d02f1cde09ac8084c3198620634b864c319f0e065c721490b921630c262ac2b92a8130c67fb8f0903363c025fdc60318111b8e37486e30d192eae7e685551f81299e0d081a71e21293e25a84b117c128667b88e5703463ed2489c64f1e81242e0c681891e8d214698d8fe286430c847c2818b1ce90c860c681971c7d0b7e84981931ec508de6e3823703fe302c95a8bd9299608de11b82df130e0aea16fc2370a9a0b7c19881810306537c6e181d085bf08dc2a68dc705be42d47e4813d064205c4a6f8e0d1ebe03340de876d240621441aa8193211d21467e48e0d019a537c7af907d10a2293c87482492a82) (ReplayFast.packedGroup 6 0x340e42a91c89a0314c42e84cfd8ade1b0c78a891899f308bc36181f1242533d630782b906b2472c6e296b48fcf1fe439d87e7291e15940c491d099e7046c7ae88ad230a048c7e38f8d19e3062c7444cef97fa0fec5e24ce986ca2bba240c6bf241e14c420c8480852b36a414a4ce3842a417266fc36b150e0dc2158c2b10209242e8498fb5032a3d22402c607182519f648588050cf9337611a927102ea59ba630cc6116d5263e308898e99b32db477e8bfe97f3181c5fc461d907205d430e4cd7962e10345b4442da2d20f14a9391d50859177635d92a4802b056434d82cd06721c3c00a88530bba5992668c64b0ddd11de29c8476999b187c23b48518d8e2142665d53706e1327e64f8a0c87df1b0c1f74c6998d22d9a147d23d051e0a2a65cc0ff239e49d48ac4cad82ca1702007c00f1c05324600790ec986f003c61b46e3801e1b8a327c00f0c9d244e007891298db003c8924755801e1d5226cc00f09b130c600794068b37003c2cd4993801e264a5a1c00f1bdd0a2e007828a94cf003c65c49dd801e27724e5c00f1395192e007864a9443003ca304395801e0e524eac00f19952716007963c8943003c2504167801e059a4ddc00f2b0926e6007952c812b003c04a4107801e041a4dac00f280911860078460813b003c04e43e9801e0fa24d1c00f2289263e00791388bfb003c2fe468d801e1a324c4c53711e521462b7935312210c86190812310a12616274935b18691ce639c96d292fb07c44bf4915922a443a4b3c129024e007c03a80bc92b71f6419a493d9e6a12a249cc11b03e23c92499d5ed2bb124be103820b1fa5249e8c28aee92070b2c3d1461dab1a0b0411a8f8706e1164e590840d16e90bce3488a5710b21f74379861d05e6164a47fc61f205a23a2448c53919d109f688a800f01ba09f2445c71b127921de64e919d22c519f6485867d1cee3fdc780481796660c3462f4805833639da3f6c7ed100a069c0cd81af1c6d20163f68c311ede068c72a47ed8fda20146568f66900b063c0cc8e3a8fdb30c47d947d98cf23c623e3c00f0dd2192a0c6c33f03191d4e29292348e23206466646dd82ae38ca343c985238903f607e91288ae70b2c2b94683860e3bc233ec18f14cd19d60528e248beb0b3c40245eb899258b21b9c527261908e631c8238808301041b945e38d8e263a188c6bb0621174e01788168ba30e2cb20437f8d420dfa2b9c34f0db915c60188e628717174c2e8429382660e2a0f1cea9154d028605090cc82831aa46364057819e371a007c00f225e015c0a096ac80af078c34180570ea61c420f1c00f0bd615c42f185732eb2078a02bc057001e44ba0a0c00f2ea1015e1498d8d0526015c0bc83650281015e2f1867521be015a0a5c01f2ba5015e4dd8293001e17ac2b885732eb216f4bab948d0c7e0f240a595ab13aa5ce46ac8d391442015a2bbc0eb07a22622149c5e3001e17ac2b885730b7a1964b9683d3214d015e6da8d0d00ad078e32c85bc80af015c69481bd0ee21f242028d5480af369c01a806118721f642028d3c801f0a4c00780651026015a007c5f50bc6583c149800f03c619f40b590cf0aee10d4343894f192224ba343c293009e21dc2fa80491b4e36bc67a8db719c60dd46fa45778bea433c1498049009615da33ec5f500ae0a4c00c801700d6003c33e85eb0d0e24e40c28cb7204a0f5c91990d483c717d414980490096003c0bb816d1272433c3f981e28d130cec4ad45f580ae003c3f68179111605069d88d0480af0a4c0078da7070e1a1c2f186752d72015cb0781408aef1f1c0f1cd2d1a3e067467a41419a9a013c025892b1266249c4d14057852619f433a94870c7e1bbc0278d350096015c034800f1b4e17ac2fa86890ae2178c2bb816f02f205ec86f919511fe363412f81e306c21cb40a088911b2235ac6a78d071a36082c22288da912301a42bb857103c617d42f588910096015c0248705131a354c6958cdf0416371a47fc00f0bc619d4149867d290e1bbc2f583650cb10a4e007829311fe054401e800f11fe054414980e90bc619d486f8d6d2e5d23feba6800f029e33f4149c00f0526004c4b389b50526178cb07800f0bea23fc12d890302ee372c4448976920724e44814967801e0a4c00987ec91170d9400747ed801e1bb42f181790aee05ec2fa825f0ae2079c68242938cfa19d437782930bc6583c341875316850a4e00783650cfa19d400789b90b72178c6d383870bd61a1c2fa81792d7226ec0bd825f06c23344396829312f9003e4458d8d138a003c00c89672b82117c6e587ed1265271644593b1138a003c689888b138a003c1ea895519e12716376800e92cf222c9d88d971a1e0b9c6ab48ff8bd615c42f185730cb2358a445c9c5001d21de6d383b7077a36aa3f6cd470abe36ea0bed3010b81052e6798cef1ac1003eba6800f029634bc0be87ed030505f6007887702fa052c4b3888b0a6a03dc06f88fe92cf012c69f488b8a6a037c4b34877801e052c69787ed2936523489688771a66336469c824b145521de3f6949b225a178c33a90df0bea1a248ca948d1b6a369c01a8a2119a235646ad8d0d1a9e01141028c388fdb003c34185e302fa1d4c867960f1205003e00788770fda222c0c3400f801e351a662c06b00ca1022007c5710ae6003c1e992730c7e363451087ed02ea)) (q (ReplayFast.packedGroup 6 0x579c4a19569004a04843098f12812b0d8c1ab835906be1b3c31b92c9222a1bf40a5826108960f24aa683eb0b0e31b404a913b070258841ef4587a592115c99b95091d5d115e2e396f712fe0be41708f2287d70f2437e824f1442162489d8b43093a184c439426186c60d640a586cf0c6e4b2488a83570dfa55a42cf80250466507c2fe826108ae01f4090864105aa0faa22bc359283e08cc13086fd0bfa00940108029057e0d5c1b18f212a9a19dc2c395c50b36044422b901a8cef40a4357867709e20f7a33bc3eb2b823c5c5b743ebacc213e40c0414b87a64fb205ac7df2d3902ce1ab80b30d9e2dcc36886b30ce20d7c1ac8363067e02d41608713143e2ef454d8b9f044e07c4314811b08fe1e0c90e92a4816b0d5c05986cf16e6448c1ac8363067e052c05a8277a22616f205ac29d153625f405a8276829702cc368867106b20d5c093871926fa2de2059c35906ae0a7419f814b25922dcc059911310f102ce1ab814b25922dcc39585ef0bc20cfc1b18359060a1f5c3f3829d114a02cc86f90e10a0a19dc49591cf024e140c48a84af0fea0fac61747f595324d0c5c243eb8d8a260c1f58a8b25122e0a1f5c6c50ade0fac2958ba305961fd24c1cb8f1722296c5be4915885a2452495c14725da24565d58c2e914b2dcc43cca9b26862e1a0a5c36306ae0d641af83050fae1f9c99b86fd0e5221e445285130296185c3aa817f18da094c48a92ed0c263ada48acdbd0241052e99b8719239e052c09048a594c6265243cc35716f11f9e99b82c1058a1f9c5bc4855a30a0602426c1290297052c0bf47e78c661bf430789dd28761d540bf47d786ae2ddc1b1835906be44543c647d5993a0b0c16282c10c6e4b2437e8fdf218e027cab485a10ca632442d389431686264c89d86b1021e423a3c6c30d2ded1d4e1ac9114860b0d641ab83630096012402694dd060a2dcc453897d11a90c161af835906c60cfc3a983050f1a07fc19c88fa8f1b5374182806900d61e3447d91130b851e36035833b10f23eec88d4305a9ba1f5419c806500d21f5c18288cd1192025c3c688b28faf019403489cd13a2025c4c1878d8d5a1c4c9be82c6860b08bc16786c503e218a423f87830f024874873830522560134024878c8fab0b3ca6e804d009207fc19c89d1119a1b140f88629045e11fc3c18781243a439c182912b0f1b1e340ce8e468ea7012c1b180490b8d1c2640c927f12a91afeaae85190d921bf453989eb0b5e0b2c362833d152a47f42b581d9151a48bc40786a9103230c22f6c7091861178e2f1833d067228522f1cba7066e297a23fc36b06e20cfc912447b88fe11ec7ae4531936a04a228acbd9256a336a259c6cd13a912165c6850b17410e2e1c5891486ef15bc2b68cbc85230b04ad583712906210208cc03702321454617851317ae146c5f086b9149e14148898bdb2c6e1f9c4264119806e14546178a4f0c7e144c08c8bff1e5a17b45e741198a2a30bc28980370232148c28d8bc4823300dc28a8c2f02321ae48e488430fae4e4a08cc0370a2a30bc2898b1b0d7224ac42691c8800707fc01b86bf096614c40018be10d5a430c9298c0b0e2628cc60a852518465c548e640038d7e000c62087132d0a50ecb01868f0a0a2f5c16584191a01000e00184b5023230bc86194171455000e35f8003023214948e688670fba116208ccc2f24a63012001c61f0d7e0a44452860121ae1dd4b1b85251096210c3fe87d7194619141de80d7041610043ea87c100060e2408c837706ea1212298cb23162e1ab49298b1d0e262c7c29284b50eea2c82259c1ff006e1afc2988b230966178c58d924128762c7c590963710aa2a8a2f1c03703fe14c459184b30d2a10d435f86f5185e12ac6ed8d6f05ae41ea298c43503fe00dc513875313e614c421a86f5222631f46178c15059612c42b685e28ea707fc3a98c2328762ffa3a9c1ff0e3600dc20682d9287630bc25585490ea50b665ba893f05b22ff2551d6972569289e01b843503fe289c5278c2e944f00dc30f8de0925712c428387e691c3055c3bc4845908a31d2465c3512ac24cf2333cffd239626b46ce4301a66e327201bc03703fe2fc4180936b23323182180c03703fe2fa45fa852d06022fbca1d96030a9212ac5c990b886032fd401b81ff17e22fa4296969110ce0c045f58b1917e214b4b488e9f10cd0c063ee86b524a647245ea403b8a5a0d2c19c86671106214c43290e4806f2fcc58c803700762fd4180834316d64784431c547237d0c0658c803717e600ec5fa911d17e21aec18682cb0d3a218c5b5833911061e7c18081eb1196289c305964e90c72fcc5f4911d17e2478411d8be710c614245f788e1118500ee58c8be91a0e0d443608b6b23c200ec198403796322fcc5f48aa3069a00dc5fa852d1a0e55cc360958116d62194513873712562f9c2a48509265242ec461815717de49c441c8db91b8605ec573492b9256058c2a689a08077055c9948be6806f2c64551834d17e600dc5f7860300762dac1ab92ef15462c648fd8bed04024c5a01bcbf31a122c64551834d17d200dc5f8830d20d6412c9ce835720da3eac5b5907b0aba227a684c339067a2dac5138357190900de5518bf30b5e275c5f5803716d5201e28488069a0f2c6479e81ff12a62fca177c1830302370c99b82ee9a0b1b3435484230d19) (q (ReplayFast.packedGroup 6 0x2c84144831100724a7c65c85c087030a9c114809506b20fc4216965107022c82216d11516822cac78189c088434bb421643f186b24454153836307d60fc494f841fa97217021f8c2990956204c2888d1487d745345d542a7845202541ac8363067e150c1538b2107bf00e4188438183ae29fa188c29d229a0c4453f8a6116550c4619c8e9485e71c0ca1582f307020cec74a42a786b2445439382290e060254182835f06ae0a7419f82c1054e16bc384897923fa0bcc188838193d24144500431184560ceca10890d0f6614343bd824d16710bce5028f0316a6356472c42a785820d6488a8229012a0a9c5028f03067639c2153c359012a08a488a82c106c6150c1538b31165227fc25a82f2854f0b041ac91150a8608a404a8363054e27a47b282f3867641ec98085c6854f025411482c1053a0cfc117931f0f02439c39b866113f908a611482a728762c92153c359012a08a419f82a70e265a1433886ad0a0a2c6c8d5851906221fec8fb82f314e90c460ac935b162d0bce117815924910a9e04a8359150a08a41608a09169e0a7419b8909166508a604a8359053a0cfc590822903fe2a141178623166602dc98f87870e7a1f444198b5916c214ac116c3f10b9a191a114c22916b246646174229964202541af8359053a0cfc11485cf0b921734300822d150a2ccc5b0852b016e4c7cad083f0845b444c58f4229853a08a4590822d22262cb4540862f016e0fec430422d96422a145998b61045e188c98f917d0c9108a6590829d04522a1411786230c8a20a43bf96e484532c841148a830c460a74116910b0c9108b6541822f053a20a43bf931f166108a65908229045a29ec7b280390d7241ec83082e121ad08b62bc8a772206150c53e90ff233229e2114c29d0c461914414877f053a08bc98f8b14812b0d5c04a8b0081671bbc3479182812b0d7c1ac835706c60cfc04a81ff016608a41538789053a44549f682f3045a203c18889eb142e546c507431186222a4c6ac8bd91702089ca9c8ba12c42150c94f863719722cea188c33d1d2a41dc7d5855921021d042e342f3952e286c9138b82845b1b2414e822c854f02540ff835706b202cc1148bb915362ebc3c4911527da546c5c3422981660254182835f06b20d5c1b1833f057a0afc0ff86c9045216b440786ef229a1a3c35382a717722eb45c88bb30a1a2f2474a82e10cf50a9e8a6829d054e2dbc5d58f170a8614141798a9b2be22a2a179c62323062e1c91b8ba6845307fc364829d045208b601c86ef0d1e1aa4353822d054f0a745ca8a8d17b2188c8c18505229a3c5a116c22d151e2e7c5cb8623029508b6363811b082a08b45d78a9317521bcc30182cb0ada224c3bb879b104a21645b9879f0fc219cc96483030d3e15ec28c82e12506120a116c3730fca1f843fe87372d962a6c5da8623054d08a60ff8a9717722eb45cd82cb0de61b1c11686ef0d521a9c114422d82361b1c0ff8bb90de60f543d2896316e620642d1822997222ecc1b984150f361f820a5c50d230502d69648637208902ce1608305012a16bc8fe835706b20d7c2d28b7322461b2438482c3058a07fc37e80b50b7208a499b80b31cda22fc0a583ae84530b1404a830506be26a436486ef06c61cfc04a835f06ae0d8c1ac85a516e6448c16081ff067e04540e78e3905961e9454d86bf1521073e8c2884c816b07fc2d69301016702cc05a833d15362ed45cf81f103b2046c78e40b585961b142b789eb143e284c50889110de61054b35879e816748bc05981d913d624e450940b3961a2e6408d8f24812b0d7c1ac835706c602cc04a82c1016a2dcc11481cf0d9e18cc2cf92c9222a1c0cb28849d0fa908a637e93ab2c8e00a401082292ca20f7c6484229804a4b2431981290a8e21dc329800e839f1b3c31986fd0b3e23c42d383ad02972cfc64840b5812a0b041af835906ae0d8c0a580b50b1e448c1af835906ae0bcc544414b8ade025416080b30de60d641ab83630dfa0a7419f9651285e44540e7851900a6052c3488381114627ac5458a910c160f6428488f30e0e456c42d885910a619b4210841f2bd648743ee91bb045a08a418884e9001a055c3ab8c9d021a4cdc24e8d811dde244c0bf43818b1e448c1af82f383e20c34804414b953228745c2814b1749073e5498a1717022e840a5c2270c16177a05aca99143a2e740f88629044e11fc3c1921d0596244204ac0b306be0d641ab8363012a2dcc0a5829d016a44542e09337039e14ac6fc42619ba63be205acbad181602d454941cf95162e145c180b58c0602d20a5c09506b2052c3c4911a82970d8c1ab835906be0c14059809522461ca43938407029644540e7422183e23dd20e7cb73039e049c03e911a839f25fc7688f1303e22a645498a97151e157c179414b96e61bf4b109115029625fc0f88a9915262a5c5458a910d22159a0a5d11516e616f488d861500fa1d540908ec3136a07c43478a93152e2a2c2b38a90812b0d8c1ab835906be02cc31b92c9222a02543c487192a6e052c0e793ab2c8e00940908c9d001e3f7a0e7c6cf0c6e4b24381859f15e6425c2e396f712fe3b447898d5905f215847ae414baa9a1b3c31b92c90e0616042c2814b0b3e2bcc22b414b8d9e4b2437e93ab039e00943468121193a13dc7ef409584420d8c1ab8359222a0afc04a86150ca2) (ReplayFast.packedGroup 6 0x30d46298c3f18ae15b448b40b3813e150c050801103fe08a404a86f906b20a7419f80390166055c0be882f016a1ec461a8c53187e1f8c1b9417d95ba2b445768af90d8e0dcc20a85af0fc21e6c57840b5845e578441740b386c621da050c363013e1d4c04a83390229027e00881ff012a08a4167830506be0d641ab829d067e027c05080b3045e4d9c3d987b522ae1fe498f8c5302b22f64275960b0d8a14649648c4e8167025419f835706b20d7c18282290022027c0ff8aed012a02840ac833f06ae0d641af83050452004404f82cf17b22aec19c89e481430cfc1ab835906be0c1404a82290022027c56f8095067e0d5c1ac835f060a08a4008809f03fe32ac19f8305012a08a4008835706b20d7c04f8229012a0a7419f81eb1885027e0ff809f014202d40be80b303ae320a0bec1ff196a188c11781ff053a312c05b931f0a560fec3c3873d0fa220cc11640b3813e028405a80b303ae31c2059c6c9053a1a6c0be824d0c4600e4059424d859e1be46468415122e21442b68cae82fb0b3c34d8689045e1b2414e817d188e07ae19c843a82fb0a7431196cb0166216c26484cb22ae258c98f8a38816b07fc36482cf053a2b9438b8ac915c21a6cb65868910b227c43f182bf057a0dcc56a85ad1572188405940a183fe0a740ac852101421c5c05a8ad1130a2be420b87f714da1ff42e785d7274e2b0a05ac52102b20b3c98140a18a420564167822f26ce1ecc3da91570ff24c7c0be8a6d0cbe0a9c4c2409f83fe0b3c14e82c12aba16bc28c809f014208bc9b387b322ae4c7c05a817d8a12141c61a40b5859e4d9c3da87f90f66455c3bd822f02b247949ad85d522e207c42d28c7b1902291419c824c81430564167871701424c0c4fb40a1845626ac536841715a1027e16081ff013e2b9438b89f10d3a364a04fc1ff0582178c14e8273087616946224011812a08a4167835906c60a7419f81eb02fa004488983eb013e466461780a1233e14641ef82c12d0a141405a8421012e0c3463782e914811086216833714b90f7e0be836303d6004404f835f012a466461780a1233e14641f58229059e0a7419f84071e2e2f2428280b5061a2ffa05ac22f02b24d9c3d987b522ae1fe498f845681431b4439486370c660f7a04fc011233207ac0be801122261b441ac835706c61bf42108fdf0142276c05a809e88af4d6c5e0442186c6108499b8876884307ac0be801125ca0d8c04a86d1102630bc889835f02fe43bc210874110ed10868d58c8f02b233bc75b43eb86b20254008822923322a8404b8aae87bf10845d5409f8b7a0b0404f8c9080230d640f58011045202541af835706c60cfc600815907be2bf41f593ab1fbe0c347bd43eb86b2004419f836306ae0d7c1828095045207ac0be83df15fa3dc422b8aed15fa45341f584c70986255439743eb86be0d8c1f5445795da2bf436880b5229a0fae1868bc887bf0a74600822f059e4d9c3d99157263e2f420bec1eb0a8e05f2181c3030dae120a0bec36306b20254114801103d605f49648c2f233232ac5768c530f5a330a0bec547222a05f41f542fb85f646aa0f5c011045202541ac836307be1464393854303d6115c28784ab2876144c7a1445786b20254114801107be1464393854303d60d5c22b84ab168e321c6794457812a08a400883df0a860d8c19f851108ae08bc167829d08fe21dc0ab912b0f661ec48ab921d263e30fc62f84e98236177222bc36306b208a400885110ea60d7c57e847f0f1907ae1678c2f0a1e2bb46298c97045e18bc05b86270f46248c0f58cc302ae23c4a74441fa60252e494f43df8ea60f7c0088363080e115cb2a929f0a261444724841f1755115e2e0930108fe2eac28985111c910f7e1ac82c506c60ac4b2882c106c64cdc0e7431189e621da08ad63507be150c8404011822a004404a8229059e0d7c1ac8363053a0cfc1888505067223a4429910522ba0c7c2eb8eed19c90c4619c965508ae21dc0ab8cdf0621115eb2a8129024e007c03a80bb07bd0456008836308ae11fc1b180950452004422b8339067e141499b8115059e1a749b2879f0bba308c1609651039d11fe99b965510a9115e04a835906c6445419c85c68023025419c8229012a0c141ac835706c64454008442d95c610ec62440118dfa0cfc7d58e712c6a171c0c59081266e4c147c0872923ee03fc3aa885f2cc217fc00843df9f565664188cf81230a171a179c5210a120b3c1178a6d0cbe0a9e290850902b2402c89588530f6a1c1c3fc85cd23c908a604a8359067e08a415382f306220f7c160842d0a1214844d589fc885b29f4501860b2cbd0f7e59083df03ae29f21efc1d715061a442b38a7686230a9c114809506b20a741ef82c1169229fc502833b06210f7e114809506b20cfc59086032af229fa1c0c9b522c10bce1538229012a0d64179829d169229fc19c831192122caa179c6c9054e08a404a835906c60cfc17983df1642151c8d542f3854e08a404a830506be0d641ab8363067e203c88a82f31642180c1888381099613244b1842d0676280c4ff8a010a4223ca216ce711f560fc60c58f8085e7445440782c1058a0b0c2d785ad12f2332c179438186b244541148095060a0d8c19f863f0622132c26494b912c64fb42e38f1306763ad2153c229012a0d641b1833f054e4b241c0955d24ae)))) (q (q (ReplayFast.packedGroup 6 0x39f216ac1731d190a4e1168e5b065a01a400d81e1009a39740258e3504a6022410380d305260b5470d4293809638d40db804f1cfe162c73e83b711b6327422381751d1908b6116829285ab05c41744293852639f40268e5d040a00cc0258e35025e013c73f80530dc20b9c70d90e308ce10d40a384631d1a3a2423e855d222d0a4e0268e5d040a012c71a812f009e39fc02983b7045a375c370824b0fe108b61738e1b009606dc16a4147876e0eec73e84631d110196183801b00d2126472d81e100ca094c73882e31c3605dc1b8406580ca08b470d40659bae00bc026804b00f63974104804f1cfe38d4871806508be05e40b98e890cea0a4c72240659bae051c026804b00f638d409880651cae05ac7388e4501ea04743b092030bf2067c04483631cf50196034801b0932396c0f0804b060e06dc577837105820044032806b08220f5a174c1891c89051e0a3887100ce11e40258e35009e39fc23e8e8929b201ac032832d0b5e103a116c2e31ce1051e0258e35009e39fc23e8e8908f2013403d8e5d041204c4033806b028e1eac11684d70daa0c4a116c1470eb6012c71a8435045a4f3470d422d886a3a140258e35009e39fc23e8e89009a3974104813100a6118c73e822d0f7e00042778dd702ee395a0a3c04f1cfe3a141dc804d009601ec4378e351cba0824098805323a623ac1fe88dc8207082417c8e088117060c234817e811302247cd83ad1e5e010c0818f791fea067c0d080db206641041b088b1205604c40a3817702f237ec017827320720e9404582e90e9e1d1450c8eb31afd09ce91e83592a46152a045c1031ef202247cd814702ee37ec043808a828f3b2c0448f9b075a040c7978f79033e051c819410381123e6c1d68f2f020641040d58272820702247cd810304e75484730410381123e6c13980891f360eb479781a9224e40ac0988103086a0fcc086875b02da1d44a888dfa820702247cd9031075a3cbc0b58ecb0206551c73081a9224e0b8c815410381123e6c0df830f207610840b5842d1c9e0f3420f8479038205b46fd83ad1e5e3b2c0968103206e40e41dc95211cc2360c0d48041224e080c7eb8a18885b0c3c81d80891f3607040df816d1bf60eb4797816b1d9604b41f98103206e04343ad87510f8610b481c83a5077254449fb88db1cc240d4101804929c110b60448f9b061e51f481d430f81123e6c0b68dfb075a3cbc0b58ecb025a108481f83f3020640dc1dd847d0886357c25e810d0ab61d5c3ad90390ebe551c9ec8e61035232fc893830f20550fce04483f31f35040e0448f9b08420fcc081442181121daa081c0891f36040c81f80891f365484730816b1d961084221903b091a107a210c0891f360eb4797812d0269107e0448f9b086a3a9c7274405804253c2200c59714a50ec61e48fc30b3a0ec21f9c3ad1e5e03d407882731ef10fb625186af07850fae36686ef21921df21d6c3ad266e3b2c0a3c1b7101a051c81543ad86ee3de40a18121003e40cc0e081a3017a39821bbc143239d0c4612c910d22223942139c16b1d9504d69e09510820705b46fd408b874a02a2044c1b702063fb47a68f2f032a4104aa3903905d2026413981351af635dc188903f1ea20ddc0de8dfb0eda1dc490187c926be02a420084050c0a022c04495ef0c42465a188c103036e3fb40b98ecb20620c441d6843507be57f417393af1fb50f7e0a986ed2aa50eb618881b702063d347f68f2f032a4104aa39039013209cc09a80f1279a1d643b681bd0ac240ec0a986ed212e117481b940120690dde08181b7276e3d32188c1b702063fb41bb8311205606dc0818fed1e9a551c7a8903f02e6051c7654377806200bc76581711bf50c460818f2f032a41040db8f4d1fda026413981352a8e40e417480431fa230e47c18a1885d30f041dc83bd207640dc81a848d2559040e08190410332063c7308f79036e0af607f927519bd040e08181b724ea0dc2153c3cb2a69051e1719030820703fc7bc818b1cc203dc7658103020203bc00f8027028e40ec6be80bd00f201d406f90390ac20f040938479093e357c21a95fd073229c461741478e82051a139c0c30179051e0a39041031e473c7bc4135825e04d479793371d9509364ee860d2aa108b673e8e85077a4fda114d4b907e507ae2b0905e83af15642ab9056839f06dc78985612c4d05f6169815b24e1045615189b6816b058c1f640b3888612ea050c6390b31027e090902e812b0444847407b9cba0be471a401184520254182835f06b20d8c19f80110d9201ec40786a9103249fc3848127139e44dc4b1803903fe0a7404f854715ce2cec19b80a0813f0a7404f887702ae028419d8114814328ec05a89f4813f0a7462e8af9016a055c43b407b8142004404f875303fe08a404a830506be0d641b1829d067e01ec964955d24ae17bc30d80b3083e2b9c59d817d15f20cdc01c89f70992132c4b1417d816a20bc62d87b303e25bba059d529229a140c5d5815715da4884661407b80221b2404f835906c61bf4394854301664cdc2f68129024e1a9c013802500fa01ec1d689db26820b040e740b3813e150c050801103fe08a404a835f06b20d8c19f80b3229a05f40eb8c9682fb1b242a186ef0d1e1a9c0be914d059e1be414e86c703ae2f645768377082a08bc98f873d0cdd075e1888f1682fb) (ReplayFast.packedGroup 6 0x6a4784404b832a3932024cf29203a11f4810401d8d361434436401ba2021c7200cc52d2b01005e0988102801b331400d893f002e012402583d7001a1704ba38c9c801b005c00c83d700920034026804b02de05e40bd8c4d1f160d841b18a191ae60224675801d00920034065804d12c222bc1ff826b017237da00ec0b707f622ea00cc3d700920034027804b003205bc6268f8b06c23b7400e832d04a20be4287401d9fd2258200cc049009617045778c9d06aa120a00bc01b009a0124a6e801d00ce005c927896900d622bc46e800d03e206ac813401780d20074a6e804d0032005c0248969001a01ac0ce88dd0236256491f90d5044222ba035c8dd29ba25a4026804b1e923ca41ac81f1115d019e00d801d009e0124006832d03ea094403380b706c20d6467b850e80d30d5c0b3801d00d601a445d9187115d01a60358357003a53740248069135e25a405b83fb1ce501a61ab8069003a013498b406b86ae059c034801d29ba01344e49317118901a61ab88f5003a059c450804911ba02dc76e8e72803b0074024834d0af6237200ec33f003a059c03488c9118a22bc03588b5118e223445b88b311761a8c2b381ff119901ae19f801d02ce22bca6e88c10092012c47688b702c63132034d4dd00d201ac36a85c482cf0a6c43e8166803b0074102826f06862282137c01d068e0816453834d11a9007619f94dd00d201aca2386c90b89006e00e826f0036126446e834d115d00fe626816f16a1006e00e9089009e42141dc8049001a032c026901900963d24137863f007e006c03482911dca00c4096840311ce1f4c1038205240602247fc951103c2094c7034291803a4224027908507720124006804b1e9209bc31f80cb08061f4c901819d2a223e240b88e0684a30124006804f00960942137c01d009e0124025800d00ce06a4128d6a71ea5019e84483e52109007600e8519009e01241f3401d80ce09bc00e94dd00d201ac1488250852b004432c429184de13ba00ec9e712e6514c00e426f80ce0a54137833f05220cb4024800d08d20c14044826b11550a4631985af0d922594303869908d25b5cad588dd115e241c44382cf05210cb6024800d009e013480e83e5203d09be033826f052b25cc024800d009a02dc0fa88d106c618d414a426f80d201aca6e82518022428a0fac049009e4a6c006804b1e2606441f28f5280cf12f40fa891f003b580c889832d00d600741cc801900ce044c024800d009e013401f804b04a2032c1f28d811ea6407484a8ffb025a03c41de82050e8e111426d90a084a30944024800d00ce013c034806b0c62215c18c84d70a1e09bc856425180d201ac2e141f5897a0124006833f009a012c48f91b510ce21943ee846d09ee16140fa825107ca3d6480f82f911f50946027804d0096094447d41f58d6a18ac37a8049001a013c026804b00d201ac2c085c30db218c442b826f07ca0f046d8901d04a20824477886f0c0e07d2137c04f009a012c84f8f59203e11f447141f580920034027804d007e012c06583e507c23d4c80e8251104204c413781f48b0b12f44a344f7867e46d4432873710ce1f7443486730c560124006804f0a1e13dc4f089bf248a16044e686312b560d7caca8897048a02222c0c06900d6163c2e144f78d6a13dc3488ca089ef20fc4e1446d80920034306846d239602dc466446d8c1a1684024800d08da472c05b88c088db183425e8049001a11b48e580b7119111b619f91b510ca1cdc27b846d009215ee05b800c88db1a44306871b239621d4236934489ef0cfc8da88670fba13da287d05b07ca415227bcefb0d221af4024800d00961b6c423970907ca3d6417c80b711410f9e1f3891e897b12f4277d453129d12f62d2833f097a219439b871b08da4b5c2d7893689d7106401b44bda3ba46d44b44499809a0124b3a44838032005c905447fad221ad4681446d8a0a0f5a234c63329ba012403482b906b249aa233c6e32671113e2a184c5089e3cd42888f6c88bf18849d343ed94924bc41f6846e88bb10ac37f86cd14e1115e0c19389030d10eeb1a9080885b0b3c8f8407380e62e2a148c33b05211086a08841fa4f21162208c23702d64272119c23326c618d49db82b38c220acca5781c704b5103e2528fad084656cc95143fd8276034c3cc43f38a22539c0b5846e813f3e947bd818f20cd01fe03c807d00fe027a1d6d0f51f690e367da8f691f110e2e211846c87031a8c20b86c105960e2a187c38109264c02149c4c500710a468f59242838b56ac1e996ad03820a420a3c51907060aea055c6a9099a31fc23793cf2a5101968cc851480b319c4854400d9ce2016472b800d02da0194734804b011b0d84626400d80b2395c0278e7f009a39740258e35003601a40298dd7005e0a4c0b58e45011a03d40a38e7d076e0dd4871843507121ef43e0800d0e9e071405593d31cb5051e0258e3500b2395c149816b1c8a375c0328e69009e39fc0268e5d00a6438c0a384631d1204cc1b280890492174a149ce1b05ce396c149858b06590a4e1738e5b065a39f40258e35025a03c402c8e5700ca39a40278e7f00d615e41168435088a3a2437694fe845b0e340864059809e39fc00d8069045a396c0f0832d048615e41498dd70dc2162c73e837500b2013c73f8e7d076e090c0258e35025e014c3f842e98b16)) (q (ReplayFast.packedGroup 6 0x11341c0859983fe2ffa1c0d6850a0a0bf429c859905fa07fc1c08b228b33105c35a92c110864722226c0650b360bf437a81ff1846166435a8695096e2ff420b8d6f1bb6141c96087db05b611322cdd19904ed0e0629c83808b3314e42968ca88b0f08fc0af91a68b0b0fec35e852928191456a6f93010252049c342847108de009c03e92f289cb142427244ff8a565a5224ac6a90a8e108c262880f0b4a192c24a84a889b310542b786c3194911fe32584a884b74cdc0bf422985664dac1148a630566185c868867926f908a653182b3222608a496f90d3279652040b790f684530acc8618a6304b6145411a937d06aa45b42a5863f0cf2465420388fd2b3a05bc7e6822909fd0b669ad827685670acc16c847f05660b645bd82d905665bb426c457d8c4215f223fc1ff18550b6653190c304ee430c38a825b05b2144c61782f116da43fc5b342f1812e2c6c04b90ff16290b6628990c30e2a30bc12d8bff023225044a28b77247e444c5578bcf03663052159c1ff05662ddc15982d917fe430c617834b02b21de413b42d9a186096c1598b370d4a1aac28a863f182a18045bb852d06961c9421c42b389b2096c86185150a5a11fa145cb571ade141c433866b25b9096e861825b0a2901ae0358fa11f3e15547d1425b85b2185c37d828b0e360b049be968511be19e466e825a85170b6414591130c660712145c6170df60b049be88df05fa096e1ae86350462472c12d93c905160aca16cc2f12186161c0ff8c2305e20b649b58c930a7a2e8a16cc1ff18460bc461396e105b10bc60ff8c2309b20bc4b7c453d812e2c82178c4d90a0e105c0ff82fd18461ad46ed851f16421a542e882c905e2238493844d9a18609da216c9a30225037e06f84d884ef000c31f827715422f0405b842d17c62f6420383fb1d0a370c88a92d521fa40e41518a24885b09dc550842d17ca14f401b8bc1000616641ab8b69162e2f642cc833f0c7e0fec295840705e6161485945998e0618fcb158bd9080e1fcc28b83fb216116162a18bd68a7b000c5ec847904ee2a845e0863f016e0fec203853b9d0a4e6c09187911db509de29d827717a914ee216923f17c909de2168be5223a0d64001863f0a7647ec13b453b978214f45ec8003178210b45f2911d17c22f8c348847900720d6431f83fb1726101c84396950a762da41a18b16885b10b45f086970006549458b442d83fe2f8c2168bd90a7600ec5b4442d83fe2f8c2168bdd0d7a1a745ec8be300061614442442d97b207fc5f180030b462f6c96b885b0ffa288c5e0400380de07fc5f08bdf00062f742cc8be505fa2da458b8343061a33d42168aa08b332c5c03781ff17c22f7c307800317ba10341a882cb061a2da433391f1154101be0378be30b32000c5ee8bdf162e166c1aa8aa103e2169c51286110582562c41c8bc10f264edcb6345a797be2c5c4eb8be500062f749d28bc08b372f645ef89d717ca2c5cab988650e6e32148758a248b332f645f18b690b362f5c28b87f3107605645f28f910b32461458b96ab17a9166e5b4806f17b22f8c0018bdd0b362f5401d8be5223a2c5c55089031781166e5ef806f17c638e45f2800317ba189435e89a480df2f645f18be100de16645f28cd717b2000c5ee8be317c201bc2cc8be50a5a4774432873710ce48740018bdd17be43ac5128839162e4edc7fe8573154116665ef86332a66588491f8b17067e0d5c5eb8aa105e62da2037cbd917c22f7c5ea84ab172601bc5f28b170b2f046c4568f5d1f8e04a40939449230a007c03a92051f1a02ec678406f8a4e000c5ee91dd10ce1f7422c8b1680072f7c5ec800317ca165c550806f0b422f6a2cbc5970a5a16945f086970bfe183c3088be3144a0cf4ac18b168b2f16945f0866719ad01be0018be50a5a16945f0862d26da21a4339806f0a5a0d4c31686b517c626943038f5b16d214ee282829b0fe501be0018be50b4e16945f086970b524dec6508a25060e0b041b8806f037e0c12001c0030da618c4490892517b25b5cb6785a116d258845508bc117b606cc5eb40038a76000c5f286cf17aa16945f08b1705961f34b6b96cf067e2da4550811b0bba1e7c873936f26ce2f8c2c3cc9317ad14ee512800317ca1b3c2d28be1162e1f34b6b833f16d216845348bda8007000c5f18bd5178216945f086970a7618ac8a3886910ca19cc39b85a117b6565465082e1248916162948bc08b034dc4336834b264515ee27b8da88aef1a5c35a970e8ac30b141f0431f859e0c7a2a2c5090d2220c2208c9a32ae100360068410815700340554535801a26f205ac00d0169143e006857689ef003467f44ef801a44ca213c00d084d135e00685aa897b00342d64499801a25d2241c00d0b6111b60068686846f003411b4469801a3e72222c00d13a510fe00688348867003421f4403801a21fa009c00d00250f9e006853487c300344d443d7801a26821ccc00d13390cce0068432865b0034a9e4305801a3482131c00d04c50a6e006898682c300340b0403d801a00f2148c00d12f509be006919084a300344b74221801a25b2102c00d12c507d6006895c83d7003441e41d7801a255a0b3c00d12a904560068332820700348a0402b801a00aa040c00d010102e6006854480d7075c0f5905880d32b6c55b90b480cf3d7478d85611eb1013e3028114809b) (q (ReplayFast.packedGroup 6 0x3441b294a1111250b42da839c819303247c080092102049407781791dc2412c1728ff3043a0f4c4c540ef819202440238009266e02667708f8120f6420404c907e81930244023907b001242040b58ee102de41fc2a7844307da2f6204cc157227e137c085844307da2f5a02ec2072025011e0a18d9b01221244249848b20e6011c1bb8f8100ba0f444c5820325d6009c01280ef020203dc09e8ee120de40441db813f209604dc069836301120264172810d1fe610d4223821109b641fc8098a7102f6079c70282430ba5026604483b7008e1d6c8e9809901925a8a069c0d306d104fe1bb8f8100124204092c3610249034e10f81f524550176004908101221244839907707c60ee41bb80470916124c23c81431b36458499b802702023b8401880d306c6022406b813d20de235c3e583612096017409b8060827b0f3423095cb14e2136a069c0d3210104960d3906a81a741ac0d38f808123050c0928d751f020024840801f29c6069473840098e82002202ed04b0412083c10680b3202640c47f9838720dd014606885710e8e41bc21a8ea68013366c00480511c0a031406880cf1ce2016e83b85ab20610146004805b00a241ca02dc05d02864edca898e71004e032c16d405180a241bc02e80d3209604f40bd81771f023b8483d907f027e5312028c05d01a6412c09e800902f605dc7c08ee101e641ec83f844300a240c406181431b36016c83b80cb1ce20f3c89b405b92264ae2028cee100a2016c6c28e710122538a004d07b00ba0024702817700ba05ec83f8ee1088604f47c08ee101e6034c825813f03b641cc02383bb0e8e083c10680b320623fcc83790ef0af208b20edc13d1f0203cc02e80e101a6412c09f8143276e0cb402987470406250a004c0d3209641ec09f813d1f0201740a1800920e61274a8994df004e3b849de90770712029695696328013034c8258009086a4cdc770963305ca4ebc7f9400981a6412c83d813f077600bc02380a523a61d6c09e8f8100ba050c9df8ee129be05e423c8008814b04f47c0808701a6412c02e8143041e4cdc059903101ea00f483b4009a0f60eec02380a5005e412c09f890f222e00243a7908320de528407481db04de087444440d380ba0d84069906a86eb192c33c94bb08cd034e0698e71027a068c7c0413d86ee017207ad06f2c661ee2069c05d29c6007c93a405d80ba461402e94df1f563e040c5965b1ce102ce825820d01e901767d5840b08f2123c24e849f20f641cc09e804707764cdc7708031087602cc70280d30c2e017488b40f581ea3fca069d07b0776011c74a914d01a50a9e3a787c106e9034e7d5907b1d2a412c770813d0112034c1078c07054e551c3ad9633277e3e02059c43b266e123c83d849d20e63eac24f840b016615749db907f1ce205d41f840b39dc241ec1dd8fab027a11e4059907f0b3a185e21a963322d630ba2cecd5f01e605d47c0443b887649dc7c0443bad4a4cdc766440b819a031cb518e04865b0f041c782dba77a41da069ce711f56412c044818b0b8e10ec7c082db202609ac07f94bf20f600bc029820f1f5604ec06991cf1d5e01f403a9073077616743a4840b1d290b6e07f94bf20f63eac0448085014a00bc10780d3239e3abc839890f0b3a1d3c74a80a704862224976961b2279076e0df803c8133412c3b98e05005e03a46cd8089019e083c8e983b7077641bc83d8151065a31e410e90131fe622240ed8579245611ac74e8a4708c61b344e54007886a042c915904b05b63cfc7d5813b1b3236540c985c720d62a1c04480d3041e084c4f184791f06404c04c82652c2a0f5410e831303e63e543d380072772381204cc099220e02ea109c2f91d66404a07ad04b1b360824107901314ce40c2031d2ad20e500ce0988043041a00cc0ea816b02ee3e0470280f50c1e005c3a190132406084c031460f81a2031483b8601aa6a39c20f5c12d008607540f5808902da082c7028889019e1fc22fcc16b03423e021e3c3c7091a32da2efc44102f241fa2eac16f1f0117461f285c9aa4239c21c7c3bb077e41cc1bd906e870f0e3c1c3836520950e3e10c80f701f24eec140827f18990e1e009907b027e0efc07781c7070e0864770963303ca15e49f3838e87133a6c9df437586ea0edc1c445c38c7e4bb22cec04707760ff20fac21903e90fb621183ec839b0dec9fe93d529f616740e6956d0bf902ce3f580b28427084c0fa45b1aa8a00a49e845018a8e14042f795870a9916b6096803100860eec66745ab8c9e101a2d3cc990b37166c0d281a11c51166e71d81ab1e01129e21184a7095a130c1d7407fabea03fc03f83ae88ff10ac23f94408b33049c64e450b9bce375c0c88dea89db11e408d91851e3e3a5c1708e9287b30d1c1ec853702b21d9c334865d0cc619acaef40158a160052226c53309d910a62989301266e29221c0c42905a61a32145d19904ee07fcb95838105fa4dac889844d0516466c2cc88fd0ee9166672f8b4a8517466c34a86b50c3e1bd420b828a889b444c17e83810c3e466437a81ff26d65c7463e844d0e3a21a443287fd2326166420b85071ade4d6c58982c902ae4b1c8ca8a83046a2764503444d83fe0bf41c091990d822d3417e81ff2226147c28384170c3e31f45898b228703166c03285a7096e11341c082fd1cbe2c6a2d3c59b00ca) (ReplayFast.packedGroup 6 0x2cc1b0906a80a3001c019803500823a84b194041800e41ec0048f3f00663b84078812d1b36357c08683c1077e0eec1c7875720ee41bc83993d50ebe4ff44f181cd20260bfc17c906b2096037c27b85c6806b001c83d80091e7e00cc77080f1025a010c23c847d20e60104086875b006a52c409b403580123cfc0198ee101e204b4020810d0eba1fbc003907b08fa41cc23c8d9b00be130436a80351f560144825820f04120f24818901322760ec4225827b19210146101814f00123cfc0198ee101e204b41e48cc9060a0172020c00720f6002479f847d20e611e401980a4806b06dc0048f3f0b8e06240c98f8120d600d43c84031840e082c8098eb31fe5001e00380091e7e00cc77080f1025a0104028803128c605b402ece71026a3812018c05100820024018405180123cfc7c0805103123eaa028cf810082002479f819d273639c2020c00700ba41dc0048f3f00663b84078812d008601040288f81033a067c738906b06c60d8414680891432035c3a3810d076a01843ad4051808205b470280091e7e00cc77080f1025a001c09a85c88083001c02e90770012171c0048f3f00663b847d580d504ca03c40968043021a1d6c3ac81930f1e1db483581bd050a0a340449013040e432c1ff82aa800f01740048f3f086a01047d585c7031206540c98f81210241ac0289107091a41cc00380091e7e3eac0c48f8100631e442e3400780ea3eac21a907700123cfc0198ee1025a00c401a88950eca0f7c003405180123cfc7d585c70312496c7c0404182a210d402e907700663b84028907f088e41bc1e68cb709b6018c02080d101ae032c70290311ce208846e14063879a0544004961f01b60dfc0404041886a00cc770805120fe111c83783cd196e11e40a884db00ba41dc0048f3f01e204b401883c720e60ee40208e090dda02ca020c05d20ee10d41e39073077200cc770805120fe111c83783cd196e11e40a884db00123cfc03185d102da38140208ff303d648a2020c3b900123cfc020906b05ee1bb48254041879a0d840048f3f00663b84096904b0166084c0208e7080c7054401980091e7e3e040c2819d01c20c1405c80d31ce2412c91482131fe5014621a805d20ee002479f80331dc203c40968031008605bc0bd8f811c0a06840ce819f01a24204738906b078e0d8c1b090730112412c1dc820f2452474c0288ff30eca11e410989e280c3002479f80331dc204b4021904b245607d404480d7041e543c2d8906e80bb0f4402e8f81001204fc79f405da8fa551c09240338192063c064803320ee03a40048f3f02ae06840ce819f210239c48358179116209ca019c0c900123cfc0ed8f810066036c0ce8e70806701740ed8f81006603240bb8a471c0a41bc04380d1077a53bc01b9203019205dc702802f0292002479f8043022e1d0c10183d501010176064817920f60f040048f3f0266076c7c083f701920524021908301e6381401780d129da1d3c63187450406020402e8435097611f41e4907280bb41ec1e08e0501a241fc1fb908303b63e04a76874f18c6002479f907b02662f6425f844100c641ba01ad19d051a01740444033819205ac0048f3f1f02079c0048f3f1f0200cc03080c9006a41cc24d8091033a04f47388bd901b622c49cd83f3268d0246019907b00c241bc2ef80c8806b3e040048033073e223c03080c902f204f4048403380c241bc0648033086a130c01a848d20e605ac0bb8f811c0a021c30782a7015100d6064818f210200240d08f3e80670f54064816b1f020184837803508f2002479f80431b3605dc70281a121020e54077860f209600cca7681311fe61d3c3a281f5041e02220f3c1a121010186030846303ce009cae041e788c649b2030c00900c2420406485f91e7d076e0b580c8831f05ac7c0413d8192002479f8157033a067c738906b02f2036c4588273210501860048f3f019205ac7c08061027a0f2c09fc19d0c0104f6064817921050186064816b1f0203cc70280091e7e41ec23c819d033e39c483580c90272036c0bc88b1005e002479f8133008612fc1b183610fde09cc1d280b300c104e61da83c12a6a41da087c16d1f0103ce0bb80c881df0efc1db907b091a41ca064c0ef0192381483f813920f6060c0798fab0aba0444087802f086a002479f812f0086064c2e3906b2a8e2a1c83b808907820ff4825813d20de116c7d580cd005e03cc21a80091e7e04bc0218d9b08ce3ebc19480550daa404c1039210827b0334a6b4139a0fe3eac00481390abe41dc1e895350b8d04e670280f308c641bc0c1802f00123cfc7d580430326171c8359547150e41dc04483bd07fa4f148254099aa8e026209bd2ad20dd049600485c681e7002479f8fab01e60262031d07b00123cfc23c847d00c503ce079907b00123cfc7d5804301f205cc83f855d02e2381401781930b8e41acaa38a8720ee02241e083fd2ae2412a079c0c908ae03be0048f3f1f5605c404c40c99f56002479f8173013306247c04091a0fe41ec83792a308822f62023c40b1f5500260238fab00124204b1a818f057a3e02023d337008e41ec7708139019241dc1e08009210215540488479097e1fa490180991f0205b4a908e052a2239c204cd07b1dc204e423c9077078242042aa84bf0fd2480c0ab80f30132357c0bd84352c665cac70283eb0d9a))))) (q (q (q (ReplayFast.packedGroup 6 0xdc44eb81ff008e2de42d78307004e2db44c08a0d16e22dbc28488f6808f1b248d589d7223a008c09581ff06e20c5c013804700c6032c24a8516819704ac1778fff030e03e424a811280c7018c0ff89d700460dc401385e302b20c5c364812b0dda1ba41f08d591e2e0d240ba810721b9009e18b8023004d018e031804793ae07fc02387f280c707fc0318c0100c61b248d5851913ae056406593810f6a1fe402382d881971b248d58519238e0cfc4eb911d03fe2a1402382cf04ae2b42031c6c9235614648e3833f223a018c0ac911906464c1453a4063a23a2a942d78bf9238e0cfc1ad40478d9246ac0958494804f3afc64580e507cd008e0118011238d008e2b08063004607fc0138517008e4ddc0b180ca808f011c00f40d1867e007a013c07d01a2008c00482c50586011c045814102aa16bc1cb80270251034606881110ac10346031804703fe008c0b98517003e4ddc065c54d07ad032637f847e81571be4782407980f202aa059c35f19d102a61a68cf8814b100c65340a18e020e0204ec6031009007e00f836881231bdc6b7407b80f639a2031c009058a0b0c01180630116115c0488181057215348c282b081230b14161808b05823b04ae0408b899a133c04040638012008c11b4047858a011a02fc15f0055008e1628023008f16e405c403d82fe45d40c3402380120dac16282c3097a169415c85b90ca6193436686ef058204ac004802310221df41ae803d06562774045403d917e3242011d377004600a60b1854a80470b1416184bd07c254a40119377023e1f6440786cd232a500c2fd823f005645ac1c24023858a194c095864d057202742d285b90582002424e83af117e008c0148c9104820cac64e401f80120daa009c0a5008d0026009803d0012007c1b2836300be028405293912de605ac0b7809100c5029619e833913f5028619e8a0480c70cf4501405f807a007c1b1805f25f62c9202fc013007a002400f836506c6011c398957d02f2018cb08805f262a23e202fc3471601011e50483371621004e01e8009003e0d941b182af058208a4590805f0026011c82782e31dca4cdc0b5809880bf06fc102803d06c64bbc9c896f300be056c0af92df2ab200ac340868b0bde1c7cb3c809b875212a2009c339053a2c2c544869d0c46026c58780130d52052c582409b8d3a47ec5b986030de61adcaff9183286620b428482d70de22c24b158b06808f2c441a38a84807b00f40238083a2da0a2a023c03d008e07fc00f8065164e2c045918ed713f901762838b1a808f08a401ec04706c600f4073805d055e4b7c86993270cf21a2c0b581bf23be05bc1028c7f0fe62d4202ec04706c64bbc00483650106553c02e8009003e0d9419e8a0514160d4c4f4833123c205ac0b78a0301231424048408386c6011c9778009003e0d940db8b5916ca06fc296954f00ba0d4c54292c70662478411086790d16020c0ab816b02de2d3c63f8b6309ce2cf202ed04f05c23fe2023c03d0012007c0738363103e06fc023817902d601741578099a22a313202ecd59013631348488f89116230cc2f181591d01011e00f8009103e0d941b18047055e026c0314047903e222c031403d808e0264004805d00be007c1b283631aa214b401e809b86963ef419e89fa807b050c84980631a8a05e401e8c8880c7026c827404781320ddc004805d00be007c1b28363053a0abc160933700c6207c282818504a622a402340638142029457d8063177e180c461885b0ffa117c5c440998012017402f801f0131029644580a1a09e42440bc809b85c63b9204ccb5906722c2a048cef705c64192031c34706722bfa02fc36300a101761b2805d222608a48fe805f0a2623f42a5861880bf039c114837725d63b040c2405d828603dc8cc8112803f007c99b816b01ce0d941b1805d189a0a04a598de480bb2364716405186ee014200fc05d00c2007c1b28363209d007e073836506c6018c02f8091006602641bb92eb003e040405d832f20123dec734831d04e22a2204cc36306ca018c02f80910131004e00989ce8133403479b409183f2447c97791fb153a0d0202fc033055e018c02e836505ce3f9c02f954f2012009417f92eb1e6d020e00987d880c70174030c2e30065017602e806106ca0bd476c405d9d920d8c772800900ba0ddc752831d06c6591c8d3834d03462a241408e1a80c30d8c772405fa83e0abca37405d86c63b9475183651a2d016e33c895e80a30cbc16992ea808f37c445e40418d161a044d38904806b0f5410b40338066011c004c03300123cfc01a8e71018a06740878e04806b4edc0198d9b1c0a0344067805a8067001c018803521063a540198e7100123cfc0ce85d4806b00ccb5781248067001c83d81390062001c01a90731b8a41dc74a80db000e002479f80331dc2538c9db80230106381407a83cf0082080c059814f01010106078812d0086541201ac031000e002479f80351f56026474a403581b64edca9094e3116238149cd8f810136209c6cd9077006a02842fe8583078500d600380091e7e00cc770812d2c660e22018c00720f6014483980331dc200d402080091e7e01747d581891f02171c0c9906b150e0224018919b0b590176003907b00663b8401a8041088641fc2ea805120e6001c83d80331dc200d4020963300123cfc8cd85ad033e) (ReplayFast.packedGroup 6 0x97e02e8c2484bb0174558425b80ba300212bc05d1649090602e8b788463017460f422d80ba2522114c05d1469088602e89f68437017452a421780ba2992109c05d182d084602e86b0816b0b4405a41d783ae08f4236833507b60f74106c2d30055082e02e837c83fb07f406c810083ff1bfc218857483f71fb49db825b0cf906967c890bb034a3a32062c085018a1d3405341f9886a30bcb65928506e50396072845283eb142452b885b0ffa1f3c301851d07f6456c13386690e9507ae02e851683cf430439241dba2aa3f3a0ecc9a329a61a320e6c16b221107165628720834f423484985571f69068e14d92bb02c613c414840e9a92e03a4ba541a195de1e448b1419f87f610e20c7c4c5025a0e2a037c63700dd052e37b814a831b0d540fe416582ca0b7c7e64165835a066c78d415d840a574a0aac3d301d202020a5c2cf0686052a0a7c8830f3e17720a5c4192d32113420c9692828317c40fd94b504b9013636e85a7009a390a09bc14d040903560a986ed1ead001600293c2810705bc8af405d81060acc02e871b03fe04dc5d8894b193e14b49c688690ce603549298ed526f62dc206ac13700ba020c38d8bb112961ad40ff827723361a5406a814119b2036c4c0809082830174041871b026e2ec4296894b271a21ac39d8277233603542b1943b248238540a140d584ee017429681ff026e1414283928d2d0a33640a18775028203520a1ce5f1641035602e81ff026e49045b880d518d105062068b1e80bb0bf402e8229222605045b84119868613a202ec2fd00ba04dc8cc822904ee28348cd860903b2046458086bb0dbd04661868b0080cb02dc5c1405d8452019402e8a37180605640a5405d80ba04dc8cc8277012e08a4b4282fb2b12141428c833f163627f4166833704ad017609b919904ee025c114805d247e04645188bfd179a2ab430483d88233466413b813703fe0bc4617405da33209dc09b919b03fe30bc2558b2100ba046485b4065826e07fca1d851302864664b2a806504ee00dc5c980970d722c5452d8b20828750ec1148143026d052e166937b04560cdcb4141438d2628dc61381d917a638442be4137810607fc5bb81ff045204dc5194141826e28b209fc5eb017104f67b5850282730cec0194137866e00ca09ac3f705d615642aa8eac82674174ae74131831a0e32097c14506e904b699b92f08257377c1728df2824b156c705411f8b3606b40d781a71c39045e97787ae821b561c7be407780ee338a080c23104be179418840e59fde3f9417390488083000411a804101ca05b48d3919506c21f62072c041000208d4041817d02da05ec0bb92eb234e46541eb91c106ae1a0461787f30932226c85d40e185c6386a020c00101ca0544070823502fa05b4057817b02ee4584a0191950202294402084aa82031a2c33c8c7f0be624149f140e5800208d4072816d232903e67af902305f2418a072c00101ca0d840b690d281cb1a2c16982d101f20e640008177288607fc0b683311b8655bc94b8263043a23f475d81e318ca0404044826b01c904067ea8ec705ca401a072c0e51c3103e60bd800081cb0b8c7334001846a0964990966f01f204040728113000204340a881c109ae358a086c4892642096408f8117021a52041b38329217e145a086c2350e024654086868c822f1bac1b8400182260964990914b01ca040407c84890e02045c1c9817d030e060c22b916108aa10d435484c508c60aec00080f703c60d4c3c884e106521a3408fc6e506e10006811903d1c1a41f473a82071d1605940004117846a096499080e502a2452cb37910d03825d0a089c16307ad039611a932104b20394a408113046a4c8412c80e52902465408080f9091249dca408163022e086c90641178e021a8411b82dd0dc503961b88101046a122499082590fb24654a94816302d605bc152839d0fe60392089c36121b1043e77a82e320c5043627a82dd0a2d040611a810d0d02465408096c5021d00067af8e0d21323f24857812f0001043e11a810d0d024b1c12c93212296465408080f906e2518c0198089021e058c47e82e31df1043e0198e01201239d4734410d846a59bc9908259221a452ca3c85bc820308d49908259290243648ca927706c24b1ca4b82b081f344341ab964525bd03deba28c2c81eb3df400f40f3829a0f540b340f1898e130c0b340ef802246ca073c0e7188e146c61e40e78a46147464640e5a13609da06fc15d02c659b400740db8cca2194873865b0ff2160206bc69128790356692917f28c9034e08d8f5d2892481467940a98c560e8c240406fa9ee167a031c3390065011e296910e804f111436485af223a04ac0ff863f008e594403185a5006e034c0138ab114ea2aa45538aab0d32046c2b683a3122e01bc35485ed14a63d4a013c0d313ae011cb2880370b4a018c01181ff01520dc4013801306720b3c3d18c1e8153018c0239651006e169436491ab0a32471c19f85af03fe02a42d78b1f00c6471c19f8633038a5d6c4fe40a9845e4574054811b0f62307c60894250c0e47b2069d11d008e594401b85a500c62a7c58a80d301522f2a069c063004607fc1b8802706720cdc51e40cb88620e12031c9d7223a2a240239651238e0cfc5808b6f16ce00dc2d2806316e6206c40e81f107461f4439e955480c71694b2540478046)) (q (ReplayFast.packedGroup 6 0x1a0c1718ec91cea0be470d831325021eac13282a88763377c1718e008437021c003839d044635d410d83a5023627f21d7c0070012088c043816d073a0964444821b09da004a1d2cea305c63cda10dc21b0672284a01ac151038200d21cec357073a021c11183a504c2001a1d2c3570a990e7628c811305750e66a998de8872f2b6457a8abf09b22b321cac16d1b8631321c9c4bd229d088e11181c102a50e3e6328e6f20ea41c41f28abe84d7389c792826b1e550d6e1ad8c2e801b14440068f44833f14a40cf438d8a864a7c9648cb882cb0594485431f8a223d2a096c12d0d410bc639c96ca85af14342848bd685670d04019422b8cba4c6209cc7b50ed21fe43d887e311ca523c2ae8138809f013c282829b03f30bd47698c0a809f0bd402788c310a643140fc8bff18165adc5e7422595c65adc56041f9a3be302c19f8357126a30aa09cc11b0a4e06c2027ca33009e0a8c15e833d0065013e121808903f2467431f8243009e02240fc803306ba002438c822b193a04841699195067a089416b82bd02720aca115c63f0486013c04481f906ba002438c91cf005217020fcc01f0c7e525cb88413991960bc2027c13903f20bc4875804f10b507e609c82a31816181422f882b10521cdc3bf90eb269e0d3416b4139950608ac5448ac1057a04e460581f9006e5adc4d98ae283f30af430281f9159e14d434e891d15c508ae541834315060af419d822b063e47dc42f8fe0827300441ab808905460af409c8a88871708fcb6b4389a3261cdc2724387801202221c0d2772bf249d208bd3eb022d0d3e7e596bd2121041665681048263249c098424182624e7c626423f8da21a041ab832f02c6151c9a5423382c607aa0fad01503da405a0f2c0d3160102c605896ba81d3147c284888481a7034c5bd8b6716de14a40f28b730482477443387dd10d21ff40748b71144631d45ba85af16ed03a65b781e516e62d9c0698b7b0a52477443387dd01d2090430380d316f607945b98b670a5247744328737281609dc433921d10d219cc360869908920cf450685bb16ea2604acb8a8912620d3c42e803683cb2d9c0f282410d3a07d45ba82410d3a034c5bd86c116de112430385a116e107d60698b7b0482252c6d041e5847e2dd40fa8241067a283430895ad0b4216a411981e4847f034c5bd8b670482180c5b78529253246a20fac0d316f62a241a781f501a62dec1208b750c062d9c5b786130a5210e20fac0d316f62a241a786c116ce18ac8bc88670fba1694074cc7516ed034e5b781f516ee03a401b824101a615145b640d383ea2ddc0748037096a09045b380d304ee12ac3c28b750b2e2c02069cb6703ea2ddc0748037096a149c12086911602046c11f8f5d0a2a4e7c28280d32d2a2dd211fc0e9006e2c0408d81f505324c044098f590a223d842af8a4b1e3503a60748b7703eb07d40138b7481d32d9c11f85ff07022dd4a9986d5052a03a4b56423f847e2db45b782410a121a44383885b0f9e08fc5b6838116ea2dbc29082410a121b44b678a8910464c1c50683f727410e061208691047e2db45b7856716cd08fe120965116ea08fca8e85050a222dbc13b869b07022ddc8cd84ff16cd0e06b288b7503eb2dbc1c08b6d223a2a24120869d03ea2d9a1c0cb6f16ce18fc1fd8407223a2a2405b8e850a761e4494f423f96de08fc13b8381048218fc20386130a1a42cc27890b0870317bc29585272c422dfa179d19b08b108fe31f85ef05e62a245b396f5047d0bce1c082f316cd0e0631f85ef1702588411f42f387ba0994060863f080e184c11f80b70a56150c741423f806e00e42038613047e2a245b78523223a2ddc25a90ab09e22c0428a811b1ea908fe203861307ba09940609518843b08f4ae791a7065e17c411f82d3133d06ae3858ca90a6e3142043c1c1010d05267c98f63033a3a3a043c08702f205ac0d581490dfa4d24364801f0a021bac22a8410829306ac0bc80870292007c05c86e50dd6133421686ff1c820aec1c041d998122ff4284825e8357021c836801e81cf039c654852f1929021e0a4800906c2537c0bb817902d6021c08a9395057615241c380010702020401a821d110227f419680f8810f0cfc0a4808706b206ac0ec80271ead076601c8b2100722ff412f8c09155a0bcc5ba41ab810e05ac0a4837f0e4e3d5c01c86fd02ee00240138d8b08ca11540ec81aa810f05ac043854d06fd021e1ae826502d605dc1b0800905761524044803320ce3e4c7078249010e1e2a1c3c1491ead0e06266831121750dfe2df8d8a835709644448a30809706ac025437d84764b5214ac6330529054e1ea815301010dd61358e8c80bb13dc377403d80ba00f2009c05d00250da602e881686c701747c7435b80ba321a1a4c05d0e090d1e02e9002868301746ac433780ba1c5a196c05d12ed078e02e81e281ef017407b432b80ba45d2194c05d21f10c8e02e8d50863b01746ae431780ba558a188c05d0fe50c1602e8a4285ff01744a642fd80ba2bda17dc05d15b90bde02e8b8685eb017461442f180ba317a172c05d198d0b7e02e8a8485bb017459942db80ba2d9216cc05d175d0b5e02e8b62857b017457e42b380ba3352155c05d18190a9e02e8c52851b0174576428b80ba2b0a140c05d15fd09ee02e8af884e70174616426780ba2ee2131c05d17a1) (q (ReplayFast.packedGroup 6 0x43a402482190066048c38c8789058e30ec06180eb05c6064464e8f131d7204a40de855f05a904a687487712a1e0ba2091c09f0012008402482c502460be4a0f80bf12fd048e07e809f0066004419f829d13fa0cf416f82db032206549b6822703b503f604f809b0012008487491150012012401080fd0412507c7cc40fd801237ac80095371f82395c04280430092008401982e31d6203f41e083b9077a3f1c7dc8fb706f6162c1cd40fd805e540204fc2b9080e002404d82852002014c13f802121d2012404f8e351bce3ca47ac802f04120354071c7432406544206ac3bd176e3d3a04fc009050a09fc1aa804900660d7c04f80670025027e0c8807b0025026e04d8dc3004200cc04f817100120b8c75c409f8012327204dc0e300120a148c48c9c80cf37f47684049804200cc0048049004200cc17080210066026c14280671cb5026e88a8e5b004200cc033c2e31d7a4cdc0c88f2280930b847cb402186be008470080091f4a51c4734818b1ef60d7c0108e010066024c0b88ed905ce384c7f3402186be36240048fa50022008403380490e822f24830855d20ca16ac734818b2e8e3dea024cfa520ce027c0cc804880430d7c004802100cf3cdc7d296f703122a1c7bd402186be00cc0048fa5019a026c0de876d2406019c1258fe70432090c0f4954f2566008401288d31cd203540cc906681ab04a46c48497093e1624346409b88a24cdc71e4067a942029c7bd808500932a1c734403fa3f6471c3649447007e0124033803915b2326c5a2969f2d85019e364944723f6019cb4f8049007e4d24b3c826103424e6c3d0824105f62b5c0b584f3213a2d442868ac680cf1b24004803f0e5a0a24098405d816e14ea024c04900ba1b24a2391fb2d3e5b0c024806707461b2401f803305ba0cf419c89fd1606477cb3c40678d92511c8fd969f00ba1cb42f086fd01aa03f48424049807e01248fd91c70072306a024c0d500ba00fc364944723f61bf403380892d3e1e849cd836f0dd2012461b8269043501263748c372d3e0122033c6c9013600fc37e914d00120eb400f86e9186e4a1c0c98066813700fc8fd8a5323f6026c02e812302824212091c03f23f6471c04d8cc100721b24627805d288e02dc0a0908d1cf611f40918f4882830d345aa40fda03a09a4138808904fa39fa04dc05d0d921cb430d93490a32511c8e391fb01360b9415383a301aa421448c881b22e61f4441689d9042e03f432285cd016e0fd207ec5e104d209b480e8e7f1b86050206ac03f23f6294a04dc03f23f6294c01f86c90136141406a91fb238e4d2428c872d0c36088407e96790d921cb42f7944726921bf484e94e70f8e05ac0d040fda3f6471c9a485190d921cb430d809b01aa088437986fd17b2105434d8bc70746346467e844305921ba477480fd0d19088636486fd0fb25afc4e7952914e22f64b9e947504420e8c5e34221882a42f42208443212a3ba4235826e81ab017401f86c926921464a2391c723f612bc01c8c5107463464842841501aa0f545ec881904425a7c80e422184d209c404491371cfd026e02e91c717f60884628809b102a1cdc46142219232205439b812f8d3a1c1a04dc57f165501763649447154e0174364872d0c364d2428c944723f6026c544812f04420fec17e8339208d08861fd83ef1a4e2462097c6c9288e026c544803f00ba1cb430d91fb025e2af210dd267210904be01c86c30ade0a2c30186c90dfa545c659885b082a47bc55a85910d5217b423d409b807e1b24b3c805d0d92511c0978eed00ba1b249a4803f00721cb42f785f1288e471c8fd821b09e60cd46dc809a843742c4976954b2a3e4292097c5050149026e120939b0435017636494472692471c8fd8aeb15ea2afc04d805d151207b4052409b84f62b84284893280bb0c6c3649447238e2afc8fd8af5074600fc5298e3f210900fe364944701360884544812f2c56471c01f822305b20bdc0d083fb016e4e6c742839900b9088e110812f013658ac364944703424e6c626816b02de13445a882d7090900fe1338bad17460684284939b007d0886097809b2c561b24396944723f6007c97e831504420db47ee8aee844300cc9cd8395001231343d0910d01123f7c19c822103c21cd202ec05d1e1e223a097d3490dfa04bc00f410797462e0c5c889011765026e9a4809b091e1b2439685f1238e47ec65c838112b5026e04d86c92722511c7df409b8d921cb42f886fd272a070497c92ef003e4364083815f0172088c345809a84a31b34198815f25de007c0ad8251062a0e4c05c809b813600aa130d4492e15086e91e87911c5d02eeacd80ba82a30d441a689f881cf1e440fd40cf87f6098a043c00902c900d6440803504b20cb201ad0631dea0b8c83e4007800e088c00f400787aa001c01a8a4b0d92021c0e0839d02a2134c04085b70a8e1aa41f481ff0a22509c4cb4035806a292c003802700721b241ac8087038200241118151259237a41d9939b07aa134c3888261071d00d65258007004e00e401a851906fe039a003c035000e033c043854d05c60dfc15d8ef8819f00d4111854d06fe0aec833403582a23d5c36a80351aea05440b681c1010e00241118089000e0ebc1d882490436135c1d2910d2222022400383b11432033c6c490091cea39a4940936319da358a067c249019e) (ReplayFast.packedGroup 6 0x306a00ad11d04be302428680151d222b8200ac01504bd009629e81e523361b5421a831b004a2c8402184ab009207b414d8546809308fc1ab825f0d3610d437992e927ea422c1a682cb072d010e11f831b004a2c8402492e906ae002c02191b08093150c5fe804384be0de4604401582b2005419c82cd0b9e173419287b72b7500f60308370806300fc617402f86ae00fa016c899055e4edc0804025936206aa011c02300ce39bc0cb906880473e9c72581af1f51008617581351dd6155c7554017800a00940168023002e30bc010871b058200240178995014a03cc2a58550805f009415c82c5000a4c9c00b82c1001207ac11994672ba600c40bf4025857200bc0168023002e30bc010800500120094445832b1c5500be0028009005e07ea018d337123500be0168023002e30bc01082b9000a002444583ad007a12aa016c02305860014004836b29860c62010c01700460014010851901de00b421f8c2f0a562cd2016c0210a3203bc00b8023001200b40f584ee804300840178030807b123c04c40318062008c00b8c2f005a001400f953305820ae416182c500120eb45d5905328ce3df4ae98103007900c60118017185e00b401886ff000a54cc15c80091226010c01e81a7087e414a021c173000a0ae499b809880631bfc00280172a660d1c1608009132a009432793371ca500b6002801f002e54cc0118c2f001207ac012850f0a96154a012c009058226540798f16804300cc00b82c10572008c0028009185e12ac01086fd01de0e2c01280311e2e244c016403186560c82016c009002e03bc01e8005003e0b0c1628011020500966178a3f06b60cec0394021802e008c0048c2f18d612ac15c82c5000a153405f81a71d0e065c7e2401780420b0c1628005002e00b400f401782ce0b0c16280170206009400282b90012410c0bf4017802e002404a402585720b149408005002e54cc16080250062014c15940318012001416282c30582005c07895330086018432b8025006249dc207403182e605d42888dd10a9600c4977815b02be00ac1d4802d1fc500c61a08030804b002400b80f100860014a99802500a6010c00280172a6603c416082b9001201242889079004b2eac1e2802480cf066cb3e4061800a007a021c005002e54cc021404980660c8c1a48f31069d010e024804280a714d42a54049800a0b141618023003e3df408140438086152c27982c1058a00244b54043802e03c421182c3000a129425180ff2a92007a017c2c3058a00140a9801e802f00141618023002e453c00f401785820ae416182c5000a002400b86fd0f9a18cc1c58011003e19c433f8103005a11cc126817f18aa195c0178929075900be1a08aa721b639aa012c2b9000a002407382c3058a007c01680b2802f008400b851105860b1400280090a920dac01680868043008c00280f4802f0b041628005001225ac0888167046e0046319810d003d003e12b8273138e00da005c29b02c607b41eb4005a33a01240028dfd004200cc008800900a6003c012802f00160d7400b830f2972093c9d1400b8012001402480250022002c99b835d0086500c6f6817e8087010c004801106ba058c47e8fcc801700cc01082e30015010e008802906b9002e002804300164cdc7794043804200140248dfd04124cdc764400b801e06640c580c7004204ec002804900a600440058ea51df203fc8c28eaf08f23ba41dd8061037a29ac186804280c31574ba38ef680871dbc3b887a929620c4c77386d5176e0b049e3402f8e021bfc6a48d690276031c0c58199041234c46e780ff02d253340498dc919ce0b8c0178d1129be05cc24e8dcd1b6615749c54017802e4582012c04904320d7c00293370572003c00480251d62062c0cc8ea51df2473c8c2849d093e01f414391590b8900960308020802f0094aa7400f804200cc070800ba66e001604f800b0322001467d8a87242d001604f800b0322002404d82bf055e0ac4024825504a60b04121802121d200cc008827d20023274285941f12fe0b8c75c80ad001e3a2473f8209005e010c1dd847d002e1d14002400b8012026c15f82af0562027c024825504a60b04121802121d200cc008835f1a92019c6f5827d005e400464e8e57010a029c3a787bb0ec60b8c75880ad1f8e030c08e800b001e3ee41dd890f074e08242c789df1f31003e31e824f04aa2884007893a8187352423c92870792100489d8a20815b0f5409b409f80123c6c024809b04a6379c066802f1a4609541608243004243a4019827d00a638d404280a70e9e480c3b681bd013e071c79482090159027e00480490136095469182bf055e0ac413e8c9d049e004404f800f0a95027e004802121d23c6c024809b04a6379c066824304aa348c13e8e35010a029c901876d037a1d3c029802f058200cc04f80ad8e8a0ed410282e31d4605349f681ce813f08241418f288137027c88a8021015a030c7948209008a002478d809b1bce033401790e91c6a038c00480ad1e36026c6f380cd013e0084874804901fa480c3b681bd0246037406a8f1281bb03ac06e4123aa6e073a07ec0ad1c6a026ca888de681bb03544098f588187012404f941e815b027c024941f0042030c104800912fe00840618209013e35a4024821901ba0b1c056864d1371030e02491fd01fa010c04f80090042)))) (q (q (ReplayFast.packedGroup 6 0x2abc13b880114e9021e5e788670fba2f048cd85f701ae0da2036c02500b630bc2968015014a010ca0f8235016202fc063801702fa07ac188854b0ffe010403680a1021d016e00a8535010e152c38082350162010c05f80c7015e005c020806d01d203840ba86790d0201bc02d81d106f629bc29840e987da08da050d2750561021e29a8235002a02c4021801702fa45842a58041056100960128272808701fc02140818a0a0a6c07b4025802a30ac05080f7002a30ac0508c030d3a303c59385210d760c341bc8277004a2112021c08706aa50d2012cb27059608d406380af014a075400b8c03016205f439b8795004a4b5c17684191832042c01b81dd03be010c234808101c2152c04c84c71fb1028638092bb23be0a6c0d182c9067e144405080e3164e09dc55980830d760c3461085f703e21e7200ac0110202005407481030536141428888c310b21f7407f8b268207004400a8c03002a00440808c0f2d6e2f4a074c01118550056080869d002a03a41a88b2281d3013c8ef90d302ae07e496c88911699013e1aa804e802b0054080869d115244c4432873714ae141414d80e88203040400882728203040417a861f0556096c5ab88670fba31d412b41018022477c14d833f0a220bd4139913110ce1f7412b80ff85e609da074c69701fe03a412d8257061a0402074c0ff0d6a040c1868b1b01d22c72081c10128da2c6a080c61f0a72328207fc01101ed03f643d8f0a80db4cdc03640f58096066c0d78e1e817b182c156401586aa0abc0c690d302be07f405e400d884a0032008c63f0029000e0088002802f005c00140b18162000a079c295000503c631f820a81df18fc0f340ed8af6000a075c13d0005039e9d08002804f009c00140438086000a071c98f0005038666e800281bb187400140db9df6000a016c02d0005035676f800281a718fc5e140cda366000a065cf070005031eb5d80028187210400140b5a356000a056c63f0e31029e2228002814b563400140a19376000a04fd55d000502763e68002813716bc00140998b42000a04ac5b30005024e2d28002810f18d400140858c66000a041c631000501fe308800280fb183400140798b72000a03bc6a9025901ce1c5801480d305444fe40658d5205bc0b584d1000e109a017c54b12e10056001823f00ca0d5c01792f7002a1ccc9fa85e10be217bc2de8587087e436433c868b00de34740f1838509420e440f5803900d230ba00ad2f7000600bc032801500ee150c039407786ae161c97b80c100ca000c2a381631dda101c988895080e701cc12e86030d2201dc55c85090e0e1cdc4228a7680ef078c4c84015805e0d5c1468abb185e302c53f86030d22188429a8547061a005457495f310961ff4776864280e7089415e406f85a20832032c23f06ae1cb41329395003e4bbc93b87911efe02cc3d04061843e01da02fc34b01b5012e0d6804a809301f403c404380fa120a016c0171961002e1ed80ca800700cc12f83390016000c26e81d88017012400581e500061374016886306ae00b400184dd2cd2017a016c06104be00bc611869100060cc40ab802d00861c1c42991bb261d01861ab801500bf2ab4977805f183500569779569043a0eac00a405f96420d342c781f1040207d2005c00b184d012600184dd0355002e0058064802b056c02f400b9812097c001853916424de441d88650e6e5a1c0f2801503da1b041a8932902ae0cc46098aad0712500c005842305960cf4518817d24e2434c3408905000a16549908c1b015e266a00acb2104be000c29c937910ca1cdcb4386c106a24ca40ab883b03ca304c357833107121424435873b00160bbc0db8009067a159451884af264205dc978400b96421b04001825f09d6302434e889c800701bc0058bad0006325459080491846097c1a1811b029d002e024825f00de002c6118003164200dc06984b50841002e12f8003006e01246118b210236002c03980d28017097c00a8c27001602743578bfd084a1bfc11f80a1016a1a3200ac0610092308c0018037096a050a005c04904be00540018c6718462c8408d800b172201ce1a1814e801700540058bd680930124037c00b17f90126024825f223a01bc0318a8880df01bc031825e80df01245908bfd223a1b24001801517362e445c186a907d2240c0ff8e9900de2dca024c04901a62c82024cc2716422eec1678bfd00ca000c18f8157038a47e443290e7064e175c59086c1009100b61ac802c80072ff400a80030a6a10ac03986cd098a14441528f6d266e24f2039c0731846164c613407380ca1444b2a40678a861b4425394b900fd019600a800280c32fec12f404984be26945ba40258de61cdc1158836802b0054012825f00763022021d33304bd009659080250086005600a8c268087097c60486c1259e2ff2012c00b03c9005612f8c090de60094611911d007e0d5c59080150092010c5448b9b170610541b986c712061f845b985a30f362eca024c03f06ae447400286c9071a59542158543253e233c96484ad0f223384041817506e2101c076813e8087097c604803f067e010c88e850d113e2b62021c50d0d360dcc48b87e10b961cdc9494015804a308c01f8b2106ae4474604870b002a2a24032825f007e0d5c5d18b832bf61fdc8ab911d151218bc19f8435020e26242d185cf21f6) (ReplayFast.packedGroup 6 0x1cc027801f004704542a5401f811205e40bd8e790e6a12dc4fe8a4d117227ba005c02b003e002c0e081bf00120d84053800500820f5c1aa807300464cdc0128007006a1f6403640258e021b341c184990dce10b2011c1c1004a06140448dc30046069201ac1c5273e0522015c01f001600241b083d700e605e40f581471bf1002e004801f006a04541b08043101e05e40228109014e07041aa939b09e2500c00281bf02f6028ca8380710056002c8b2808904b23e2c39a8f32808b002400f8035022a0d840218179014e1b3400287010e824bac0bd87d919a205f40448033232a0724a8387351e663bbc171905a808701cc2a6403580e6152a011c33705460c1200fc37700120d84002835500e6007c0af816302de05b4032854b11fa01047c29297110227f418280f8803f05ac00f800906c2058c0b781c1004a0c44072401f80120d541b081c328c60ddc36a8005038e05bc0e0816d003e008c012c80f00921aa4003843308e1008e0b18310803f022400f80231bfe39948028e752091007e6f1801f1e75008e0118ec505c6403a011c37503e5007e7188e751e4d00260118009008a00d4017858702c605bc0b692ef00ca007c18a811703c2091c182909080470db40218035005e01cc0b1854b11fa00940119277266e41341718ee2808b00d4022801f24ee46dc0594045805e00d400a836d02da381c04480330492058c0b7832d2121010e8db803580e60cc42c380352d820144022804303ae152a021c3310b0e00d4b60800900a226340e091a70bd20cbc169867900de08f4869802f00e605e40bd8c7700860dec6ee95af0396091c022854d1d9e12341d48e21125e19542048c7312a23ccc79c4043806a014419885872d8201140df81c1234e17ec19782d30d161a040378073070a152c2a683cf0a2201c48e14035a34e17c42f4832f05a60cc48698701006a05fc6e1891b024201d44ee4035a34e4cdc1be891a805f010c19f804d067e010c03090d3065e0b4c0178073067e016c034833d1dfe048493a803480c300bc3c8833f00c249dc00f406180e60cfc02180290049010e0688009005e0cfc0398051072a0e1c0198587022e5b04034824900cd00d60568366805f08ec19f802f0702007a017c035056a002419f8073003e4b1c19892ef0d02058c0af8043229e00bc04140438662058c00482b700e609448db8042806b021419f806106da4bbc198823b010e01040e0813328de0cc40b6816f02d6058c039831511fa00d2030c33f00c20704099808d042a007a046d2ef066208ec043d521052d0186977833104760182042c07323c2152a030c3671e1a0182041c54902c90186030836680b7016c16d834d050101fe0958e0080c3018414b407d84720d7203dc69d248501c6404826e80cf375c0d48de680b70d4c1a882de80b34c1c6c39366809714cc0ac84190d720b3c0a5811b0686138c3cf87e10605009ea8390868027056409c85f4800700cc02d805900960d643c88003004e30bc2a1918500262e4cb148017004e2e4c1b0816d01123a2470590610492083c062405b8006009c617804b00b2150c8c2801700260db4a908b9322410166001804b0a86004c02c806700fa00b402d94c3012a05542cc405980b2007a033c027042230bc37e872706b214c45c9806680b3012c2a1944900b2023464e4059802e01c49cd836100b21014a7140718096009c00b94970a8653941b64067ac763d747c6939b033a3a2202cc36501d9012e0429621010a012c02c806700e2074434281270a06530c2f380f280e30214025805900ce000c04f8c2f00260d6491e8baa80cf512c33e89670fd9016602580b5002e19fc0e080ea8097016406640258096009202cc0030026027c617805900ce0d640b781051755019e001809f185e004c05a80170cfe154c27d96af019501668c280852c41004e00180852c42009c255400380060d6400b80130e4e1b3c36886c90d02144419992510bf6032cb4f81d329fa530ca6c80588007004c36886c90ce210942888003009a001cb5c81cd00f5013600b836c8007000c0168ff10811004e37e80b5084a004c357868d00fa021406f94e9009a019c6dc802d2d5e3272033c5110026150c89f95910132019a009c511002601c403f808301ce32ec0c3408380e2004c288896b004e525c01e407f802e02d4038851108de150c21284750d52004c14c88132292035403f896a8027004c04e407ba9d20f6ca13401380e2144405a8543000e109400994e907b62b4a009c0b50a8635d40b6952109f2058c1b080710a22001c2378425038206fc009842f2915004e23780e7176e31e4137820300660d040098eb701ca005c09280891112031403d407180e2009c7d7803c809b179c13e804c80e305aca7485e7013a0704b5680f280db0d5405d405b8dfa0a3c079404d935a032a025c0f5009638a40cc8f10808b047c026404385761524012c0fd09c1007615885c101b2000200ac07300b600540218025048630bc296806d23be0a6c0d1833f0a0a038c30d80830e462d7c434886722ae1f7405280a1003a0bd434e892d04f230740f88b22803b2d7c617852d0e46219c3ee80a1014a487400e82570ae608c200ec697185e14b439188670f8a21a48ab892d04ea09e413b8045040e01c4a07801d010e06e41fc40a590ce1f7404380b70143)) (q (ReplayFast.packedGroup 6 0x2c0038015046a02c401e80790171001e00d800f0016007401e83070e36002400f80190b1a058c0178701000e2a9c58e8a2b17ee1b0419e82cb0a7215ac8dc827710ce341490e800c803b003c017801f000e006c5538a2b181618b42bb401b801e00640b18157003e001c296801d100e001c552958114510066003800f00361414017801f00322a9c4f68a750a5a1a7405e4019800e008458e801913f90086316800f000e005c00d8505005e007c8d2886910ca455c39b92d7004a14b40148a2d0d3a24b401040298a0a49f40034025a1d628aa010cb2f04f207c404c8a2e803b003c00f936d26f229d200dc00f0016060c0c093ad0601005e010801b000e005c34e800f005e5b4c432873714ae141431d802100120014005801f0e021c6c18880250d520cf419680290a9210a400e40298d521b340c74021801e00bc003869d02c60a6c29a83d70a0a09dc28c92d905e22c7200bc00f005e005c13b800f0a6a1c6c2a58021000e006cb6988650e6e005c13b80251186001c007871b0a0a43ac196800b001208dc11a86150b6e001490d808a804b001c301861f0052003a010c00700365b4c4328737002e09dc35786030c3e003c01280210053005409781f90aee0cb2010c7011a0a1a8426282d3266e2714975814500ee170c282806b00420b8c47f4025800e003c46190eb0a0a28ac00a84c500ed006e29c96e8802f001c30f800f002e146429684770a7e150401b8bc502c60a4422e972a802f003c003869b2da6219439b8a570a0a333414d82f117ed003e0f2800712a60794003803b1639001e00382aa801b4e0c01b400784ae006c38d800705ea0d8c00a8229003e097431691a510d2219c3fe8797243a1f740068017003e09740198089053e0a8412282cb0d2e177422c830d05da466c25c88da801b0ca4114802904b9001e12b801b001e003412d85d904ee1aa4003802b003e097412b86c122f621a48f7857f0462168c18b80248057095c00d825b0bb209dc360917b10ca0b2c0f286a904b6147c12b801b0e360c74565805f09c600dc282841325e24cdc2a595cc803700bc1a281e4801b0034007c09b04260aac12b801b012608c4312800e8037084c131862b055614a412b80a700f2520c00d822926f6135440581e5218a00bcaf1401b818600f2007c0930462011c434867323de4dec2bf822901b60972006c2ab04ae003411882630a5246a443487fd0b460c5c401400d8556003435383170b0a098a006c00d08561b3437f8257000e12cc669825d23c207941a2884713320e7c4da80c929a6541c01193371d6d003638d8037001e08c401582770d52001c006400f8d96168c155969710ce1bfc12b86f504263d04209841504ee1aa42888535000e2d747b64007895e006c26784cd098a001c15580372d2e21ac3b4886521ce219c90e85250e360bfc116861f04ae0b2c0188231006a096c29a81e5068a0c7c0079383023631640ab841b083a0c241858487036206d40f7884f074206ec04790f2806b02a4131403184ae00dc37a803104b6106401a40318d96095c15580370a4a1c6c29a81e503fe0d14a108229040a0c7c1b6811b02c20d740fb848680370aac37a8277006208c400d80372d2e10544338257006b168c7a08212803709dc35182ab0c3e006c188825b082e147c589825680370aac131852900461b2c37f89cb0bb6132426584af0e36187c12b86c121e2006c0db85050536115c0c081ff16b605749db816100fa0db2018c277005600dc36682ab04ee1a8c35e82570596024412d86ff139612bc187852d2ae64cb4435873b006209dc25782ab04c6541c011955b0a0a10f422b93b71c2d00c60db80230ad100ae35e856f05561bd4b4b841510ca59ac12b40298546008c3244025833e098a011c0cf0555007e1aa80088023000c7f5801f0046000c0128f77002210dc04b851104ed0096001801f07f6098c008843700520ce401240299fd6000a012c003003e0fec13180230c0614143868853220a004421b915d0049007e0018011086e0aac19c8603005201ec42c921d2cbe3bb4605801f0a220d64b3f803702322c72014c01f00060044288843705560ce421286ff0d521b2422782930d1a00dc7a380fb29be00fc88e800500aa3bb458e8b5b02360304135401f80060aac3018011086e2f64617801f0d361414078870f10a644144248025a23a3bb2011c00307f6098c00884370c06597c7768023223a0fec1318011086e180c7bb80ef08423faa011c00307f6098c301801f04ee109400884372cfe150c19f84fd0d3a055c957401f8006004421b8435004a008c215854309fa1a8c0ab801f07f6098c30192ae804710d40018011086e008c61782ab0c064474b2f8eec804b0cfcb3f80310047000c008843700720fec069827704c612c420a96cb0a1a1a6c6df885901563faa00fc2cd17b20aac07886a314b1002e0048361003e002c011816b0c32008c0b1807311f9008e011801f0012002c1b08619003e01cc1eb88fc8047007c0e083d700120d540399337017e23f40a4400b804605ac0054023803e044c004836100e6007c47e8df8803f01cc014801f0017500c00580151f09007e039805300120d841aa9403252e0014039801f004605e40bd80891f6200cc03f80571ef60b847b9401f801600241b08c2f037e554c1aa8015000a) (q (ReplayFast.packedGroup 3 0x26003800104e601cc0f283430556004c025822f05ea447412e4005800e0004139807303ca095c1678007000209cc03981e5055648fc12e82630046541c05b852b00b2096c94f85432e2d0006000806303c9000600f8001000e01cc6074001800e0004039800b180614d413b80052d96216c3fe8a2317a5001629a8277000e01cc0408b27000a28dc0048c2b096e107c8754009800e28dc01e83070596026c47b8c18800b0a6c00a8235016200f406e85b501710006007800d000e01cc51b8073000e0024002852109ba2f4c2a580b70002370c747400f800e01cc559400d80e6001c290850910462f4a003c017001e) (ReplayFast.packedGroup 2 0x1000e09cc002800304b6095c0058009006d002e003800104e601cc0f2800504ae0b3c001825b05560bfc116923f04c6097402c81b307ee00b41094005800e0004139807303ca095c1a18005006e00e4004825b0022002c12e82632a0e0172005c007000209cc00882ab223a0d6417a84b5004d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34205 : (runProg 6 (evenMask 217) (s34205,get4 s34205 0) p34205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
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
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h26 h38 h64 h78 h91 h94 h96 h102 h103 h112 h116 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34205 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R (R Z7577 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z969 u91 91),(R Z5092 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2052 u38 38),(R (R Z5685 u38 38) u102 102),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2754 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4143 u38 38) u102 102),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u68 Z174 68)⟩,⟨Z1161,(R Z5216 u91 91),Z1161,Z1161⟩,⟨Z2210,Z5781,Z2210,Z2210⟩,⟨(R u121 Z2938 121),Z7023,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4374 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1363,(R (R (R Z5419 u38 38) u91 91) u102 102),Z1363,Z1363⟩,⟨Z2346,Z6114,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7179,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4566,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1698 65),(R (R Z5535 u103 103) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2597 116),(R Z6494 u94 94),(R u116 Z2597 116),(R u116 Z2597 116)⟩,⟨Z3538,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R (R Z7626 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z5114,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u57 Z2102 57),(R (R Z5701 u38 38) u102 102),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2809 53),Z6904,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4196 u91 91),(R (R Z7826 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1185,(R (R Z5248 u38 38) u102 102),Z1185,Z1185⟩,⟨Z2235,Z5815,Z2235,Z2235⟩,⟨(R u57 (R u26 Z2955 26) 57),Z7050,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4473 u38 38) u102 102),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1470,(R (R (R Z5450 u38 38) u91 91) u102 102),Z1470,Z1470⟩,⟨(R u15 Z2405 15),Z6224,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3234 u64 64),(R Z7205 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z718 15),Z4626,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1773,(R Z5559 u112 112),Z1773,Z1773⟩,⟨(R u116 Z2693 116),(R (R Z6597 u64 64) u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3575,Z7439,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3854,(R (R Z7686 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1070,Z5149,Z1070,Z1070⟩,⟨Z2147,(R Z5724 u103 103),Z2147,Z2147⟩,⟨Z2875,Z6928,Z2875,Z2875⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4236,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1223 96),(R Z5265 u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2268,(R Z5843 u112 112),Z2268,Z2268⟩,⟨(R u57 Z3012 57),(R Z7097 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4501 u38 38) u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1564,(R (R Z5474 u91 91) u112 112),Z1564,Z1564⟩,⟨(R u15 Z2421 15),Z6334,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3351,Z7259,Z3351,Z3351⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4686,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1836 4),(R (R (R Z5653 u38 38) u102 102) u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2715 116),Z6674,(R u116 Z2715 116),(R u116 Z2715 116)⟩,⟨Z3635,(R (R Z7478 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3880,(R (R Z7726 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R Z1127 u94 94),(R Z5172 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2176,(R Z5751 u103 103),Z2176,Z2176⟩,⟨(R u57 Z2918 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4334 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u26 Z1299 26),Z5288,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2302,Z6006,Z2302,Z2302⟩,⟨(R u116 Z3086 116),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4528 u103 103) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1638 96),(R Z5504 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2472,Z6422,Z2472,Z2472⟩,⟨Z3424,(R (R Z7289 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R Z911 u90 90),Z4724,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1981,(R (R Z5669 u38 38) u102 102),Z1981,Z1981⟩,⟨(R u117 Z2737 117),Z6750,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3718,Z7516,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R (R Z7587 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R Z5100 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z5689 u38 38) u102 102) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u53 Z2760 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z181 1),Z4150,(R (R Z7786 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1165,(R (R Z5223 u38 38) u102 102),Z1165,Z1165⟩,⟨Z2215,Z5787,Z2215,Z2215⟩,⟨(R u121 Z2943 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z436,Z4382,Z436,Z436⟩,⟨(R u26 Z1396 26),(R Z5423 u91 91),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2351,Z6134,Z2351,Z2351⟩,⟨(R Z3180 u64 64),Z7185,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4582,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1734 u38 38),(R Z5541 u103 103),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2601 116),(R (R Z6532 u64 64) u128 128),(R u116 Z2601 116),(R u116 Z2601 116)⟩,⟨Z3543,(R (R Z7369 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,(R Z7633 u94 94),(R u65 Z33 65)⟩,⟨(R u53 Z1030 53),(R (R Z5130 u38 38) u102 102),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u121 Z2119 121),(R (R Z5705 u38 38) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2819 53),Z6908,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R (R Z4206 u38 38) u102 102),Z7833,(R (R Z250 u14 14) u38 38)⟩,⟨(R Z1203 u32 32),(R (R Z5252 u38 38) u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2239,(R Z5819 u112 112),Z2239,Z2239⟩,⟨(R u121 Z2975 121),Z7071,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4478 u38 38) u102 102),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1485,(R (R Z5455 u91 91) u103 103),Z1485,Z1485⟩,⟨Z2409,(R Z6254 u94 94),Z2409,Z2409⟩,⟨Z3257,(R (R Z7226 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u15 Z722 15),Z4644,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1793,(R Z5566 u112 112),Z1793,Z1793⟩,⟨(R u116 Z2699 116),(R (R Z6628 u64 64) u128 128),(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3583,(R Z7450 u94 94),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3861,(R Z7693 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,Z5154,Z1090,Z1090⟩,⟨Z2156,(R Z5729 u103 103),Z2156,Z2156⟩,⟨(R Z2883 u64 64),Z6935,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4244,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1235,Z5269,Z1235,Z1235⟩,⟨Z2276,(R Z5849 u112 112),Z2276,Z2276⟩,⟨(R u121 Z3026 121),(R (R Z7106 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4505 u38 38) u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1568,(R (R Z5481 u91 91) u112 112),Z1568,Z1568⟩,⟨(R (R Z2450 u79 79) u112 112),(R (R Z6348 u64 64) u128 128),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3357,(R (R Z7264 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z843 65),Z4696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R (R (R Z5657 u38 38) u102 102) u103 103),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2721 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3645,Z7483,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3884,(R Z7738 u94 94),(R u68 Z162 68)⟩,⟨Z1134,Z5179,Z1134,Z1134⟩,⟨Z2181,Z5759,Z2181,Z2181⟩,⟨(R u57 Z2926 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4342 u91 91) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u26 Z1310 26),(R Z5293 u112 112),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2319,Z6034,Z2319,Z2319⟩,⟨(R u116 Z3093 116),(R (R Z7157 u64 64) u128 128),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4536 u103 103),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5522 u38 38) u102 102),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2479 u64 64),(R (R Z6448 u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3465,Z7301,Z3465,Z3465⟩⟩,⟨⟨(R Z916 u90 90),(R Z5058 u91 91),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1988,(R (R (R Z5673 u38 38) u102 102) u112 112),Z1988,Z1988⟩,⟨(R u117 Z2741 117),Z6787,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3726,(R Z7522 u94 94),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R Z7594 u94 94),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),Z5105,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R Z5693 u38 38) u102 102),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u117 Z2783 117),Z6886,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4170,(R (R Z7793 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1176,Z5227,Z1176,Z1176⟩,⟨Z2224,Z5795,Z2224,Z2224⟩,⟨(R u57 Z2947 57),Z7038,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4400,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1404,(R Z5429 u91 91),Z1404,Z1404⟩,⟨(R u78 Z2381 78),(R (R Z6168 u64 64) u128 128),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R Z3205 u128 128),Z7193,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4594 u112 112),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1746,Z5547,Z1746,Z1746⟩,⟨(R Z2634 u52 52),(R Z6550 u94 94),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3550,(R (R Z7394 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3830,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5134 u38 38) u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2126 121),(R (R Z5710 u103 103) u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2833 117),Z6913,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4214,(R (R Z7839 u64 64) u128 128),(R u78 Z268 78)⟩,⟨Z1211,(R (R Z5256 u38 38) u102 102),Z1211,Z1211⟩,⟨Z2243,Z5828,Z2243,Z2243⟩,⟨(R Z2998 u90 90),(R (R Z7081 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4486 u38 38) u102 102) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1497 u94 94),(R (R Z5461 u91 91) u103 103),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2413,(R (R Z6292 u64 64) u128 128),Z2413,Z2413⟩,⟨(R Z3261 u128 128),(R Z7238 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4658 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,(R Z5571 u112 112),Z1815,Z1815⟩,⟨(R u116 Z2704 116),(R (R Z6649 u64 64) u128 128),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3593,Z7457,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3868,Z7707,(R u4 Z144 4)⟩,⟨Z1105,Z5161,Z1105,Z1105⟩,⟨Z2163,(R (R Z5734 u103 103) u112 112),Z2163,Z2163⟩,⟨(R u116 Z2897 116),Z6941,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u4 Z347 4),Z4252,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),Z5275,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2289 u112 112),Z5862,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨(R u121 Z3037 121),Z7120,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4510 u38 38) u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1572 15),(R Z5487 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2456,(R Z6364 u94 94),Z2456,Z2456⟩,⟨Z3376,Z7273,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z854 65),Z4704,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1862 68),(R (R (R Z5661 u38 38) u102 102) u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),Z6716,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3686,(R Z7491 u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3935,(R Z7751 u94 94),(R u68 Z166 68)⟩,⟨Z1146,Z5192,Z1146,Z1146⟩,⟨Z2185,Z5764,Z2185,Z2185⟩,⟨(R u121 Z2930 121),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4350 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1342,Z5301,Z1342,Z1342⟩,⟨Z2323,(R Z6062 u94 94),Z2323,Z2323⟩,⟨Z3105,Z7164,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z683 78),(R Z4548 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z5526 u38 38) u102 102),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6474,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3472,(R (R Z7306 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨Z935,Z5065,Z935,Z935⟩,⟨Z2001,(R (R Z5677 u38 38) u102 102),Z2001,Z2001⟩,⟨(R u117 Z2745 117),Z6803,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3733,(R Z7528 u94 94),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R (R Z7604 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),Z5109,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2095 57),(R (R Z5697 u38 38) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2805 u102 102),Z6898,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z212 65),Z4182,Z7812,(R u65 Z212 65)⟩,⟨Z1180,Z5232,Z1180,Z1180⟩,⟨Z2230,(R Z5801 u112 112),Z2230,Z2230⟩,⟨(R u57 Z2951 57),Z7044,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z503,Z4416,Z503,Z503⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R (R Z5445 u38 38) u91 91) u102 102),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2401,Z6186,Z2401,Z2401⟩,⟨(R Z3209 u94 94),Z7199,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u15 Z714 15),Z4616,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1762,Z5553,Z1762,Z1762⟩,⟨(R u116 Z2646 116),(R (R (R Z6567 u64 64) u94 94) u128 128),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3568,(R (R Z7422 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3837,(R (R Z7677 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5140 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2140,(R Z5717 u103 103),Z2140,Z2140⟩,⟨(R u117 Z2845 117),Z6920,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z304,(R Z4226 u112 112),(R (R Z7847 u64 64) u128 128),Z304⟩,⟨(R u96 Z1217 96),(R Z5260 u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2259,Z5836,Z2259,Z2259⟩,⟨(R u57 Z3002 57),Z7090,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4494 u38 38) u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u26 Z1507 26),(R Z5467 u91 91),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u15 Z2417 15),(R Z6310 u94 94),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3335,(R Z7248 u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z765 15),Z4674,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1825 4),Z5582,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2709 116),Z6662,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3613,(R (R Z7473 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3876,Z7720,(R u4 Z153 4)⟩,⟨(R Z1123 u94 94),Z5166,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2169,(R Z5743 u103 103),Z2169,Z2169⟩,⟨(R Z2909 u128 128),(R Z6949 u94 94),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4324 u38 38) u91 91) u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u26 Z1290 26),Z5281,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2293 u112 112),Z5970,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R (R Z3073 u52 52) u64 64),(R (R Z7127 u64 64) u128 128),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4520 u103 103),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1588 96),(R (R Z5492 u91 91) u112 112),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2463,(R (R Z6400 u64 64) u128 128),Z2463,Z2463⟩,⟨Z3413,(R (R Z7282 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u26 Z882 26),Z4716,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u53 Z1885 53),(R (R (R Z5665 u38 38) u102 102) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2731 53),Z6734,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3696,Z7509,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4132 u91 91),(R Z7760 u94 94),(R u68 Z170 68)⟩,⟨Z1155,(R Z5212 u91 91),Z1155,Z1155⟩,⟨Z2189,(R Z5773 u112 112),Z2189,Z2189⟩,⟨(R u121 Z2934 121),Z7006,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4362 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1349,Z5308,Z1349,Z1349⟩,⟨Z2336,(R (R Z6098 u64 64) u128 128),Z2336,Z2336⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7171 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4559,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u1 Z1674 1),(R (R Z5530 u38 38) u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2560,(R (R Z6490 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3530,(R (R Z7342 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R Z964 u91 91),Z5072,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2035,(R (R Z5681 u38 38) u102 102),Z2035,Z2035⟩,⟨(R u117 Z2750 117),Z6826,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3739,(R (R Z7538 u64 64) u128 128),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3760,(R Z7578 u94 94),(R u1 Z11 1)⟩,⟨Z970,(R Z5094 u91 91),Z970,Z970⟩,⟨(R Z2053 u38 38),(R (R Z5686 u38 38) u102 102),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u53 Z2755 53),(R Z6845 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z175,(R (R Z4144 u38 38) u102 102),Z7777,Z175⟩,⟨Z1162,(R Z5219 u91 91),Z1162,Z1162⟩,⟨Z2212,Z5784,Z2212,Z2212⟩,⟨(R u121 Z2939 121),Z7024,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4376 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1364,(R (R Z5420 u91 91) u103 103),Z1364,Z1364⟩,⟨Z2347,Z6122,Z2347,Z2347⟩,⟨Z3158,Z7182,Z3158,Z3158⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4572,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1700 65),(R Z5538 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2598 116),Z6501,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3539,Z7364,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,Z7627,(R u65 Z30 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R (R Z5127 u38 38) u102 102) u103 103),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u121 Z2112 121),(R (R Z5702 u38 38) u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2810 53),Z6905,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z225,Z4197,Z7827,Z225⟩,⟨Z1186,(R (R Z5249 u38 38) u102 102),Z1186,Z1186⟩,⟨Z2236,Z5816,Z2236,Z2236⟩,⟨(R u57 (R u26 Z2956 26) 57),(R (R Z7052 u64 64) u128 128),(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4474 u38 38) u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1471,(R (R (R Z5451 u38 38) u91 91) u102 102),Z1471,Z1471⟩,⟨Z2406,(R (R Z6232 u64 64) u128 128),Z2406,Z2406⟩,⟨(R Z3235 u64 64),(R (R Z7214 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4628,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1782,Z5562,Z1782,Z1782⟩,⟨(R u116 Z2694 116),(R (R Z6598 u64 64) u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3577,Z7441,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3858,(R Z7688 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R Z5150 u112 112),Z1076,Z1076⟩,⟨Z2149,(R (R Z5725 u103 103) u112 112),Z2149,Z2149⟩,⟨(R (R Z2880 u52 52) u64 64),Z6929,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z334,Z4238,Z334,Z334⟩,⟨(R u96 Z1226 96),(R Z5266 u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2270,(R Z5845 u112 112),Z2270,Z2270⟩,⟨(R u57 Z3013 57),Z7098,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4502 u38 38) u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u15 Z1565 15),(R Z5476 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2439,Z6338,Z2439,Z2439⟩,⟨Z3352,Z7260,Z3352,Z3352⟩⟩,⟨⟨Z811,Z4688,Z811,Z811⟩,⟨(R u68 Z1848 68),(R (R (R Z5654 u38 38) u102 102) u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u116 Z2716 116),Z6678,(R u116 Z2716 116),(R u116 Z2716 116)⟩,⟨Z3637,Z7479,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3881,Z7727,(R u68 Z159 68)⟩,⟨(R Z1128 u94 94),(R Z5174 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2177,(R Z5752 u103 103),Z2177,Z2177⟩,⟨(R u57 Z2920 57),(R Z6982 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4336 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u26 Z1300 26),Z5289,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2313,Z6014,Z2313,Z2313⟩,⟨(R u116 Z3087 116),Z7142,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4530 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1640 96),(R Z5506 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2475 u64 64),Z6426,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3425,(R (R Z7291 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z913,Z4726,Z913,Z913⟩,⟨Z1982,(R (R Z5670 u38 38) u102 102),Z1982,Z1982⟩,⟨(R u117 Z2738 117),Z6760,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3719,Z7517,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R Z7588 u94 94),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),(R Z5101 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R (R Z5690 u38 38) u102 102) u112 112),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u53 Z2762 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z182 1),Z4158,Z7788,(R u1 Z182 1)⟩,⟨Z1169,(R Z5224 u103 103),Z1169,Z1169⟩,⟨Z2219,(R Z5789 u112 112),Z2219,Z2219⟩,⟨(R u121 Z2944 121),Z7031,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z440,Z4386,Z440,Z440⟩,⟨(R u26 Z1397 26),(R (R Z5424 u91 91) u112 112),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2354,Z6150,Z2354,Z2354⟩,⟨(R Z3181 u64 64),(R (R Z7187 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4584,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1735 u38 38),Z5542,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2602 116),(R Z6533 u94 94),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3546,(R (R Z7387 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R (R Z7642 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z5131 u38 38) u102 102) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2121 121),(R (R Z5706 u38 38) u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2820 53),Z6910,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R (R Z4208 u38 38) u102 102),Z7834,(R (R Z253 u14 14) u38 38)⟩,⟨(R Z1207 u32 32),(R (R Z5253 u38 38) u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2240,(R Z5821 u112 112),Z2240,Z2240⟩,⟨(R u121 Z2977 121),Z7076,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z546,(R (R Z4480 u38 38) u102 102),Z546,Z546⟩,⟨Z1487,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1487,Z1487⟩,⟨(R u15 Z2410 15),Z6258,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3258 u128 128),(R Z7228 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z723 15),Z4646,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1805,(R Z5567 u112 112),Z1805,Z1805⟩,⟨(R u116 Z2700 116),Z6630,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3585,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3862,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,Z5155,Z1093,Z1093⟩,⟨Z2158,(R Z5730 u103 103),Z2158,Z2158⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z6936 u94 94),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4246,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5270 u112 112),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2278,(R Z5851 u112 112),Z2278,Z2278⟩,⟨(R u121 Z3027 121),(R (R Z7117 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4506 u38 38) u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1569 15),(R Z5482 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6350,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3359,Z7267,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),Z4698,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),(R (R (R Z5658 u38 38) u102 102) u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2722 53),(R (R Z6698 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3651,(R (R Z7485 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3885,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u68 Z163 68)⟩,⟨Z1135,Z5181,Z1135,Z1135⟩,⟨Z2182,Z5760,Z2182,Z2182⟩,⟨(R u57 Z2927 57),(R Z6992 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4344 u91 91) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u26 Z1311 26),(R Z5294 u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2320,Z6038,Z2320,Z2320⟩,⟨Z3094,Z7158,Z3094,Z3094⟩⟩,⟨⟨(R u78 Z679 78),(R Z4538 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z5523 u38 38) u102 102),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R Z2480 u64 64),(R Z6454 u94 94),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3467,Z7302,Z3467,Z3467⟩⟩,⟨⟨Z917,Z5059,Z917,Z917⟩,⟨Z1990,(R (R Z5674 u38 38) u102 102),Z1990,Z1990⟩,⟨(R u117 Z2742 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3727,(R Z7525 u94 94),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R (R (R Z7596 u64 64) u94 94) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),Z5106,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2083,(R (R Z5694 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u117 Z2784 117),Z6888,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4174,(R (R Z7795 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1177,(R Z5228 u112 112),Z1177,Z1177⟩,⟨Z2225,(R Z5796 u112 112),Z2225,Z2225⟩,⟨(R u57 Z2948 57),Z7039,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4402,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1419 u32 32),(R Z5430 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u78 Z2384 78),Z6170,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7196,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4598,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1752,Z5548,Z1752,Z1752⟩,⟨(R Z2635 u52 52),(R Z6553 u94 94),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3563,(R (R Z7396 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3832,(R (R Z7659 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5135 u38 38) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2128 121),(R Z5714 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2834 117),Z6914,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z277 u102 102),Z4216,(R (R Z7841 u64 64) u128 128),(R Z277 u102 102)⟩,⟨Z1212,(R (R Z5257 u38 38) u102 102),Z1212,Z1212⟩,⟨Z2245,Z5830,Z2245,Z2245⟩,⟨Z2999,(R Z7085 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4488 u38 38) u102 102) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1498 u94 94),(R (R Z5462 u91 91) u103 103),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u15 Z2414 15),Z6294,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3263,Z7242,Z3263,Z3263⟩⟩,⟨⟨(R u15 Z729 15),(R Z4660 u112 112),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1816 u103 103),Z5573,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u116 Z2705 116),(R (R Z6652 u64 64) u128 128),(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3594,Z7458,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3873,Z7708,(R u4 Z145 4)⟩,⟨Z1114,Z5162,Z1114,Z1114⟩,⟨Z2164,(R (R Z5736 u103 103) u112 112),Z2164,Z2164⟩,⟨(R u116 Z2898 116),Z6942,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4314 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),Z5276,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2290 u112 112),Z5868,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R u121 Z3039 121),Z7122,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4512 u38 38) u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u15 Z1573 15),(R (R Z5488 u91 91) u112 112),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2458,Z6366,Z2458,Z2458⟩,⟨Z3380,(R (R Z7277 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z859,Z4706,Z859,Z859⟩,⟨(R u116 (R u68 Z1863 68) 116),(R (R (R Z5662 u38 38) u102 102) u103 103),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u53 Z2727 53),Z6722,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3690,Z7492,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4122,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u68 Z167 68)⟩,⟨Z1151,(R Z5208 u91 91),Z1151,Z1151⟩,⟨Z2186,(R Z5769 u112 112),Z2186,Z2186⟩,⟨(R u121 Z2931 121),Z7003,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4354 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1343,Z5302,Z1343,Z1343⟩,⟨Z2325,Z6074,Z2325,Z2325⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7166 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4552 u103 103),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1659,(R (R Z5527 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6478,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3493,(R (R Z7319 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z938,(R Z5066 u112 112),Z938,Z938⟩,⟨Z2002,(R (R Z5678 u38 38) u102 102),Z2002,Z2002⟩,⟨(R u117 Z2747 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3735,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3791,Z7613,(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),Z5111,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2097 57),(R (R Z5698 u38 38) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2806,(R (R Z6900 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z213 65),Z4184,(R (R Z7814 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1181,Z5233,Z1181,Z1181⟩,⟨Z2232,Z5807,Z2232,Z2232⟩,⟨(R u57 Z2952 57),Z7045,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4418,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1447,(R (R (R Z5446 u38 38) u91 91) u102 102),Z1447,Z1447⟩,⟨Z2402,(R Z6194 u94 94),Z2402,Z2402⟩,⟨Z3211,(R (R Z7201 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z715 15),Z4618,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1763 u102 102),Z5555,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2648 116),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3570,(R (R Z7433 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3839,(R (R Z7681 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5144 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2141,(R (R Z5718 u103 103) u112 112),Z2141,Z2141⟩,⟨(R u117 Z2847 117),Z6923,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4228 u112 112),(R (R Z7850 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1218,(R (R Z5261 u103 103) u112 112),Z1218,Z1218⟩,⟨Z2264,Z5837,Z2264,Z2264⟩,⟨(R u57 Z3003 57),Z7091,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4496 u38 38) u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1509,(R Z5469 u91 91),Z1509,Z1509⟩,⟨Z2418,Z6318,Z2418,Z2418⟩,⟨Z3337,(R Z7253 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z767 15),Z4678,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1827 4),Z5583,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2710 116),(R (R Z6670 u64 64) u128 128),(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3620,Z7474,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3877,(R (R Z7722 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R Z1124 u94 94),Z5168,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2171,(R Z5745 u103 103),Z2171,Z2171⟩,⟨(R u57 Z2914 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4326 u91 91) u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u26 Z1291 26),Z5282,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2294 u112 112),Z5982,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z7128 u94 94),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4522 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1594,(R (R Z5493 u91 91) u112 112),Z1594,Z1594⟩,⟨Z2465,(R Z6410 u94 94),Z2465,Z2465⟩,⟨Z3417,Z7284,Z3417,Z3417⟩⟩,⟨⟨Z887,Z4718,Z887,Z887⟩,⟨(R u117 Z1914 117),(R (R Z5666 u38 38) u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2732 53),Z6736,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3707,(R (R Z7511 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4134,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u68 Z171 68)⟩,⟨Z1156,(R Z5213 u91 91),Z1156,Z1156⟩,⟨Z2191,Z5774,Z2191,Z2191⟩,⟨(R u121 Z2935 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4364 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1352,Z5309,Z1352,Z1352⟩,⟨Z2342,(R (R Z6100 u64 64) u128 128),Z2342,Z2342⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7173,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4560,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1689 65),(R (R Z5531 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2581 u52 52),(R (R Z6491 u64 64) u128 128),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3531,(R (R Z7352 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z966,(R Z5088 u91 91),Z966,Z966⟩,⟨Z2038,(R (R Z5682 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u117 Z2751 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3741,(R (R Z7551 u64 64) u128 128),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3761,Z7584,(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R (R Z5095 u91 91) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2056 u38 38),(R (R (R Z5687 u38 38) u102 102) u112 112),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u53 Z2757 53),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4146 u103 103),(R (R Z7781 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1163,(R Z5220 u91 91),Z1163,Z1163⟩,⟨Z2213,Z5785,Z2213,Z2213⟩,⟨(R u121 Z2940 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4378 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1367,(R Z5421 u91 91),Z1367,Z1367⟩,⟨Z2348,Z6126,Z2348,Z2348⟩,⟨Z3175,Z7183,Z3175,Z3175⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4574,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1706,(R Z5539 u103 103),Z1706,Z1706⟩,⟨(R u116 Z2599 116),Z6524,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3540,Z7365,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3809,(R (R Z7629 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5128 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u121 Z2115 121),(R (R Z5703 u38 38) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2817 53),Z6906,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z228,Z4198,(R (R Z7829 u64 64) u128 128),Z228⟩,⟨Z1195,(R (R Z5250 u38 38) u102 102),Z1195,Z1195⟩,⟨Z2237,(R Z5817 u112 112),Z2237,Z2237⟩,⟨(R u121 Z2973 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4475 u38 38) u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1472,(R (R (R Z5452 u38 38) u91 91) u102 102),Z1472,Z1472⟩,⟨Z2407,Z6234,Z2407,Z2407⟩,⟨Z3237,(R Z7217 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u15 Z720 15),Z4638,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1787,Z5563,Z1787,Z1787⟩,⟨(R u116 Z2697 116),(R (R Z6600 u64 64) u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3579,(R (R Z7443 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3859,(R Z7689 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,Z5152,Z1087,Z1087⟩,⟨Z2151,(R Z5727 u103 103),Z2151,Z2151⟩,⟨(R (R Z2881 u52 52) u64 64),(R (R Z6931 u64 64) u128 128),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4240,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1228 96),(R Z5267 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2271,(R Z5846 u112 112),Z2271,Z2271⟩,⟨(R u57 Z3014 57),Z7103,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4503 u38 38) u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1566,(R Z5477 u91 91),Z1566,Z1566⟩,⟨(R (R Z2448 u103 103) u112 112),Z6340,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3353,Z7261,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),Z4690,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),(R (R (R Z5655 u38 38) u102 102) u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u116 Z2717 116),(R (R Z6685 u64 64) u128 128),(R u116 Z2717 116),(R u116 Z2717 116)⟩,⟨Z3641,Z7480,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3882,(R (R Z7729 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1129,(R Z5176 u112 112),Z1129,Z1129⟩,⟨Z2178,(R Z5754 u112 112),Z2178,Z2178⟩,⟨(R u57 Z2921 57),Z6988,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4338 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u26 Z1302 26),Z5290,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2316,(R (R Z6026 u64 64) u128 128),Z2316,Z2316⟩,⟨Z3088,(R (R Z7144 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z644,(R Z4532 u103 103),Z644,Z644⟩,⟨(R u96 Z1649 96),(R Z5508 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2477 u64 64),Z6440,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3427,(R Z7297 u94 94),Z3427,Z3427⟩⟩,⟨⟨(R Z914 u90 90),Z4730,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1984,(R (R Z5671 u38 38) u102 102),Z1984,Z1984⟩,⟨(R u117 Z2739 117),Z6761,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3721,Z7518,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R Z7589 u94 94),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),(R (R Z5103 u38 38) u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z5691 u38 38) u102 102) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2780 117),Z6878,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4162 u112 112),(R (R Z7790 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1172,Z5225,Z1172,Z1172⟩,⟨Z2220,Z5792,Z2220,Z2220⟩,⟨(R u121 Z2945 121),(R (R Z7033 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4394 u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u26 Z1398 26),(R Z5425 u91 91),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2360,Z6154,Z2360,Z2360⟩,⟨(R Z3182 u64 64),Z7191,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),Z4586,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1736,(R Z5544 u112 112),Z1736,Z1736⟩,⟨Z2611,(R Z6534 u94 94),Z2611,Z2611⟩,⟨Z3547,(R (R Z7391 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3828,(R Z7648 u94 94),Z35⟩,⟨(R u53 Z1033 53),(R (R Z5132 u38 38) u102 102),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u121 Z2123 121),(R (R Z5707 u38 38) u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2821 53),Z6911,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z4210 u103 103),(R (R Z7836 u64 64) u128 128),(R (R Z254 u14 14) u38 38)⟩,⟨(R Z1208 u32 32),(R (R Z5254 u38 38) u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2241,(R Z5822 u112 112),Z2241,Z2241⟩,⟨(R u121 Z2978 121),Z7077,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4482 u38 38) u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1495 u94 94),(R (R Z5458 u91 91) u103 103),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u15 Z2411 15),Z6278,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3259 u128 128),Z7229,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4654 u112 112),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1813 u103 103),(R Z5568 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u116 Z2701 116),Z6634,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3589,Z7455,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3863,Z7702,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,Z5156,Z1098,Z1098⟩,⟨Z2159,(R Z5731 u103 103),Z2159,Z2159⟩,⟨(R u116 Z2892 116),Z6937,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u4 Z345 4),Z4248,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5273,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2282,(R Z5852 u112 112),Z2282,Z2282⟩,⟨(R u121 Z3028 121),(R Z7118 u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4507 u38 38) u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u15 Z1570 15),(R Z5485 u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6358,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3373,Z7269,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),Z4700,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),(R (R (R Z5659 u38 38) u102 102) u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),(R (R Z6700 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3683,(R (R Z7487 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3886,(R Z7745 u94 94),(R u68 Z164 68)⟩,⟨Z1137,Z5185,Z1137,Z1137⟩,⟨Z2183,(R Z5761 u112 112),Z2183,Z2183⟩,⟨(R u57 Z2928 57),(R Z6997 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z384,(R Z4346 u91 91),Z384,Z384⟩,⟨(R u26 Z1312 26),(R Z5296 u112 112),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2321,Z6042,Z2321,Z2321⟩,⟨(R u116 Z3098 116),Z7160,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4542 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z5524 u38 38) u102 102),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6462,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3470,Z7303,Z3470,Z3470⟩⟩,⟨⟨Z922,(R (R Z5061 u38 38) u102 102),Z922,Z922⟩,⟨Z1995,(R (R Z5675 u38 38) u102 102),Z1995,Z1995⟩,⟨(R u117 Z2743 117),Z6798,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3729,(R Z7526 u94 94),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,Z7601,(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),Z5107,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2086 57),(R (R Z5695 u38 38) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2786 117),Z6893,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4178,(R (R Z7802 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1178,Z5229,Z1178,Z1178⟩,⟨Z2226,(R Z5798 u112 112),Z2226,Z2226⟩,⟨(R u57 Z2949 57),Z7040,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z493,Z4410,Z493,Z493⟩,⟨(R u96 Z1438 96),(R (R (R (R Z5443 u38 38) u91 91) u102 102) u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u78 Z2393 78),Z6174,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7197,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z712 15),Z4606,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1760 u102 102),Z5549,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2639,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2639,Z2639⟩,⟨Z3564,Z7400,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3833,(R (R Z7666 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5136 u38 38) u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2136,(R Z5715 u103 103),Z2136,Z2136⟩,⟨(R u117 Z2836 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z281,Z4220,Z7843,Z281⟩,⟨(R u96 Z1213 96),(R Z5258 u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2248,Z5833,Z2248,Z2248⟩,⟨(R u57 Z3000 57),Z7086,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4490 u38 38) u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1499,(R (R Z5463 u91 91) u103 103),Z1499,Z1499⟩,⟨Z2415,Z6298,Z2415,Z2415⟩,⟨Z3317,Z7245,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),(R Z4666 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1818,Z5575,Z1818,Z1818⟩,⟨(R u116 Z2706 116),Z6654,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3595,(R (R Z7460 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3874,(R (R Z7717 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1115,Z5163,Z1115,Z1115⟩,⟨Z2166,(R (R Z5737 u103 103) u112 112),Z2166,Z2166⟩,⟨Z2901,Z6943,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z352 4),(R Z4316 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5277,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2291 u112 112),Z5872,(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3052,Z7123,Z3052,Z3052⟩⟩,⟨⟨Z595,(R Z4514 u103 103),Z595,Z595⟩,⟨(R u96 Z1581 96),(R (R Z5489 u91 91) u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2459,Z6378,Z2459,Z2459⟩,⟨Z3382,Z7278,Z3382,Z3382⟩⟩,⟨⟨Z864,Z4708,Z864,Z864⟩,⟨(R u116 (R u68 Z1864 68) 116),(R (R Z5663 u38 38) u102 102),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u53 Z2728 53),Z6725,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3691,Z7498,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4124,(R Z7756 u94 94),(R u68 Z168 68)⟩,⟨Z1153,(R (R (R Z5210 u38 38) u91 91) u102 102),Z1153,Z1153⟩,⟨Z2187,(R Z5770 u112 112),Z2187,Z2187⟩,⟨(R u121 Z2932 121),Z7004,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4356 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,Z5303,Z1346,Z1346⟩,⟨Z2328,Z6086,Z2328,Z2328⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7167,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4554,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u1 Z1663 1),(R (R Z5528 u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6484,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3498,(R (R Z7331 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨Z942,Z5069,Z942,Z942⟩,⟨Z2003,(R (R Z5679 u38 38) u102 102),Z2003,Z2003⟩,⟨(R u117 Z2748 117),(R Z6808 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3737,Z7531,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3792,(R (R Z7617 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z5112,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u57 Z2099 57),(R (R Z5699 u38 38) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2807 53),Z6901,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4186,Z7820,(R u65 Z214 65)⟩,⟨Z1182,Z5234,Z1182,Z1182⟩,⟨Z2233,Z5812,Z2233,Z2233⟩,⟨(R u57 (R u26 Z2953 26) 57),Z7047,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨Z517,(R (R (R Z4470 u38 38) u102 102) u103 103),Z517,Z517⟩,⟨Z1450,(R (R (R (R Z5447 u38 38) u91 91) u102 102) u112 112),Z1450,Z1450⟩,⟨Z2403,Z6213,Z2403,Z2403⟩,⟨(R Z3232 u64 64),Z7202,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4622 u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1764 u102 102),Z5556,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u116 Z2649 116),Z6581,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3572,(R Z7434 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3840,Z7682,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5146 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2143,(R Z5721 u103 103),Z2143,Z2143⟩,⟨(R Z2857 u103 103),Z6926,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4230,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u96 Z1219 96),(R Z5263 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2266,(R Z5841 u112 112),Z2266,Z2266⟩,⟨(R u57 Z3010 57),(R (R Z7094 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4498 u38 38) u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u26 Z1518 26),(R Z5471 u91 91),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u15 Z2419 15),Z6326,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3339,(R Z7254 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4682,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1831 4),Z5584,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2713 116),(R (R Z6672 u64 64) u128 128),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3632,Z7475,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3878,Z7723,(R u4 Z155 4)⟩,⟨Z1125,Z5169,Z1125,Z1125⟩,⟨Z2173,(R Z5748 u103 103),Z2173,Z2173⟩,⟨(R u57 Z2916 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4328 u91 91) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u26 Z1293 26),Z5283,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2295,(R Z5990 u94 94),Z2295,Z2295⟩,⟨(R Z3075 u64 64),(R Z7131 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4524 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5498 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2467,Z6414,Z2467,Z2467⟩,⟨Z3420,(R (R Z7286 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨Z897,Z4720,Z897,Z897⟩,⟨(R u117 Z1917 117),(R (R Z5667 u38 38) u102 102),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2735 53),Z6740,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3710,(R Z7512 u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4141 u38 38) u102 102),(R Z7763 u94 94),(R u68 Z172 68)⟩,⟨Z1158,(R Z5214 u91 91),Z1158,Z1158⟩,⟨Z2198,Z5775,Z2198,Z2198⟩,⟨(R u121 Z2936 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4366 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1353,Z5310,Z1353,Z1353⟩,⟨Z2344,Z6102,Z2344,Z2344⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7176,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4562 u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1692 65),(R Z5532 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2582 u52 52),(R (R Z6492 u64 64) u128 128),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3534,(R Z7353 u94 94),Z3534,Z3534⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5090 u38 38) u91 91) u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2039,(R (R Z5683 u38 38) u102 102),Z2039,Z2039⟩,⟨(R u117 Z2752 117),(R Z6829 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3756,(R (R Z7556 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3762,Z7585,(R u1 Z13 1)⟩,⟨(R u4 Z976 4),(R Z5099 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z5688 u38 38) u102 102) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u53 Z2758 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4148 u103 103),Z7782,(R u1 Z180 1)⟩,⟨Z1164,(R Z5221 u91 91),Z1164,Z1164⟩,⟨Z2214,Z5786,Z2214,Z2214⟩,⟨(R u121 Z2942 121),Z7028,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4380 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1394,(R Z5422 u91 91),Z1394,Z1394⟩,⟨Z2349,(R Z6130 u94 94),Z2349,Z2349⟩,⟨(R Z3179 u64 64),Z7184,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4578,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1712,(R Z5540 u103 103),Z1712,Z1712⟩,⟨(R u116 Z2600 116),(R (R Z6529 u64 64) u128 128),(R u116 Z2600 116),(R u116 Z2600 116)⟩,⟨Z3542,Z7367,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R (R Z7631 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),(R (R Z5129 u38 38) u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2117 121),(R (R Z5704 u38 38) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2818 53),(R Z6907 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4200,(R (R Z7831 u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1198,(R (R (R Z5251 u38 38) u102 102) u112 112),Z1198,Z1198⟩,⟨Z2238,(R Z5818 u112 112),Z2238,Z2238⟩,⟨(R u121 Z2974 121),Z7069,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4476 u38 38) u102 102),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1473,(R (R (R Z5453 u38 38) u91 91) u102 102),Z1473,Z1473⟩,⟨(R u15 Z2408 15),Z6246,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3256,Z7223,Z3256,Z3256⟩⟩,⟨⟨(R u15 Z721 15),Z4642,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1789,Z5564,Z1789,Z1789⟩,⟨(R u116 Z2698 116),(R (R Z6626 u64 64) u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3582,(R Z7444 u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3860,(R Z7691 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,Z5153,Z1088,Z1088⟩,⟨Z2154,(R Z5728 u103 103),Z2154,Z2154⟩,⟨(R Z2882 u52 52),Z6933,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u4 Z339 4),Z4242,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1231,Z5268,Z1231,Z1231⟩,⟨Z2272,(R Z5848 u112 112),Z2272,Z2272⟩,⟨(R u57 Z3015 57),Z7104,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4504 u38 38) u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u15 Z1567 15),(R Z5479 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R Z6346 u64 64) u128 128),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3355,Z7262,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z840 65),Z4692,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),(R (R (R (R Z5656 u38 38) u102 102) u103 103) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u116 Z2718 116),(R (R Z6686 u64 64) u128 128),(R u116 Z2718 116),(R u116 Z2718 116)⟩,⟨Z3642,(R (R Z7482 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3883,(R (R Z7731 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1132,(R Z5177 u112 112),Z1132,Z1132⟩,⟨Z2180,Z5757,Z2180,Z2180⟩,⟨(R u57 Z2922 57),Z6989,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4340 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u26 Z1305 26),Z5291,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2318,(R (R Z6028 u64 64) u128 128),Z2318,Z2318⟩,⟨(R u116 Z3092 116),(R (R Z7151 u64 64) u128 128),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z645,(R Z4534 u103 103),Z645,Z645⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5521 u38 38) u102 102) u103 103),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2478 u64 64),(R (R Z6446 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3462,Z7298,Z3462,Z3462⟩⟩,⟨⟨(R Z915 u90 90),Z4732,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1986,(R (R Z5672 u38 38) u102 102),Z1986,Z1986⟩,⟨(R u117 Z2740 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3722,(R (R Z7521 u64 64) u128 128),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R Z7593 u94 94),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z5104 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z2081 u103 103) u112 112),(R (R (R Z5692 u38 38) u102 102) u112 112),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u117 Z2781 117),(R (R Z6882 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z187 1),Z4166,Z7791,(R u1 Z187 1)⟩,⟨Z1175,Z5226,Z1175,Z1175⟩,⟨Z2222,Z5794,Z2222,Z2222⟩,⟨Z2946,(R (R Z7035 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z473 78),Z4398,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1403,(R Z5428 u91 91),Z1403,Z1403⟩,⟨Z2380,(R (R Z6166 u64 64) u128 128),Z2380,Z2380⟩,⟨Z3183,(R Z7192 u94 94),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z709 15),Z4590,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1738 u38 38),Z5545,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2613,(R Z6546 u94 94),Z2613,Z2613⟩,⟨Z3548,Z7392,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3829,(R Z7649 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5133 u38 38) u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2125 121),(R Z5709 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2822 53),Z6912,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4212 u103 103),Z7837,(R u78 Z262 78)⟩,⟨(R u96 Z1210 96),(R (R Z5255 u38 38) u102 102),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2242,Z5824,Z2242,Z2242⟩,⟨(R u121 Z2980 121),Z7079,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4484 u38 38) u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1496 u94 94),(R (R Z5460 u91 91) u103 103),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2412,Z6284,Z2412,Z2412⟩,⟨(R Z3260 u128 128),(R (R Z7237 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4656 u112 112),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1814 u103 103),(R Z5570 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u116 Z2703 116),Z6638,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3591,Z7456,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,(R (R Z7704 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,(R Z5158 u112 112),Z1103,Z1103⟩,⟨Z2162,(R (R Z5733 u103 103) u112 112),Z2162,Z2162⟩,⟨Z2895,Z6940,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z346 4),Z4250,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),Z5274,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2284,Z5856,Z2284,Z2284⟩,⟨(R u121 Z3036 121),Z7119,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4508 u38 38) u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1571,(R Z5486 u91 91),Z1571,Z1571⟩,⟨Z2455,(R Z6362 u94 94),Z2455,Z2455⟩,⟨Z3375,(R (R Z7271 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),Z4702,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R (R (R Z5660 u38 38) u102 102) u103 103),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u53 Z2725 53),(R (R Z6708 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3684,Z7490,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3914 u91 91),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u68 Z165 68)⟩,⟨Z1141,Z5186,Z1141,Z1141⟩,⟨Z2184,Z5762,Z2184,Z2184⟩,⟨(R u57 Z2929 57),(R Z6998 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z387,(R Z4348 u91 91),Z387,Z387⟩,⟨(R u26 Z1313 26),(R Z5297 u112 112),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2322,Z6054,Z2322,Z2322⟩,⟨(R Z3101 u128 128),(R (R Z7162 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4546 u103 103),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z5525 u38 38) u102 102) u112 112),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6466,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3471,Z7304,Z3471,Z3471⟩⟩,⟨⟨Z932,Z5063,Z932,Z932⟩,⟨Z1998,(R (R Z5676 u38 38) u102 102),Z1998,Z1998⟩,⟨(R u117 Z2744 117),Z6799,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3732,(R Z7527 u94 94),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3787,Z7602,(R u65 Z24 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z5108 u112 112),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u57 Z2089 57),(R (R Z5696 u38 38) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2788 117),Z6895,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4180,(R (R Z7807 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1179,Z5231,Z1179,Z1179⟩,⟨Z2228,(R Z5800 u112 112),Z2228,Z2228⟩,⟨(R u57 (R u26 Z2950 26) 57),Z7042,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4414,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 Z1439 96),(R (R (R Z5444 u38 38) u91 91) u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6178,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7198,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4610,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1761 u102 102),(R Z5552 u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2645 116),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3566,(R (R Z7410 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3835,(R (R Z7672 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5137 u38 38) u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2138,(R Z5716 u103 103),Z2138,Z2138⟩,⟨(R u117 Z2843 117),Z6917,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4224,(R (R Z7845 u64 64) u128 128),(R u15 Z301 15)⟩,⟨(R u96 Z1216 96),(R Z5259 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2254,Z5835,Z2254,Z2254⟩,⟨(R u57 Z3001 57),Z7089,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4492 u38 38) u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u26 Z1505 26),(R (R Z5466 u91 91) u112 112),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u15 Z2416 15),Z6302,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3331,(R (R Z7247 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z758,(R Z4668 u112 112),Z758,Z758⟩,⟨(R u4 Z1822 4),Z5576,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2707 116),Z6658,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3596,(R (R Z7467 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3875,Z7718,(R u4 Z152 4)⟩,⟨Z1118,(R Z5165 u112 112),Z1118,Z1118⟩,⟨Z2167,(R Z5741 u103 103),Z2167,Z2167⟩,⟨(R u116 Z2904 116),(R (R Z6945 u64 64) u128 128),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4322 u38 38) u91 91) u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u26 Z1289 26),(R Z5278 u112 112),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2292,Z5954,Z2292,Z2292⟩,⟨Z3068,Z7124,Z3068,Z3068⟩⟩,⟨⟨Z599,(R Z4518 u103 103),Z599,Z599⟩,⟨(R u96 Z1583 96),(R (R Z5490 u91 91) u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2461,(R (R Z6398 u64 64) u128 128),Z2461,Z2461⟩,⟨Z3412,Z7280,Z3412,Z3412⟩⟩,⟨⟨(R u26 Z869 26),Z4714,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1871,(R (R Z5664 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u53 Z2729 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3692,(R (R Z7500 u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4130 u91 91),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u68 Z169 68)⟩,⟨Z1154,(R (R Z5211 u91 91) u103 103),Z1154,Z1154⟩,⟨Z2188,(R Z5772 u112 112),Z2188,Z2188⟩,⟨(R u121 Z2933 121),Z7005,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4358 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1347,Z5305,Z1347,Z1347⟩,⟨Z2334,Z6092,Z2334,Z2334⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7169 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4557,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u1 Z1668 1),(R (R Z5529 u38 38) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6489 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3503,Z7334,Z3503,Z3503⟩⟩,⟨⟨Z956,Z5071,Z956,Z956⟩,⟨Z2030,(R (R (R Z5680 u38 38) u102 102) u112 112),Z2030,Z2030⟩,⟨(R u117 Z2749 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3738,Z7536,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3801,(R (R Z7622 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),Z5113,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2100 57),(R (R Z5700 u38 38) u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2808 53),Z6902,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4194 u91 91),(R (R Z7822 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1183,(R (R (R Z5247 u38 38) u102 102) u103 103),Z1183,Z1183⟩,⟨Z2234,Z5814,Z2234,Z2234⟩,⟨(R u57 Z2954 57),Z7048,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z523,(R (R (R Z4472 u38 38) u102 102) u103 103),Z523,Z523⟩,⟨Z1469,(R (R (R Z5448 u38 38) u91 91) u102 102),Z1469,Z1469⟩,⟨Z2404,Z6218,Z2404,Z2404⟩,⟨(R Z3233 u64 64),Z7204,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4624 u112 112),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1765,Z5557,Z1765,Z1765⟩,⟨Z2665,Z6582,Z2665,Z2665⟩,⟨Z3574,Z7438,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3841,(R (R Z7684 u64 64) u128 128),Z88⟩,⟨(R u117 Z1069 117),Z5148,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2145,(R Z5723 u103 103),Z2145,Z2145⟩,⟨Z2859,Z6927,Z2859,Z2859⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4234,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1222 96),(R Z5264 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2267,(R Z5842 u112 112),Z2267,Z2267⟩,⟨(R u57 Z3011 57),Z7096,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4500 u38 38) u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1553,(R Z5473 u91 91),Z1553,Z1553⟩,⟨(R u15 Z2420 15),Z6330,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3341,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4684,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1833 4),Z5586,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2714 116),Z6673,(R u116 Z2714 116),(R u116 Z2714 116)⟩,⟨Z3633,Z7476,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3879,Z7724,(R u4 Z157 4)⟩,⟨(R Z1126 u94 94),Z5170,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2175,(R Z5750 u103 103),Z2175,Z2175⟩,⟨(R u57 Z2917 57),Z6973,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4330 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u26 Z1296 26),(R Z5285 u112 112),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2299,Z5994,Z2299,Z2299⟩,⟨(R Z3076 u52 52),(R Z7133 u94 94),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4526 u103 103) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1637 96),(R Z5500 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2469,Z6416,Z2469,Z2469⟩,⟨Z3422,Z7287,Z3422,Z3422⟩⟩,⟨⟨Z903,Z4722,Z903,Z903⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z5668 u38 38) u102 102),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2736 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3716,Z7513,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4142 u38 38) u102 102),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u68 Z173 68)⟩,⟨Z1160,(R (R Z5215 u91 91) u112 112),Z1160,Z1160⟩,⟨Z2204,Z5776,Z2204,Z2204⟩,⟨(R u121 Z2937 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4368 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z5312,Z1358,Z1358⟩,⟨Z2345,Z6110,Z2345,Z2345⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7178 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4564 u112 112),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1694 65),(R Z5533 u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R Z6493 u94 94),Z2585,Z2585⟩,⟨Z3536,(R Z7359 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z5091 u91 91) u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2047,(R (R Z5684 u38 38) u102 102),Z2047,Z2047⟩,⟨Z2753,Z6835,Z2753,Z2753⟩,⟨Z3758,(R (R Z7565 u64 64) u128 128),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34205 ok34205)
