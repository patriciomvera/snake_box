import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s26950 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457383) (lf 8191246185913173721150) (lf 90117)) (node (lf 88255274378863047984037892) (lf 113257751363612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 117655797973078) (lf 125907840311491) (lf 125907840311491)) (node (lf 109412288176133264657432618) (lf 1153030365653811212) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646761) (lf 9060139038) (lf 1646761) (lf 1646761)) (node (lf 103915728511141) (lf 113257751363614) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232238784583) (lf 1022439171136667668) (lf 52232238784583) (lf 52232238784583)) (node (lf 974899) (lf 1153049057485979662) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 125353251864630) (lf 10403094675) (lf 10403094675)) (node (lf 837768498751226002) (lf 1135002771931217966) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609976631495) (lf 124805710479398) (lf 122609976631495) (lf 122609976631495)) (node (lf 14093884496544902529086) (lf 1153009475603660822) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12483518610) (lf 1144052852273938439) (lf 12483518610) (lf 12483518610)) (node (lf 8389107741) (lf 1135033558256894006) (lf 8389107741) (lf 8389107741)) (node (lf 140752388292768) (lf 7305577262904345001996) (lf 140752388292768) (lf 140752388292768)) (node (lf 3227941) (lf 846764696245076000) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3219847) (lf 140750776565830) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 8053800988) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023044291) (lf 1144040757646000230) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693613) (lf 5903633721598635327502) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155085) (lf 9060679710) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 1144040757645852702) (lf 34637904994343) (lf 34637904994343)) (node (lf 1513254010252525640) (lf 1130525562327777302) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1859763) (lf 1153006176934510612) (lf 1859763) (lf 1859763))) (node (node (lf 117110136283283) (lf 1135009369605242938) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309031) (lf 7896125296833490157620) (lf 4228309031) (lf 4228309031)) (node (lf 103972048106303450790821912) (lf 124807186874428) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2105599) (lf 8191246163922941165590) (lf 2105599) (lf 2105599))) (node (node (lf 2214830101) (lf 954857684640038940) (lf 2214830101) (lf 2214830101)) (node (lf 4228341791) (lf 927853679464792140) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076771388835266596) (lf 5903651734897633214476) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211577) (lf 972865486348484640) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1105927) (lf 126452897726469) (lf 1105927) (lf 1105927)) (node (lf 7046832169) (lf 954858784151683102) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 1022398488803180558) (lf 7047094345) (lf 7047094345)) (node (lf 7449927759) (lf 1153006176531857422) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370651179753903570950) (lf 837765197128482862) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105904807) (lf 918828888023990316) (lf 105015105904807) (lf 105015105904807)) (node (lf 5973385285) (lf 1130525562596212762) (lf 5973385285) (lf 5973385285)) (node (lf 16443416757) (lf 846758099175309332) (lf 16443416757) (lf 16443416757))) (node (node (lf 963853893275631750) (lf 113258758094926) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665770) (lf 1144013269855305780) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389353549) (lf 124807857963078) (lf 8389353549) (lf 8389353549)) (node (lf 3326221) (lf 8191093043734633545754) (lf 3326221) (lf 3326221))) (node (node (lf 34636831121423) (lf 98964099989532) (lf 34636831121423) (lf 34636831121423)) (node (lf 140200551866543) (lf 1144026463994593356) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777063) (lf 7231844329804901122060) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260741) (lf 7305757421183091310630) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598057) (lf 116557158711324) (lf 598057) (lf 598057)) (node (lf 11745452171) (lf 6040240158) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 1130525561790906382) (lf 1679437) (lf 1679437)) (node (lf 16040927409) (lf 1153018271159943182) (lf 16040927409) (lf 16040927409))) (node (node (lf 3288473613) (lf 954862082686615559) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 7822257252446690033710) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 1022439171941974048) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 6125012669280108625942) (lf 1040507) (lf 1040507))) (node (node (lf 14563877015) (lf 8053800965) (lf 14563877015) (lf 14563877015)) (node (lf 9224227823600260169882) (lf 1026937269984591926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 5682236762817187397644) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293463) (lf 140747823775770) (lf 3293463) (lf 3293463))) (node (node (lf 2214846493) (lf 1135009369000722460) (lf 2214846493) (lf 2214846493)) (node (lf 1597507) (lf 113257751461966) (lf 1597507) (lf 1597507)) (node (lf 66527500738601) (lf 7969786150348663422988) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227993) (lf 999895880608383024) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286727) (lf 3457387) (lf 8191327250706466537534) (lf 286727)) (node (lf 125905692598437) (lf 116554273030172) (lf 125905692598437) (lf 125905692598437)) (node (lf 7822338331541218279556) (lf 9298194958719975735382) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941707) (lf 1153040261258608652) (lf 1941707) (lf 1941707))) (node (node (lf 1812045835) (lf 113258623778846) (lf 1812045835) (lf 1812045835)) (node (lf 130304812916909) (lf 116556286296094) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609439695047) (lf 1022405086409916438) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056437) (lf 7010438369321756573716) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 138547525812278) (lf 12013723795) (lf 12013723795)) (node (lf 3557072917) (lf 1144009971320422446) (lf 3557072917) (lf 3557072917)) (node (lf 122609976533143) (lf 1022420481317765168) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358953151) (lf 7010555464011580047382) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 18143888236565) (lf 113254932398108) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570745373) (lf 1144052852273938486) (lf 68723570745373) (lf 68723570745373)) (node (lf 827491) (lf 1153002877862707212) (lf 827491) (lf 827491)) (node (lf 3211559) (lf 7231979448788838760480) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3441021) (lf 1044957166320730192) (lf 1335443)) (node (lf 1035920284480454790) (lf 1135032458745249820) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466154191170060422) (lf 1130488178260787212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941733) (lf 7010438366023221690382) (lf 1941733) (lf 1941733))) (node (node (lf 81000834017446539126980612) (lf 94566925910060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 7895990184446622285868) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513254010252492816) (lf 1130491477735243802) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8389599349) (lf 7305631310497920057364) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822230218758660702340) (lf 112156226453509) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 927840485325258804) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 140754334220348) (lf 14564384969) (lf 14564384969)) (node (lf 3383707) (lf 8560289131788860375062) (lf 3383707) (lf 3383707))) (node (node (lf 33537050976269) (lf 1144008871808172060) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341879) (lf 9298086866831360507980) (lf 8523341879) (lf 8523341879)) (node (lf 134705812644005) (lf 7010456379322219577356) (lf 134705812644005) (lf 134705812644005)) (node (lf 3359035) (lf 6936768495413189017636) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 95666437472284) (lf 581639) (lf 581639)) (node (lf 15637749927) (lf 1144009971319816222) (lf 15637749927) (lf 15637749927)) (node (lf 15638012103) (lf 1130488178395004942) (lf 15638012103) (lf 15638012103)) (node (lf 7449731119) (lf 7010483402019495477262) (lf 7449731119) (lf 7449731119))) (node (node (lf 113811198697611) (lf 963865986829303854) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403384938639) (lf 963864886311043116) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530437) (lf 1022407286104293408) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800679) (lf 855765298430066708) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910037) (lf 1026937269984591879) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559987) (lf 1144016568389681206) (lf 105016045559987) (lf 105016045559987)) (node (lf 5704884253) (lf 140752723689542) (lf 5704884253) (lf 5704884253)) (node (lf 3260687) (lf 1153012774407028762) (lf 3260687) (lf 3260687))) (node (node (lf 34636696870935) (lf 112155286749212) (lf 34636696870935) (lf 34636696870935)) (node (lf 139650796044462) (lf 9372081008709192351820) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407143297191) (lf 8191075021639542636556) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260743) (lf 1153025969352065062) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253511) (lf 125353251864604) (lf 1253511) (lf 1253511)) (node (lf 33538393350181) (lf 139646432886814) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 1022399588717477908) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248919729) (lf 1153024868229808142) (lf 17248919729) (lf 17248919729))) (node (node (lf 5436219409) (lf 1026919677798285319) (lf 5436219409) (lf 5436219409)) (node (lf 11879702673) (lf 7822347324439237607470) (lf 11879702673) (lf 11879702673)) (node (lf 52232641372183) (lf 1022420480512458788) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089211) (lf 7305604289999667413014) (lf 2089211) (lf 2089211))) (node (node (lf 1269787) (lf 138547391594586) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 117653784674358) (lf 4094124061) (lf 4094124061)) (node (lf 12913148743045081579550) (lf 6936615359831718608908) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375389) (lf 1153043560733065242) (lf 3375389) (lf 3375389))) (node (node (lf 11208532131) (lf 963882476215304220) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1144027563506466894) (lf 14161584323) (lf 14161584323)) (node (lf 15638257833) (lf 7231970430594467725324) (lf 15638257833) (lf 15638257833)) (node (lf 3440987) (lf 1153049059767681072) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548875) (lf 3391859) (lf 891820483728162884) (lf 548875)) (node (lf 8412526037914533249156) (lf 1135023662652096540) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172896167501956) (lf 125352379449434) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1958059) (lf 5903624714399380570126) (lf 1958059) (lf 1958059))) (node (node (lf 11476770955) (lf 117656670355486) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 1135024762163740702) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 1130506870629826582) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056439) (lf 5903651739295679725588) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 139647037456438) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 954862082686631988) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 124806381568048) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310257855) (lf 7969840199041750106134) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15944730714125) (lf 126450682544156) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100905971885) (lf 1026922976333479994) (lf 139100905971885) (lf 139100905971885)) (node (lf 1859779) (lf 6936651388628737638412) (lf 1859779) (lf 1859779)) (node (lf 3375405) (lf 8191210140623480274976) (lf 3375405) (lf 3375405)))) (node (node (node (lf 106501) (lf 3359103) (lf 106501) (lf 106501)) (node (lf 2751782949) (lf 138546787581980) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 1022420478901846028) (lf 4899528773) (lf 4899528773)) (node (lf 16980484325) (lf 1153003977508569102) (lf 16980484325) (lf 16980484325))) (node (node (lf 774698310208405636) (lf 954857687928700972) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015240155307) (lf 9297969755648862617644) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107619411) (lf 1130506870898262042) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 1153009475469443092) (lf 7852564565) (lf 7852564565))) (node (node (lf 30238650343447) (lf 1026932874152804428) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120623157) (lf 954862085102796852) (lf 8120623157) (lf 8120623157)) (node (lf 977398781112287384) (lf 1044959920871243838) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260681) (lf 6493974574551758274586) (lf 3260681) (lf 3260681))) (node (node (lf 85835946946058649289785356) (lf 95665565057052) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 34638576148511) (lf 9371900864724097204300) (lf 34638576148511) (lf 34638576148511)) (node (lf 9003074085041039229092) (lf 7969687071156861091852) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522875) (lf 8191201135623248773156) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 98965106622492) (lf 1630343) (lf 1630343)) (node (lf 3154485291) (lf 98962086723614) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 1022408384407977998) (lf 1663051) (lf 1663051)) (node (lf 1958063) (lf 8191075022739054264334) (lf 1958063) (lf 1958063))) (node (node (lf 927837190414786694) (lf 95666438078510) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8781505959783715651726) (lf 1144008871808794668) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307415701) (lf 1022421579755667488) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986667575) (lf 7969876226739257507860) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797333) (lf 117656670388310) (lf 2214797333) (lf 2214797333)) (node (lf 103916399648923) (lf 112158239719478) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567320846086275100) (lf 127558583386192) (lf 1567320846086275100) (lf 1567320846086275100)) (node (lf 3227925) (lf 7010609509406131847194) (lf 3227925) (lf 3227925))) (node (node (lf 52231030431771) (lf 125351036895260) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228358177) (lf 963883575995449422) (lf 4228358177) (lf 4228358177)) (node (lf 8781695141208057757862) (lf 7231862344203410636812) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244369) (lf 1153043561538371622) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253509) (lf 9060679708) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 954875276826345502) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 1022407285298987028) (lf 130305886822541) (lf 130305886822541)) (node (lf 130857723297968) (lf 1153029266276384782) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10805715085) (lf 1144013270325116980) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 7896161322331974303790) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 1022439172210409508) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224653501) (lf 6125039690877872898070) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 50029859659795) (lf 125353252028516) (lf 50029859659795) (lf 50029859659795)) (node (lf 33539064438813) (lf 126450683035702) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699579599) (lf 1152999579327774732) (lf 140202699579599) (lf 140202699579599)) (node (lf 3522847) (lf 7010510433512864399392) (lf 3522847) (lf 3522847))) (node (node (lf 12013854883) (lf 112158239719452) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 963886876543598676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893027) (lf 1153024868095590412) (lf 893027) (lf 893027)) (node (lf 3244383) (lf 1153029269363392572) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 140750642348100) (lf 1204357)) (node (lf 56628540203047) (lf 1135024762163740700) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 139646433427546) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056363) (lf 666610815545278478) (lf 2056363) (lf 2056363))) (node (node (lf 13624270987) (lf 9060433950) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 138546787336222) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071978770998050958) (lf 1022425977131155478) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2056419) (lf 7305604288900155785236) (lf 2056419) (lf 2056419))) (node (node (lf 83418980732527781374738436) (lf 102263507599418) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098981675319574676) (lf 1135006070465806388) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798001593970114710) (lf 140749300523056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099197104318) (lf 855766397941694486) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1946378253) (lf 810742494416699420) (lf 1946378253) (lf 1946378253)) (node (lf 138551150149804) (lf 9298194943326812946490) (lf 138551150149804) (lf 138551150149804)) (node (lf 57731139018789) (lf 675616915288408076) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457327) (lf 7969876233336327274528) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1155205) (lf 3473791) (lf 1155205) (lf 1155205)) (node (lf 3288670245) (lf 95661135872030) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 1022435872064864268) (lf 5436416069) (lf 5436416069)) (node (lf 16980484269) (lf 7010456380421731205134) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 1135001673023848492) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 94566053494828) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134467) (lf 124804905173018) (lf 14430134467) (lf 14430134467)) (node (lf 16980549845) (lf 7969786154746709934100) (lf 16980549845) (lf 16980549845))) (node (node (lf 84023517546404981246148614) (lf 112159112495180) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 991285) (lf 98964100300852) (lf 991285) (lf 991285)) (node (lf 104576584825607806998102042) (lf 1022435875822960708) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195149) (lf 720660608143589402) (lf 3195149) (lf 3195149))) (node (node (lf 52229017165851) (lf 837768490630152220) (lf 52229017165851) (lf 52229017165851)) (node (lf 34638307647519) (lf 1026932871938129996) (lf 34638307647519) (lf 34638307647519)) (node (lf 57731273252903) (lf 6125039685380314759180) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522881) (lf 999889283538616356) (lf 3522881) (lf 3522881)))) (node (node (node (lf 598023) (lf 102263507337244) (lf 598023) (lf 598023)) (node (lf 11611234467) (lf 112155286749214) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 1022425976594284558) (lf 13758980235) (lf 13758980235)) (node (lf 17114718415) (lf 1153012773601722382) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731791) (lf 98959670804487) (lf 2214731791) (lf 2214731791)) (node (lf 3288719405) (lf 95663551856686) (lf 3288719405) (lf 3288719405)) (node (lf 972894631594852500) (lf 1130512368859136032) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 139654554501334) (lf 8191327227616722354196) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 5972959257) (lf 1135024762163740677) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029098) (lf 113255738097718) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938719) (lf 140752723837016) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162391) (lf 1153025968546758682) (lf 3162391) (lf 3162391))) (node (node (lf 52231030431759) (lf 918836583665713180) (lf 52231030431759) (lf 52231030431759)) (node (lf 499745) (lf 9298122896727891165262) (lf 499745) (lf 499745)) (node (lf 57731273498697) (lf 6936768482219049484300) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408215) (lf 8191210149419573297200) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1384593) (lf 95660598870023) (lf 1384593) (lf 1384593)) (node (lf 103915728511147) (lf 1144026463994478622) (lf 103915728511147) (lf 103915728511147)) (node (lf 129756131049612) (lf 1022424877485293588) (lf 129756131049612) (lf 129756131049612)) (node (lf 974965) (lf 8191327224318187470862) (lf 974965) (lf 974965))) (node (node (lf 1543675923) (lf 116557158711350) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 963865985822670894) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 1022420480646676518) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153060609606910140) (lf 7305631311597431685142) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 85232590957989897477251090) (lf 138547525812344) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 4094074909) (lf 125352379449398) (lf 4094074909) (lf 4094074909)) (node (lf 17248805025) (lf 6493920523659648335884) (lf 17248805025) (lf 17248805025)) (node (lf 3277089) (lf 8191147090228696973344) (lf 3277089) (lf 3277089))) (node (node (lf 55528357437477) (lf 963883575726948380) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681079912863791333380) (lf 9298185950421209350228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909355) (lf 8191210129628363997196) (lf 909355) (lf 909355)) (node (lf 3514795) (lf 8191327249606954909756) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 1153030369009254462) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1135020364117164060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747322053) (lf 1135024762163773526) (lf 117111747322053) (lf 117111747322053)) (node (lf 1958125) (lf 999876089399083020) (lf 1958125) (lf 1958125))) (node (node (lf 7379454317793767374980) (lf 102263507337246) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 1135020364117164062) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523106831) (lf 1044959918052671508) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 5682272796012252938260) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 8926462006) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 1144009971320176686) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 1022435873809694758) (lf 122609976631447) (lf 122609976631447)) (node (lf 14093884496544902398014) (lf 8191093041535610290198) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12483518602) (lf 1144052852877934716) (lf 12483518602) (lf 12483518602)) (node (lf 33538661785629) (lf 1144040757645852726) (lf 33538661785629) (lf 33538661785629)) (node (lf 17181687968) (lf 666609716033650700) (lf 17181687968) (lf 17181687968)) (node (lf 3260709) (lf 7969840204539308245024) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3375485) (lf 8191327255104513048646) (lf 1204363)) (node (lf 127005338427555) (lf 138546787336220) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023109831) (lf 1144052852273938552) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501005) (lf 6124994650483552600078) (lf 8389501005) (lf 8389501005))) (node (node (lf 42334217805837) (lf 138547391594526) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 138546787581982) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396576851988690042896) (lf 1044959918186889238) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 6493974571253223391252) (lf 1728691) (lf 1728691))) (node (node (lf 117110136316053) (lf 1144016568389681159) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228309015) (lf 918833286070501428) (lf 4228309015) (lf 4228309015)) (node (lf 12691900403601495359512) (lf 1022439173821022268) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2105597) (lf 999881586957221910) (lf 2105597) (lf 2105597))) (node (node (lf 33537319477261) (lf 94564040146972) (lf 33537319477261) (lf 33537319477261)) (node (lf 8523341883) (lf 8412643151291691417676) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132933) (lf 6125012663782550487052) (lf 130307766132933) (lf 130307766132933)) (node (lf 3277113) (lf 999887084515360800) (lf 3277113) (lf 3277113)))) (node (node (node (lf 122887) (lf 8926461959) (lf 122887) (lf 122887)) (node (lf 860201) (lf 963865983540641822) (lf 860201) (lf 860201)) (node (lf 7047159881) (lf 1022399588314824718) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 6125039686479826386958) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723237347941498886) (lf 918829990421299246) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 96218744414351) (lf 9298077842039919706156) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973385237) (lf 1044959918455324698) (lf 5973385237) (lf 5973385237)) (node (lf 2023543) (lf 7969840197942238478356) (lf 2023543) (lf 2023543))) (node (node (lf 117657945956486) (lf 963886877416013908) (lf 117657945956486) (lf 117657945956486)) (node (lf 94905178124558541550665754) (lf 9372080995515052818484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6107537437) (lf 1022435875957178438) (lf 6107537437) (lf 6107537437)) (node (lf 3162383) (lf 1153011674895384602) (lf 3162383) (lf 3162383))) (node (node (lf 52229017165839) (lf 1135006070465789980) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819316910) (lf 8486529206778466173004) (lf 12819316910) (lf 12819316910)) (node (lf 135805324288199) (lf 7305631306099873546252) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342661) (lf 8191201136722760400934) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605869320014184452) (lf 116557292929052) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 126450682740766) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 1044959917650018318) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248936113) (lf 7010609502809062080526) (lf 17248936113) (lf 17248936113))) (node (node (lf 5435957261) (lf 98962086723589) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526737) (lf 9371783754641110941742) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232775721031) (lf 1130525562998865952) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007707) (lf 6493947550754970746902) (lf 1007707) (lf 1007707))) (node (node (lf 10805780629) (lf 8926462042) (lf 10805780629) (lf 10805780629)) (node (lf 1548349) (lf 116556286296118) (lf 1548349) (lf 1548349)) (node (lf 52232641437727) (lf 5903597691702104670220) (lf 52232641437727) (lf 52232641437727)) (node (lf 3326231) (lf 8191327230915257237530) (lf 3326231) (lf 3326231))) (node (node (lf 10625473221738958618640) (lf 1144016568389681180) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4765294659) (lf 1135020364117262414) (lf 4765294659) (lf 4765294659)) (node (lf 108807751456828358694338600) (lf 8191147079233580695564) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277145) (lf 140749300170800) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548871) (lf 3285391) (lf 1153040264614051902) (lf 548871)) (node (lf 125906229502117) (lf 1026937269984591900) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 1135024762164019286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941675) (lf 1153043559793541132) (lf 1941675) (lf 1941675))) (node (node (lf 1812062219) (lf 113258757996574) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577741) (lf 1135023662652096542) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 1130491477466808342) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007267) (lf 7969669061156398088212) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 139646432886789) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 9372080992216517935150) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653068439) (lf 1022421580829409328) (lf 135804653068439) (lf 135804653068439)) (node (lf 141304358887615) (lf 8191147084731138834454) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 18143888236557) (lf 116553869934620) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399665325) (lf 927843783860142138) (lf 103916399665325) (lf 103916399665325)) (node (lf 843875) (lf 5682272791614206427148) (lf 843875) (lf 843875)) (node (lf 3227943) (lf 7305766425083811184672) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3473789) (lf 140752387293264) (lf 1597587)) (node (lf 1035923583082487942) (lf 126451891093532) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489772093574) (lf 1022405085738827788) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2072813) (lf 7305586271203111387150) (lf 2072813) (lf 2072813))) (node (node (lf 81000834017453136398098436) (lf 837764097616855084) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 91277957943850287122169870) (lf 6862999537914772619308) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513254010118275088) (lf 1022407285701640218) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8121131109) (lf 720657309608706068) (lf 8121131109) (lf 8121131109))) (node (node (lf 954862087049461892) (lf 112159112249420) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730988573316399126) (lf 8486430114392524308532) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384921) (lf 1022424880303865918) (lf 14564384921) (lf 14564384921)) (node (lf 3178761) (lf 1153043560464629782) (lf 3178761) (lf 3178761))) (node (node (lf 1946329101) (lf 810743593928343580) (lf 1946329101) (lf 1946329101)) (node (lf 4228243487) (lf 954875277229064268) (lf 4228243487) (lf 4228243487)) (node (lf 128108474179749) (lf 7231817308207136849932) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391803) (lf 7010555471708161441828) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1171591) (lf 95666571690012) (lf 1171591) (lf 1171591)) (node (lf 11879653541) (lf 98959670804510) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 1022405085873045518) (lf 14564270277) (lf 14564270277)) (node (lf 1958119) (lf 7305631307199385174030) (lf 1958119) (lf 1958119))) (node (node (lf 783705509597364358) (lf 95666437832750) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7010555477762724118670) (lf 94566053789740) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311307530389) (lf 1022408385615937568) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800663) (lf 7969849205141493235732) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797335) (lf 116557159006292) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559979) (lf 954875276826345526) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389304349) (lf 124809065988176) (lf 8389304349) (lf 8389304349)) (node (lf 3326223) (lf 7010555466210603302938) (lf 3326223) (lf 3326223))) (node (node (lf 52228882915351) (lf 116553870131228) (lf 52228882915351) (lf 52228882915351)) (node (lf 17047216302) (lf 7896161339924160348238) (lf 17047216302) (lf 17047216302)) (node (lf 135805189808295) (lf 1153009474932572172) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342663) (lf 8191246172719034187814) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1384583) (lf 125353386082332) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 954865381221548062) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448781) (lf 1022401787740766228) (lf 5436448781) (lf 5436448781)) (node (lf 17248886961) (lf 855761999895183374) (lf 17248886961) (lf 17248886961))) (node (node (lf 9731956877) (lf 98964972961844) (lf 9731956877) (lf 9731956877)) (node (lf 11879686313) (lf 7896134300734210031662) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215151174) (lf 1022424878559035428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056379) (lf 693636811356061718) (lf 2056379) (lf 2056379))) (node (node (lf 32437673631771) (lf 139646433181701) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107771) (lf 117655797940278) (lf 8389107771) (lf 8389107771)) (node (lf 14967038159) (lf 7010402336126691033100) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 6493992592248802672672) (lf 3490077) (lf 3490077))) (node (node (lf 11476967587) (lf 112156226453532) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 9372081009808703979598) (lf 13624729795) (lf 13624729795)) (node (lf 15638241481) (lf 846753701128798220) (lf 15638241481) (lf 15638241481)) (node (lf 3539291) (lf 8191210156016643063868) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 8560181070686570725444) (lf 286739)) (node (lf 8412526040113556504708) (lf 1144030862041055260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1135032458745249882) (lf 1630279) (lf 1630279)) (node (lf 1859787) (lf 6493920524759159963662) (lf 1859787) (lf 1859787))) (node (node (lf 13624254603) (lf 117656804573214) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 1144031961552699422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131406606491791) (lf 1022421579084578838) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023651) (lf 6493947549655459119124) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 918836587491065914) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 963869282075590708) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 1022435874480783408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099734106334) (lf 8191201127926667378710) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 33537051025429) (lf 8053309468) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916332548268) (lf 1035930175722438714) (lf 103916332548268) (lf 103916332548268)) (node (lf 1859747) (lf 7010438364923710062604) (lf 1859747) (lf 1859747)) (node (lf 3391789) (lf 8560145022098342395936) (lf 3391789) (lf 3391789)))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 3288670247) (lf 139646433427484) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 1022424876948422668) (lf 5436416071) (lf 5436416071)) (node (lf 15906676941) (lf 5903651735997144842254) (lf 15906676941) (lf 15906676941))) (node (node (lf 918813498284261508) (lf 94566926204972) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318524510351) (lf 9371756731943835041836) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430150867) (lf 1130507970409906202) (lf 14430150867) (lf 14430150867)) (node (lf 7852564533) (lf 6493992585651732906004) (lf 7852564533) (lf 7852564533))) (node (node (lf 47832447049751) (lf 1026932871938015239) (lf 47832447049751) (lf 47832447049751)) (node (lf 991287) (lf 9371900851529957670964) (lf 991287) (lf 991287)) (node (lf 6376087579) (lf 140752723623998) (lf 6376087579) (lf 6376087579)) (node (lf 3293449) (lf 6936696432321592819738) (lf 3293449) (lf 3293449))) (node (node (lf 18144022454295) (lf 1135002771930857500) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216705591) (lf 963882476483821644) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003056068993060733092) (lf 8191048000041778364428) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3350935) (lf 1153024869706203172) (lf 3350935) (lf 3350935)))) (node (node (node (lf 139271) (lf 8925921308) (lf 139271) (lf 139271)) (node (lf 3959791659) (lf 98964099989534) (lf 3959791659) (lf 3959791659)) (node (lf 6107553867) (lf 1022421578547707918) (lf 6107553867) (lf 6107553867)) (node (lf 17114718439) (lf 1153009475066789902) (lf 17114718439) (lf 17114718439))) (node (node (lf 927837190347636870) (lf 1135002771930857477) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8781505959783715618958) (lf 810743596478529582) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134704738771093) (lf 1130507970812559392) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783975) (lf 1153029266679037972) (lf 17114783975) (lf 17114783975))) (node (node (lf 204821) (lf 1026938369496236039) (lf 204821) (lf 204821)) (node (lf 103916399583387) (lf 1135019264605519926) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 17181728848) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 8191201130125690634266) (lf 3277077) (lf 3277077))) (node (node (lf 34636696838159) (lf 8053506076) (lf 34636696838159) (lf 34636696838159)) (node (lf 516145) (lf 8412679181188222074958) (lf 516145) (lf 516145)) (node (lf 9076870067985174806694) (lf 1153011673955860492) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260753) (lf 8191201142220318539824) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384581) (lf 138547391594524) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 112156226453534) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 129756131049668) (lf 1022408384810631188) (lf 129756131049668) (lf 129756131049668)) (node (lf 140753462198448) (lf 1153030365788028942) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 11879456909) (lf 102263507337270) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 954858784554647598) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 1044959919126413348) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606975724) (lf 6493974572352735019030) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 50031738740763) (lf 125352379449351) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570860077) (lf 8053801014) (lf 68723570860077) (lf 68723570860077)) (node (lf 139652943757518) (lf 5534689831825006821388) (lf 139652943757518) (lf 139652943757518)) (node (lf 3178785) (lf 8191102054232423186464) (lf 3178785) (lf 3178785))) (node (node (lf 8338730055520019054755) (lf 1135019264605519900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1026937269984641108) (lf 1613893) (lf 1613893)) (node (lf 1007725) (lf 7231979437793722482700) (lf 1007725) (lf 1007725)) (node (lf 3277151) (lf 1153030368875036732) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 8191327254005001420868) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 1144031961552699420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023060679) (lf 1144052852273938522) (lf 127008023060679) (lf 127008023060679)) (node (lf 1663147) (lf 8191020979543525720078) (lf 1663147) (lf 1663147))) (node (node (lf 11476885643) (lf 126452897726494) (lf 11476885643) (lf 11476885643)) (node (lf 8707709974640019669132) (lf 139646433181726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978770998018190) (lf 124804636737558) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2056403) (lf 693635711844433940) (lf 2056403) (lf 2056403))) (node (node (lf 83418980840614172431630340) (lf 102260621656071) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098977826827436180) (lf 1144013269854765108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 140754334122032) (lf 1777753) (lf 1777753)) (node (lf 9408965512754617893054) (lf 8191210135125922136086) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4093878299) (lf 94561624227868) (lf 4093878299) (lf 4093878299)) (node (lf 1564735) (lf 1144016568390189114) (lf 1564735) (lf 1564735)) (node (lf 64328745918533) (lf 7969669056758351577100) (lf 64328745918533) (lf 64328745918533)) (node (lf 3309873) (lf 891800692518862880) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1220741) (lf 3506559) (lf 1220741) (lf 1220741)) (node (lf 335909) (lf 837765192095219742) (lf 335909) (lf 335909)) (node (lf 5973286981) (lf 1044959917515800588) (lf 5973286981) (lf 5973286981)) (node (lf 15906480301) (lf 7305604285601620901902) (lf 15906480301) (lf 15906480301))) (node (node (lf 43432789811215) (lf 1144008872278605868) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015240155279) (lf 1135001672419295276) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 137999044706330) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 8191147083631627206676) (lf 16980549813) (lf 16980549813))) (node (node (lf 118207768879251) (lf 112159246712908) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511308763640348606488) (lf 1135006070466101300) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 6107603021) (lf 1022439174357893188) (lf 6107603021) (lf 6107603021)) (node (lf 3244301) (lf 7969714100451206758426) (lf 3244301) (lf 3244301))) (node (node (lf 18144022421519) (lf 954862082686615580) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216672815) (lf 1035940071327088716) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798918) (lf 6493974566855176880140) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 8191147093527231856678) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204817) (lf 112159112134684) (lf 204817) (lf 204817)) (node (lf 12550774955) (lf 113254932594718) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 124804099866638) (lf 13893198019) (lf 13893198019)) (node (lf 17114718383) (lf 7010555459613533536270) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473615) (lf 837768495663366196) (lf 3288473615) (lf 3288473615)) (node (lf 3288719401) (lf 95665565122606) (lf 3288719401) (lf 3288719401)) (node (lf 1098997070630109332) (lf 124805307826208) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121032793) (lf 1153040261795479572) (lf 8121032793) (lf 8121032793))) (node (node (lf 729113) (lf 125353251864666) (lf 729113) (lf 729113)) (node (lf 9224227824150620029082) (lf 113257751363638) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451407) (lf 140753059471464) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211543) (lf 8191246166121964421146) (lf 3211543) (lf 3211543))) (node (node (lf 86441664369572614550798358) (lf 954865381221548060) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094042145) (lf 9371909873022863589454) (lf 4094042145) (lf 4094042145)) (node (lf 57731273498665) (lf 7010555458514021908492) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473751) (lf 1153025970023153712) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646737) (lf 95666571690014) (lf 1646737) (lf 1646737)) (node (lf 97318390292621) (lf 954876376337989662) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062962225558880396) (lf 1022425976996937748) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958547) (lf 1153040261392826382) (lf 958547) (lf 958547))) (node (node (lf 1812111379) (lf 117656670355510) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 9298122879135705120814) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 1022421580158320678) (lf 135804250415303) (lf 135804250415303)) (node (lf 1139548161054703804) (lf 720658409120333846) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 85232590957989897477251082) (lf 139646903238776) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8389107765) (lf 1135032458745249846) (lf 8389107765) (lf 8389107765)) (node (lf 17248755873) (lf 6936642381429482881036) (lf 17248755873) (lf 17248755873)) (node (lf 3326241) (lf 1153018272367902752) (lf 3326241) (lf 3326241))) (node (node (lf 55528894308389) (lf 113255738097692) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115941660810297348) (lf 1135023662652391508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811083) (lf 1153025967607234572) (lf 811083) (lf 811083)) (node (lf 3424613) (lf 1153040264479834172) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 90119) (lf 3359083) (lf 999903577189777470) (lf 90119)) (node (lf 99517413499043) (lf 1144027563506122780) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840344261) (lf 1144031961552732246) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941731) (lf 140746884251660) (lf 1941731) (lf 1941731))) (node (node (lf 1138699) (lf 102258473943047) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 1144027563506122782) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232238784527) (lf 1022401787874983958) (lf 52232238784527) (lf 52232238784527)) (node (lf 111830139851395718072385586) (lf 5903633724897170210836) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161191059) (lf 9060679734) (lf 14161191059) (lf 14161191059)) (node (lf 4094074917) (lf 9298185929530488422446) (lf 4094074917) (lf 4094074917)) (node (lf 118211661586583) (lf 1044959919260631078) (lf 118211661586583) (lf 118211661586583)) (node (lf 14093884496544365527102) (lf 8191102048734865047574) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 102264984453258) (lf 3624124444) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570810925) (lf 138546787582006) (lf 68723570810925) (lf 68723570810925)) (node (lf 140752388292768) (lf 7969660049559096819724) (lf 140752388292768) (lf 140752388292768)) (node (lf 3309861) (lf 8191201133424225517600) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3391869) (lf 1153043563685855302) (lf 1335435)) (node (lf 783718705347707014) (lf 139646433181724) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7896134315035445444742) (lf 1022398488668962828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389500973) (lf 6493929531958414721038) (lf 8389500973) (lf 8389500973))) (node (node (lf 80999653353768227677749252) (lf 783720902088310828) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637904994319) (lf 139646433427486) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396576851988690042896) (lf 140752723296278) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056518695862450) (lf 6936696429023057936404) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 810731505810817156) (lf 927853682484691020) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3691307031) (lf 918833288083767348) (lf 3691307031) (lf 3691307031)) (node (lf 12691900403601361141784) (lf 1044959920737026108) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3416479) (lf 140747555340310) (lf 3416479) (lf 3416479))) (node (node (lf 2214830093) (lf 94566053412892) (lf 2214830093) (lf 2214830093)) (node (lf 4228309039) (lf 8486430127586663841868) (lf 4228309039) (lf 4228309039)) (node (lf 130307766132901) (lf 6493947545257412608012) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309881) (lf 1153043561135718432) (lf 3309881) (lf 3309881)))) (node (node (node (lf 188423) (lf 8925724700) (lf 188423) (lf 188423)) (node (lf 11342766245) (lf 95665565057054) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 1130485979371716622) (lf 13490512069) (lf 13490512069)) (node (lf 8523735119) (lf 6493974567954688507918) (lf 8523735119) (lf 8523735119))) (node (node (lf 96216999387275) (lf 927837189676056622) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105904783) (lf 7896134299634698403884) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972254741) (lf 140752723329050) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 8191201126827155750932) (lf 8523817079) (lf 8523817079))) (node (node (lf 117657878806662) (lf 116557158760532) (lf 117657878806662) (lf 117657878806662)) (node (lf 94905178124558541550600218) (lf 954865381221548086) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389353501) (lf 1022439174492110918) (lf 8389353501) (lf 8389353501)) (node (lf 3211535) (lf 7010510430214329516058) (lf 3211535) (lf 3211535))) (node (node (lf 52231030448159) (lf 1144013269854748700) (lf 52231030448159) (lf 52231030448159)) (node (lf 139650796044462) (lf 1135019264605880396) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805324288167) (lf 720652911562194956) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162439) (lf 1153024869840420902) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1106053) (lf 117656804573212) (lf 1106053) (lf 1106053)) (node (lf 12550758539) (lf 8053506078) (lf 12550758539) (lf 12550758539)) (node (lf 5167996941) (lf 140752723230734) (lf 5167996941) (lf 5167996941)) (node (lf 17248919785) (lf 7969840194643703595022) (lf 17248919785) (lf 17248919785))) (node (node (lf 3288604689) (lf 98964972716084) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 918829987535618094) (lf 11879702701) (lf 11879702701)) (node (lf 52232775720983) (lf 1044959918857977888) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007675) (lf 6936669408524805292054) (lf 1007675) (lf 1007675))) (node (node (lf 14563877013) (lf 9060679770) (lf 14563877013) (lf 14563877013)) (node (lf 4094124085) (lf 1135023662652096566) (lf 4094124085) (lf 4094124085)) (node (lf 69825364418591) (lf 6124958620587021942796) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162395) (lf 1153040262198132762) (lf 3162395) (lf 3162395))) (node (node (lf 10805772432) (lf 927853678659469340) (lf 10805772432) (lf 10805772432)) (node (lf 13356277955) (lf 1144027563506221134) (lf 13356277955) (lf 13356277955)) (node (lf 15638257893) (lf 8560081960708442816524) (lf 15638257893) (lf 15638257893)) (node (lf 3342681) (lf 1153040263674527792) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 1153043563148984382) (lf 155659)) (node (lf 6641602578041397330052) (lf 1035944469373550620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670170696942895236) (lf 1144031961552978006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958115) (lf 5534689832924518449166) (lf 1958115) (lf 1958115))) (node (node (lf 9597722763) (lf 116557158711326) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 117653784674334) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439694991) (lf 1022407285433204758) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007251) (lf 8191029990041315360788) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 139646903238710) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995749) (lf 837768490630168628) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 1022424879364341808) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358756543) (lf 1153018271696814102) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 33537319477275) (lf 117653515780124) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100906021045) (lf 954865381624414266) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876195) (lf 5903633720499123699724) (lf 1876195) (lf 1876195)) (node (lf 3260711) (lf 855771895499833376) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597603) (lf 3506557) (lf 8560289168072744091736) (lf 1597603)) (node (lf 1035923583015338118) (lf 1135033558256893980) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489704943750) (lf 1130491476795719692) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941709) (lf 675618014800035854) (lf 1941709) (lf 1941709))) (node (node (lf 112711552835723) (lf 918828890909671468) (lf 112711552835723) (lf 112711552835723)) (node (lf 91277957943849737030778894) (lf 7600869300864496861228) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 1022408385213284378) (lf 5839167571) (lf 5839167571)) (node (lf 8389566565) (lf 7969714097152671875092) (lf 8389566565) (lf 8389566565))) (node (node (lf 954862087250813060) (lf 112156226453511) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 450613) (lf 927840487338524724) (lf 450613) (lf 450613)) (node (lf 14564368585) (lf 124807321092158) (lf 14564368585) (lf 14564368585)) (node (lf 3211529) (lf 6051252716781923729434) (lf 3211529) (lf 3211529))) (node (node (lf 4093878293) (lf 95661135872028) (lf 4093878293) (lf 4093878293)) (node (lf 8523341871) (lf 954875279242330188) (lf 8523341871) (lf 8523341871)) (node (lf 134705543946405) (lf 7305604284502109274124) (lf 134705543946405) (lf 134705543946405)) (node (lf 3440955) (lf 8560081973902582349860) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 98964972404764) (lf 1237127) (lf 1237127)) (node (lf 15637749925) (lf 837768490630152222) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 1130491476929937422) (lf 15638012101) (lf 15638012101)) (node (lf 2089199) (lf 720654011073822734) (lf 2089199) (lf 2089199))) (node (node (lf 927820697673220230) (lf 1026916381478387758) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8781505959783715651750) (lf 1135001672419590188) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117112149942421) (lf 1022413883174158368) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800631) (lf 8191210134026410508308) (lf 8523800631) (lf 8523800631))) (node (node (lf 204823) (lf 116556286296071) (lf 204823) (lf 204823)) (node (lf 105016045559963) (lf 963882476215304246) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389238813) (lf 124809468690512) (lf 8389238813) (lf 8389238813)) (node (lf 3178773) (lf 8191147086930162090010) (lf 3178773) (lf 3178773))) (node (node (lf 34636696870927) (lf 117653515976732) (lf 34636696870927) (lf 34636696870927)) (node (lf 139650796044462) (lf 954876376740692046) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870068535266394310) (lf 6493992581253686394892) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178833) (lf 1153030367398641702) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646727) (lf 126452897726492) (lf 1646727) (lf 1646727)) (node (lf 33538393350157) (lf 1135009369000722462) (lf 33538393350157) (lf 33538393350157)) (node (lf 5167947789) (lf 1130488178797658132) (lf 5167947789) (lf 5167947789)) (node (lf 140753462198504) (lf 8191210130727875624974) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10805715087) (lf 98964099989511) (lf 10805715087) (lf 10805715087)) (node (lf 11879686289) (lf 927837186790375470) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151126) (lf 1022425978070679588) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 8191048005539336503318) (lf 2072701) (lf 2072701))) (node (node (lf 50029859676187) (lf 139646433181703) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064504365) (lf 1135024762163740726) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114587351) (lf 639588118269378572) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 7010501426313609642016) (lf 3408159) (lf 3408159))) (node (node (lf 12013838499) (lf 1026932871938015260) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 8412679184486756958292) (lf 14161600707) (lf 14161600707)) (node (lf 1049465172316979368) (lf 7969840193544191967244) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3195229) (lf 1153025970828460092) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 999906875724660804) (lf 548883)) (node (lf 8412526040113757855876) (lf 117653784674332) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687948871) (lf 1135033558256894042) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859755) (lf 6936642382528994508814) (lf 1859755) (lf 1859755))) (node (node (lf 10403045515) (lf 8926216222) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486564) (lf 125351037190174) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978770998051014) (lf 1130507970141470742) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023635) (lf 6936669407425293664276) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 954865384510095418) (lf 46732801187861) (lf 46732801187861)) (node (lf 846776247694688404) (lf 98962086740020) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076770979996205891734) (lf 1044959919931719728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099734106302) (lf 1153024868766679062) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1946378261) (lf 138546786844700) (lf 1946378261) (lf 1946378261)) (node (lf 138551150198964) (lf 1135009369000984634) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876069) (lf 7231799293808627335180) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 1153025968949411872) (lf 3457325) (lf 3457325)))) (node (node (node (lf 303109) (lf 3408255) (lf 303109) (lf 303109)) (node (lf 335911) (lf 1144052852273938460) (lf 335911) (lf 335911)) (node (lf 5973286983) (lf 1022425976460066828) (lf 5973286983) (lf 5973286983)) (node (lf 15906676909) (lf 6493947546356924235790) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891447050372) (lf 1026915281966759980) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015240155303) (lf 963864884029079596) (lf 105015240155303) (lf 105015240155303)) (node (lf 14295916739) (lf 1022424877887946778) (lf 14295916739) (lf 14295916739)) (node (lf 7852433461) (lf 6494001592850987663380) (lf 7852433461) (lf 7852433461))) (node (node (lf 84022336846697872777953286) (lf 1026932874287022156) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120623145) (lf 963869284357554228) (lf 8120623145) (lf 8120623145)) (node (lf 6107586587) (lf 1022425980218163268) (lf 6107586587) (lf 6107586587)) (node (lf 3326217) (lf 7010483408616565243930) (lf 3326217) (lf 3326217))) (node (node (lf 18144022454287) (lf 1144009971319816220) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216705583) (lf 963882478497087564) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 1153006176397639692) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375425) (lf 8191210142822503530532) (lf 3375425) (lf 3375425)))) (node (node (node (lf 204807) (lf 3624108039) (lf 204807) (lf 204807)) (node (lf 3959808043) (lf 1144013269854748702) (lf 3959808043) (lf 3959808043)) (node (lf 13893214411) (lf 1130507969604599822) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 7010501416418004992014) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 1135002771930857479) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 9297969756748374245422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 1022424878290599968) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783959) (lf 999880487445594132) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893717) (lf 1035945571099918422) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276699) (lf 1144026463994478646) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909938767) (lf 1022439175700070488) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293461) (lf 1153024869035114522) (lf 3293461) (lf 3293461))) (node (node (lf 52228882882575) (lf 138546787041308) (lf 52228882882575) (lf 52228882882575)) (node (lf 516129) (lf 8486466157483194499150) (lf 516129) (lf 516129)) (node (lf 1908841) (lf 6494001588452941152268) (lf 1908841) (lf 1908841)) (node (lf 3342673) (lf 1153024870511509552) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646725) (lf 139646432673799) (lf 1646725) (lf 1646725)) (node (lf 90673421238057828838834188) (lf 1035940071326973982) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713499443340) (lf 1022413882368851988) (lf 112713499443340) (lf 112713499443340)) (node (lf 140753462165680) (lf 999877188910710798) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 11879587985) (lf 112159112134710) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 8486457132691753697326) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 140752723410980) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445872513900345131196) (lf 6936696430122569564182) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85231410240267290920763402) (lf 126452763656294) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 68723570860061) (lf 138546787336246) (lf 68723570860061) (lf 68723570860061)) (node (lf 17248805081) (lf 5682263784414951669772) (lf 17248805081) (lf 17248805081)) (node (lf 3211553) (lf 7010555469509138186272) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 1144026463994478620) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 116556286345300) (lf 55531042086981) (lf 55531042086981)) (node (lf 892971) (lf 855760900383555596) (lf 892971) (lf 892971)) (node (lf 3318163) (lf 999902477678149692) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 999907975236288582) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 125351037190172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151171) (lf 1144039658134372452) (lf 118211393151171) (lf 118211393151171)) (node (lf 9224444023323630321834) (lf 1153002877996924942) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624369291) (lf 8053309445) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488437388) (lf 126451891093534) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092016033906830) (lf 1022435872735952918) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056371) (lf 7969687075554907602964) (lf 2056371) (lf 2056371))) (node (node (lf 83418980840616371656237060) (lf 1026922978548154426) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857884217955877012) (lf 9297996781644673400884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882133) (lf 1022421581634715708) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249067261) (lf 1153025968278323222) (lf 17249067261) (lf 17249067261))) (node (node (lf 18143888187405) (lf 837764092583575580) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341815) (lf 9372080998813587701818) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280644) (lf 8191029985643268849676) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408183) (lf 7969885240535582031904) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1351813) (lf 3539327) (lf 1351813) (lf 1351813)) (node (lf 7046766629) (lf 918829986595848222) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 140752723214348) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 693632413309550606) (lf 1957999) (lf 1957999))) (node (node (lf 43433863667727) (lf 810743599364210734) (lf 43433863667727) (lf 43433863667727)) (node (lf 131404458762415) (lf 1144008871808253996) (lf 131404458762415) (lf 131404458762415)) (node (lf 963886882651390098) (lf 1022435873004388378) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16443547861) (lf 1153018271562596372) (lf 16443547861) (lf 16443547861))) (node (node (lf 83573018345606) (lf 1135019265209892940) (lf 83573018345606) (lf 83573018345606)) (node (lf 1531963) (lf 1144013269855060020) (lf 1531963) (lf 1531963)) (node (lf 8389353557) (lf 1044959921273897028) (lf 8389353557) (lf 8389353557)) (node (lf 3260685) (lf 8191075029336124031002) (lf 3260685) (lf 3260685))) (node (node (lf 34636831121431) (lf 98962086723612) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216672799) (lf 112158239834188) (lf 69823216672799) (lf 69823216672799)) (node (lf 108203214782563297027211302) (lf 6936696424625011425292) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195205) (lf 8560081975002093977638) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598033) (lf 113254932381701) (lf 598033) (lf 598033)) (node (lf 11745452195) (lf 116553870131230) (lf 11745452195) (lf 11745452195)) (node (lf 13893197963) (lf 1022435872199081998) (lf 13893197963) (lf 13893197963)) (node (lf 16040714415) (lf 792711605111881742) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957263) (lf 918833288956182580) (lf 5435957263) (lf 5435957263)) (node (lf 3288719377) (lf 1135002771930923054) (lf 3288719377) (lf 3288719377)) (node (lf 1098995421161226388) (lf 137999447359520) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872496543863466164312) (lf 1153043560330412052) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268893333) (lf 125353386082394) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 1135020364117164086) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909873183) (lf 5460875833932270125068) (lf 52232909873183) (lf 52232909873183)) (node (lf 3227927) (lf 1153030366593335322) (lf 3227927) (lf 3227927))) (node (node (lf 86441664369572614550798350) (lf 1035930175722176540) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 401441) (lf 1026933971449757774) (lf 401441) (lf 401441)) (node (lf 66527500754985) (lf 7231916387398939181068) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178841) (lf 1153029268558086192) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384601) (lf 98959536406533) (lf 1384601) (lf 1384601)) (node (lf 103915460059301) (lf 963883575726948382) (lf 103915460059301) (lf 103915460059301)) (node (lf 129756131000460) (lf 124804502519828) (lf 129756131000460) (lf 129756131000460)) (node (lf 958515) (lf 8560289127390813863950) (lf 958515) (lf 958515))) (node (node (lf 1812127763) (lf 117656804573238) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 1026916379263713326) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 1022424878693253158) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 7969714098252183502870) (lf 2089087) (lf 2089087))) (node (node (lf 102264984453258) (lf 139647037456504) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094009373) (lf 1144039658134208566) (lf 4094009373) (lf 4094009373)) (node (lf 17181688024) (lf 7010429357724455305228) (lf 17181688024) (lf 17181688024)) (node (lf 3178789) (lf 7010609512704666730528) (lf 3178789) (lf 3178789))) (node (node (lf 55528894341157) (lf 1026933971449659420) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943860034904068) (lf 1144030862041350228) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 811051) (lf 8191237151226128269324) (lf 811051) (lf 811051)) (node (lf 3457381) (lf 1153043563014766652) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 155655) (lf 3391851) (lf 140750239694910) (lf 155655)) (node (lf 125906229436579) (lf 963886874261880860) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 9298185951520720978006) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056429) (lf 8191327223218675843084) (lf 2056429) (lf 2056429))) (node (node (lf 1006739467) (lf 102263641554974) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 116554273030174) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232104501263) (lf 1130488178931875862) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023669) (lf 6936651393026784149524) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 138547391594550) (lf 10403111059) (lf 10403111059)) (node (lf 4094074901) (lf 1135002771931463726) (lf 4094074901) (lf 4094074901)) (node (lf 135804653068487) (lf 140752723427366) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457101795695841518534718) (lf 1153012774138593302) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 102264984453258) (lf 112155286552604) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570810909) (lf 139646433427510) (lf 68723570810909) (lf 68723570810909)) (node (lf 17181638816) (lf 8191020978444014092300) (lf 17181638816) (lf 17181638816)) (node (lf 3162407) (lf 1153024869437767712) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3416479) (lf 999917870841004112) (lf 1597579)) (node (lf 8486285992611741450374) (lf 125352379449372) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486430125394151096454) (lf 1022399588180606988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315497005) (lf 6936651389728249266190) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000833945388945089052676) (lf 810742499852582956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637770711055) (lf 1144052852273938462) (lf 34637770711055) (lf 34637770711055)) (node (lf 1513254010252525584) (lf 1022405086678351898) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007157) (lf 7010483405318030360596) (lf 2007157) (lf 2007157))) (node (node (lf 954846693886673028) (lf 963882479369502796) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307680279) (lf 9298077846437966217268) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564384981) (lf 140752723607612) (lf 14564384981) (lf 14564384981)) (node (lf 3547567) (lf 8191327228716233981974) (lf 3547567) (lf 3547567))) (node (node (lf 4093911069) (lf 1135001672419213340) (lf 4093911069) (lf 4093911069)) (node (lf 4228309023) (lf 927853681478058060) (lf 4228309023) (lf 4228309023)) (node (lf 134705812644037) (lf 6936669403027247153164) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326265) (lf 7010510435711887654948) (lf 3326265) (lf 3326265)))) (node (node (node (lf 319495) (lf 94566925828124) (lf 319495) (lf 319495)) (node (lf 11879653543) (lf 1135002771930857502) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 1022401787338113038) (lf 14564270279) (lf 14564270279)) (node (lf 8523735087) (lf 6936696425724523053070) (lf 8523735087) (lf 8523735087))) (node (node (lf 113811198713999) (lf 954858787440328750) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105872015) (lf 9298086849239174463532) (lf 105015105872015) (lf 105015105872015)) (node (lf 5704818709) (lf 140754333941786) (lf 5704818709) (lf 5704818709)) (node (lf 8121147479) (lf 1153024868632461332) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 116557292978260) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 102262634922038) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389304397) (lf 1044959921408114758) (lf 8389304397) (lf 8389304397)) (node (lf 3244303) (lf 8191102050933888303130) (lf 3244303) (lf 3244303))) (node (node (lf 17044242358287) (lf 102258474139676) (lf 17044242358287) (lf 17044242358287)) (node (lf 17047216314) (lf 1144026463994839116) (lf 17047216314) (lf 17047216314)) (node (lf 128108608413863) (lf 7969714092754625363980) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227975) (lf 8191210143922015158310) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187975) (lf 8926216220) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 138546787041310) (lf 1417261) (lf 1417261)) (node (lf 5436448837) (lf 140754333843470) (lf 5436448837) (lf 5436448837)) (node (lf 15906709681) (lf 8191201123528620867598) (lf 15906709681) (lf 15906709681))) (node (node (lf 5436088337) (lf 1026919680013271092) (lf 5436088337) (lf 5436088337)) (node (lf 11879702697) (lf 9298077843139431333934) (lf 11879702697) (lf 11879702697)) (node (lf 48934106488855) (lf 1022408385884373028) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 7010456384819777716246) (lf 2072827) (lf 2072827))) (node (node (lf 14563942553) (lf 138546787336197) (lf 14563942553) (lf 14563942553)) (node (lf 4094124077) (lf 1144030862041055286) (lf 4094124077) (lf 4094124077)) (node (lf 69825364353055) (lf 6493893502061884063756) (lf 69825364353055) (lf 69825364353055)) (node (lf 3195163) (lf 8560289133987883630618) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 954875276826345500) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1135020364117508174) (lf 13624713411) (lf 13624713411)) (node (lf 128108608659625) (lf 1153018271025725452) (lf 128108608659625) (lf 128108608659625)) (node (lf 3391835) (lf 1153043562209460272) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3359091) (lf 1153049060707205182) (lf 286731)) (node (lf 8412490009117514285188) (lf 116556286296092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172895966150788) (lf 9372081014206750490710) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1958091) (lf 5682263785514463297550) (lf 1958091) (lf 1958091))) (node (node (lf 10403029131) (lf 117653515780101) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884133) (lf 117655797940254) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609439662223) (lf 1022420479572934678) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007219) (lf 1153003977911222292) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 139646432886791) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995733) (lf 927840484519755828) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571270) (lf 1022425978875985968) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310388927) (lf 7010609507207108591638) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214830107) (lf 6040043548) (lf 2214830107) (lf 2214830107)) (node (lf 139100906021037) (lf 8486457139288823463994) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892579) (lf 6124994649384040972300) (lf 1892579) (lf 1892579)) (node (lf 3309863) (lf 7969849211738563002400) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1144040757645852700) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1022407284762116108) (lf 1646665) (lf 1646665)) (node (lf 1941677) (lf 8191029986742780477454) (lf 1941677) (lf 1941677))) (node (node (lf 112711552868493) (lf 918828887084204039) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524510375) (lf 810742496966901804) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107603027) (lf 1022413882771505178) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 8191075026037589147668) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 112159246467148) (lf 1237015) (lf 1237015)) (node (lf 3691421737) (lf 9298086853637220974644) (lf 3691421737) (lf 3691421737)) (node (lf 14564368537) (lf 1130525565012131902) (lf 14564368537) (lf 14564368537)) (node (lf 3227913) (lf 6125039693076896153626) (lf 3227913) (lf 3227913))) (node (node (lf 4093878285) (lf 927837185984806940) (lf 4093878285) (lf 4093878285)) (node (lf 8523341855) (lf 9298113888429124780108) (lf 8523341855) (lf 8523341855)) (node (lf 9003074085041039229124) (lf 693631313797922828) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473723) (lf 1153018272636338212) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 98959536390151) (lf 1368199) (lf 1368199)) (node (lf 15637815465) (lf 954862082686615582) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 1022407284896333838) (lf 15638143177) (lf 15638143177)) (node (lf 1958095) (lf 7969714093854136991758) (lf 1958095) (lf 1958095))) (node (node (lf 7600842263877932630150) (lf 1035923580867362862) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 1135001672419835948) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704738771141) (lf 1022420480244023328) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986798679) (lf 1153025968144105492) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 1144030862511161428) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648939) (lf 112156226453558) (lf 103916399648939) (lf 103916399648939)) (node (lf 1567302153985949724) (lf 138003608223824) (lf 1567302153985949724) (lf 1567302153985949724)) (node (lf 3195157) (lf 1153018271965249562) (lf 3195157) (lf 3195157))) (node (node (lf 52228882915343) (lf 6040240156) (lf 52228882915343) (lf 52228882915343)) (node (lf 516157) (lf 9298113889528636407886) (lf 516157) (lf 516157)) (node (lf 9076870068535266394278) (lf 6936714439023520940044) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211601) (lf 999890383050244134) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1187973) (lf 8926461980) (lf 1187973) (lf 1187973)) (node (lf 33538124849165) (lf 1144016568389681182) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 1022405086275698708) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153052362330144944) (lf 1153025967741452302) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 11879456911) (lf 1135006071070359604) (lf 11879456911) (lf 11879456911)) (node (lf 797232803100295312) (lf 9298086850338686091310) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110882003) (lf 124805576261668) (lf 122610110882003) (lf 122610110882003)) (node (lf 14020088513050675347516) (lf 1153006177068728342) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 50031738724379) (lf 1035953267681312868) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860085) (lf 125351037190198) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114587343) (lf 8190993956846249820172) (lf 17114587343) (lf 17114587343)) (node (lf 3490079) (lf 8191093047033168429088) (lf 3490079) (lf 3490079))) (node (node (lf 11476983971) (lf 1035940071326973980) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 8486466160781729382484) (lf 14161633475) (lf 14161633475)) (node (lf 909421) (lf 8191201122429109239820) (lf 909421) (lf 909421)) (node (lf 3342685) (lf 882808886426894396) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1044942872669454404) (lf 1138821)) (node (lf 1368103) (lf 117655797940252) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 138546787582042) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056395) (lf 7010429358823966933006) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 6040043527) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 8053800990) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071970524325265550) (lf 1022424877619511318) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023603) (lf 7010456383720266088468) (lf 2023603) (lf 2023603))) (node (node (lf 83417800140907063963435012) (lf 963872583764852794) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098981675319574692) (lf 98964100005940) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798002144061472918) (lf 140749300326448) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099733975230) (lf 7305766419586253045782) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 33537051025421) (lf 139646432690204) (lf 33537051025421) (lf 33537051025421)) (node (lf 138551150198956) (lf 1144016568389943354) (lf 138551150198956) (lf 138551150198956)) (node (lf 64328477483045) (lf 7305586270103599759372) (lf 64328477483045) (lf 64328477483045)) (node (lf 3408175) (lf 882793493264105504) (lf 3408175) (lf 3408175)))) (node (node (node (lf 565253) (lf 3441023) (lf 565253) (lf 565253)) (node (lf 7046766631) (lf 963864884028997662) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 124803965648908) (lf 7047028807) (lf 7047028807)) (node (lf 16980484301) (lf 6936669404126758780942) (lf 16980484301) (lf 16980484301))) (node (node (lf 918828891648401540) (lf 94566926450732) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524477583) (lf 94564040228908) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 1022425977399590938) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 7231916391796985692180) (lf 16980549861) (lf 16980549861))) (node (node (lf 84023517438318590189256710) (lf 1035940073541779532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434217) (lf 1026919677798596660) (lf 434217) (lf 434217)) (node (lf 6107521051) (lf 124807723745348) (lf 6107521051) (lf 6107521051)) (node (lf 3178765) (lf 7305631313796454940698) (lf 3178765) (lf 3178765))) (node (node (lf 34636831121435) (lf 98959670804508) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216705567) (lf 9298122895628379537484) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892455) (lf 6051252709085342334988) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 1153025969217847332) (lf 3408193) (lf 3408193)))) (node (node (node (lf 335879) (lf 9060139036) (lf 335879) (lf 335879)) (node (lf 11745468587) (lf 102258474139678) (lf 11745468587) (lf 11745468587)) (node (lf 13758980291) (lf 1022424877082640398) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 1153011674090078222) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973581) (lf 98964972421172) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 963865983540707374) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109380) (lf 1022425977802244128) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577781975) (lf 140747421122580) (lf 16577781975) (lf 16577781975))) (node (node (lf 270361) (lf 117656670634070) (lf 270361) (lf 270361)) (node (lf 105015911211163) (lf 963883575726948406) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451415) (lf 1044959922616074328) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326229) (lf 8191210137324945391642) (lf 3326229) (lf 3326229))) (node (node (lf 52231030431767) (lf 139646432886812) (lf 52231030431767) (lf 52231030431767)) (node (lf 499761) (lf 963883578008715342) (lf 499761) (lf 499761)) (node (lf 66527500755045) (lf 7010510422517748121612) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359063) (lf 855780691592855600) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1253521) (lf 139647037456412) (lf 1253521) (lf 1253521)) (node (lf 97318390292645) (lf 1135019264605519902) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062962225558880396) (lf 1022420479438716948) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140753327947952) (lf 140747018469390) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 1204243) (lf 113258757996598) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 9298113871936450363438) (lf 12550840499) (lf 12550840499)) (node (lf 135804653084887) (lf 1022413883576811558) (lf 135804653084887) (lf 135804653084887)) (node (lf 1153060609606975676) (lf 7010483406417541988374) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85232590831888008332066826) (lf 138547391594616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094074925) (lf 139646433181750) (lf 4094074925) (lf 4094074925)) (node (lf 14967054497) (lf 5903624713299868942348) (lf 14967054497) (lf 14967054497)) (node (lf 3244321) (lf 792721500716531744) (lf 3244321) (lf 3244321))) (node (node (lf 55528357404707) (lf 954876376337989660) (lf 55528357404707) (lf 55528357404707)) (node (lf 97926090784102505085681668) (lf 1135023662652145748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909387) (lf 7969849200743446724620) (lf 909387) (lf 909387)) (node (lf 3342687) (lf 140750105477180) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1044943972181082182) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 126450683035676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007486173379) (lf 1135033558257041510) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389501029) (lf 5682272792713718054926) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 8926461982) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1135033558256893982) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 1022439171270885398) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859795) (lf 8191048004439824875540) (lf 1859795) (lf 1859795))) (node (node (lf 117108257235091) (lf 102263507845178) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098981675319459988) (lf 9371783757939645825076) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12691760790363645214744) (lf 1022424880169648188) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249067261) (lf 8191237156723686408214) (lf 17249067261) (lf 17249067261))) (node (node (lf 33537319477269) (lf 918828887084204060) (lf 33537319477269) (lf 33537319477269)) (node (lf 4228341807) (lf 7896134317226884448332) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 1153003977374351372) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178809) (lf 8191246169420499304480) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1613957) (lf 125353386082309) (lf 1613957) (lf 1613957)) (node (lf 401449) (lf 927837185984806942) (lf 401449) (lf 401449)) (node (lf 5973352521) (lf 140754333827084) (lf 5973352521) (lf 5973352521)) (node (lf 8523735143) (lf 8191048001141289992206) (lf 8523735143) (lf 8523735143))) (node (node (lf 81604190059559036492267526) (lf 95666437537838) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 9297996777246626889772) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 1022439171539320858) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 7010609506107596963860) (lf 16443547829) (lf 16443547829))) (node (node (lf 963853893275631750) (lf 963883579015348302) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638710399003) (lf 1135006070466347060) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107602973) (lf 140752723673156) (lf 6107602973) (lf 6107602973)) (node (lf 3293453) (lf 1153009475872096282) (lf 3293453) (lf 3293453))) (node (node (lf 52229017165847) (lf 1035926877187244060) (lf 52229017165847) (lf 52229017165847)) (node (lf 69823216607263) (lf 1135019264605634636) (lf 69823216607263) (lf 69823216607263)) (node (lf 131407277777095) (lf 7010483400919983849484) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227973) (lf 1153018272770555942) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598041) (lf 113258757996572) (lf 598041) (lf 598041)) (node (lf 12550791339) (lf 117653515976734) (lf 12550791339) (lf 12550791339)) (node (lf 927853687049044106) (lf 1022439170734014478) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17248936169) (lf 8191147080333092323342) (lf 17248936169) (lf 17248936169))) (node (node (lf 2214731789) (lf 954862085975212084) (lf 2214731789) (lf 2214731789)) (node (lf 3288702993) (lf 1144009971319881774) (lf 3288702993) (lf 3288702993)) (node (lf 1098997070629994644) (lf 1022435873407041568) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1024123) (lf 5903651740395191353366) (lf 1024123) (lf 1024123))) (node (node (lf 10805780631) (lf 126452897726554) (lf 10805780631) (lf 10805780631)) (node (lf 9224218816401005428890) (lf 116554273030198) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451359) (lf 5534662810227242549260) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277079) (lf 999883785980477466) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 102262634922012) (lf 1318945) (lf 1318945)) (node (lf 1441185969645944864) (lf 1035941170838716494) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 66527500738633) (lf 792710505600253964) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211609) (lf 1153030368069730352) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646745) (lf 8925921310) (lf 1646745) (lf 1646745)) (node (lf 95119232770189) (lf 113255738097694) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 1022435872601735188) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1153043559927758862) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 8926216246) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 95665565417518) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 1022425978204897318) (lf 135804250415255) (lf 135804250415255)) (node (lf 14093884496544902529118) (lf 8191075027137100775446) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10403070090) (lf 1144052852273938437) (lf 10403070090) (lf 10403070090)) (node (lf 8389107757) (lf 126451891093558) (lf 8389107757) (lf 8389107757)) (node (lf 14899937440) (lf 7231790286609372577804) (lf 14899937440) (lf 14899937440)) (node (lf 3195173) (lf 7231970441589584003104) (lf 3195173) (lf 3195173))) (node (node (lf 88253503491431971867082756) (lf 1035941170838618140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 112713432342723) (lf 9372081013107238862932) (lf 112713432342723) (lf 112713432342723)) (node (lf 614443) (lf 1153029266142167052) (lf 614443) (lf 614443)) (node (lf 3424615) (lf 1153049060572987452) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p26950 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98c35284b9897212ec017409f8c2a184c04f909ca2a73e1c1ee8fd4a2830fac213508581320332826c04b009e0b3a156c6470ace02f48269085055909c631081fd04e12efe73782a31f912ebe8a089f3175e14fc5df51518c9e453e22a8498a29b06840d28d86a2973aac70884831d5145266df914783563a9a8a2cf8b1c92120c7c65143803a007c0bf5141a28215242a18bf6a283284429d8a22929f00ec01f854b09ba253a89fc2550f530ed432387018dbe1c02394c7290f513e9e42d854110cd39567d382a31ca944f6356861f0ddf1b7c377513b875e42da3cac80d0f2944e601c803f08f944de1d483ad117d44d620a8fcc8937193c24d503784aa40da13cc2790c3944ce3278672a10f192c33747018dde421c3805131875a0e8c460512fa25a36f40c88f32a25b06240ce8da6a16f1b7c85b86eea25713c4352512984a60d9c8755127807200f41728257052d449630886728f5b1eb4342512383fa33a2682c2311a09448615982bb06c1447e327866ca23b193438a511b807200f43378611052d1ff640687fc8e87010c40f87430181446637486eb05760f222ddc63f0b751cbe40a872f00c51dee3ea81e30f661dea87bc4a9105343dc03147fb8d5a187c2c4831b063207d41b1859f0dde1fec40e882898c30ad41134c45a232318462485090366311288cc1bb036a321c2848cc09917338c6548c4d0a12071c64551178fba1d6640f87589023209c4088684a22b120c273893ea217078c885875c8e9f20843a7511388761492888c0f9026d416637490588e73058409e417b82f61ce2558c37906fa2ac2409c81d10261a123f0c8150fc1443e3b9910d903e1d0a885c8150eed43d688590f51805442e2ab856117c54426364863f0a2a144c2a984130e0e1ffc2dd51078f9e4416410873892bb059c07a808292b725744ad8082a207155c2ad8bd2a20314f450e50ff8a4a1cc603187310fc543de87b872ea1fb10fc0ac852521f712ac87cc7e121ef20543e8478185da020a0c1c8150f0106060c18023030143d62ad8bd88f63194416844df868a1ec429c44d989b21a3426f50f387da0f9426b50f185fe0bf485150af8dd2196c85747b18f621eec3f550ef8dd21b4c329871486571b4419550898dce4222404c8090e29422e3dd87b09003203440048318dca0ecc84542ab85b20aaa380c8310f521b843808681068143b68228822a1d71b941ce908aa1d31b2431f86fea1cf03bc066432b82660caa872c4150b75438e598853f16713a5e0c781a11d2d43861bf90df85b20f7a86ec45508e5436e22680828ecb207c3b250d98e62018a3d2c7f50f4913b625884eca193149c86450d78b8e17b2394c7290f214356316866c90131a5c1ac460190121802869c64d0e25434632882cca19f1b5438950098dbe1b2c381482589864022392c7251049433612f861ca197101c23950c98966144a382c6e10e09431e3228704a18b193438c50c3904a209c3db50c18d9a1c0a85fc10702fd42f60838144a14f1ae426d5099896a12dc0174b2583c23bda28bc517164a18dc84c4517a14e2ce2288c5170d2a144285dc6470dc21b341dd8700a173117422d802ea16f423485ac6e10d9218fc38045bd8b1616f2859c58f0caa108c36b85d2a163115484b50af87821c52856c249048a16c2855c58f0b26089a402c729100a1802854c601104620cc40250a78a862702852c8270fcd428e22c8457005d4286015817ea13f1a941f7c09d07de043c01747ff8ffe20da84ec5910b2600ba84dc6cb0ac21bfa37cc6370df142668498b3ea12f18ec83350958dc21c02849c9c10a8a2ce2848c58d0d6e18c42d8508f84be0b42846d08710611ffe40e87fea1170bd41a046ff8dc21bfa844c6b90de53d2e06980d1012a03b40778f751e1206cc7a550879066208a3ccc80d0f3142163cc880d107104fe06980d1004601dc09f5083844a195c1145081809e089432b90508e63202c398507f87ca109a15cc04f0b820ae4113431f807a09140f48210862b0c54347831ea0fb013c12382b5044902c601c8287016141ee3a7817b90421dd20bcc17b001a05e2082c10502061a9283cc2f706b141de32880b7016218b404982610c3941d634b86a30a1d3e762bc867289df13bc27b86a49f373e6c7ce84331f413e6e21a843f1f3541ce2e3844920bd41c62c785c90c3941be0f4820ea0db01441f58455084941ae66b843319b5122624483eb084941a6834906b08520f94239506b888a11ca834c489205d419e375825b0c39419632a906388aa1872000c0110002131c1fb505f809e417a830c1010249417e114802d0851417628385010d49416e02884490105416637583c6a0af0a34829505581e20792829c03901611dfe410877ea0a3091402781e90451413e027824704551f1640f87c4a09b1b8436683bd0e0d412e41187290f52203c1a085fd0d0941262f885f50d0a0d043d6c813103a1eb2823c0ff0255411641987a88b43162435986210b41410e17b831c8b5f16342d747b98dc20edc0b5837104a60d12393c7270f7141060b98346a07f082c81ec58d080e16d281dc6af0c4a0e143775039906a1eae41387aaa06f0bcc1a046fb8dce1bea2d0c1fd0b4140d63a1881f0f99201e370864704a21c043008835104e201a3dac7b5206720cc41850318d721bea817c3eb0859) (q (ReplayFast.packedGroup 6 0x1b2485a87ff0b7520ce2228832a40f079c0ff52058506083a901c2bb01de0bba555c37f06d60dec55542ad84320ab2900c2ff23f147fe17b91f986be465c1ad51d984b647e48ec51fd82ca45828fdc25b06b947e6347835ea3ef03c405b51f582be050a8f9c0ed01a147c608b91ef8e9e1d6a8f6c08f02fd47ae04a817ea3d303ac05b51e7838e39228f2c36105fe05128f1c23d21b147861e0825f215e1a5c1b051df86b60d7434b86110e29477639e8752897b097c1b043ed87da12f28edc6c50e05476631c838f0de9475e07184ab220e02a28eac1070281474e0c08f34a3a31b0435251cf8caa1b5c21185cc8d6707f4359859ea39b0ef43f751cb8bfe0d1a8e4c3bf0c8e1c128e3c6bb0de9471612b8298a387095c16851c184ae18728dfc65b07821c6a8ded0b90c3944b635f912ca2ab45541af51bb88aa463632a918ca3731afc2d751b782ba04f28dac2f706bd0aa610c82a8a3670bdc1ad51b184ca0d7281fc6bd207d46be397874686570bd4195434385ea0d0a84fc16102851c2e3858709213e419a8d6c6bd081546ae25984daa3530bdc18c51a7869a06028c5c56723150a3e147861ca34b057c09e420b841618d42da51a38c6610328d0c367233f094c1a2519d8cba18728cdc34d078d466617b86a4a32f097c1e54829905212928cac09701a5464e12d9078a323024482951838d8a460a8c7c205052946362118494a3170ebc38351898da6194c38951878c4a0dfc3775185a0721c0a8c1c3af0e0546063dd87d0a2ff02f4737517d8baa45ee28d86dca2f34234377517787ca10928bac4b309ad45ce0d98f1c818b098406282d0a2e3102c26b516f849208928b6c3f70f86018a202c633080a16ba8b5c095019545a63928818a2cf1ccc3c7821aa2cb097c1ac515d812a034a8adc105024944b61058316a24304e4888c7590e55442620384b30a4e1af426b50cb88aa18cc86550fd812a0332872c4550929431e32d90cea18318cc35e84070b5d41de31b86f2a0d319642b78712a0931adc31886f2a083394c0de8e30a06f092c10a4c8b820e04f2630c5110a1e12ec09e4c4581de0342419c3e50851209e3709108904301248ae47fb8dbe1fea26fc6e509bd207e025915a903b3114645481b807241da2f9c5f320910ab61dc82ac902b039c87e46cf8d9e4392404c6e91011203e0289068901b1b94820480b8dd64482401c19f22591fe637290368fef011488845bb8b1616ea3fac04f18c104fe026813e8fdf1b84860412d807204b21a2c6e5068916762c4859c822f00cc08b4201806a0802101c035040507fe01a81fe87f300dc1fc43f7806e0fda1fdc03707f502a601880a8814b00c405240a78062029a055c031015504e60228138826f011409b4135808a04d208dc033023502fe02180be8187010c06140c18086030210ec0470439087e023821e8437011c10d411d806604721fec03707f908860238220823300cc08c44198092106220bc049082d1c0e37087028f27209c3c9468590661a123ebc8330fad1f0640587c08f1b202c3c6478390161e0a39ec80b0e791f4e40588028e93202c3a447c990161f4a3e3c80b0f911efe40a87be8f1720543c5475d902a1d723a8c8150ea11eee40a87c68ee31eec3b8476f8ff21dba3b5c7f90ed5180640686008fdb207440d47b38f661fda3f3c7b30fdd1f0e3d987c28fcb1ecc3f247d58f661f523e5c7b30f951e6e3fa879a8f1f1fd43c747858fea1e123dec8210fd91e1e41087bc8ecf20843b34735903e1e1a342c80f0d09018e39a80628e671ccc031472d8e5a018a395c72b00c51a062af83b702e60d0c34186e1068a17fc34085f90dc620d441387e70a711c1e37090c686831b941a043478dca0d1a1a1c6e506851b8e37087068a731b8c29c459f8b12167a8a0c0512281421602590848e73013439c511d8dd24472873c04b21cd458e3169132a27318b489c50c58dd24312869c6e921a5433e37490ce8573091c15c5081848a4202841c04f210502c607980b0a0631b9c81850ad8b1a42b283fc05120fd42f602690bc8df31b9c37c509b8c8a426a83cc6eb20f112260288488a0df09148375073849241ca830c03b20c108960278224844f013c1134229809e08a2116c04f045910a60288428885b0144216442780a2109a212c051084910ae028842aa05f014481747178dd21c5a38ac6e90e291c6637487188e271ba4389471b8dd21c6a115c04f0455083e01e820e86c31bac1b046f78dce1bda05ac039016902ce01c80b283e7164c0f943f18b220fc2095c03b0255049e01d8126824b00ec09240cf8096033a069c04b01a5174e2c785d2a08f00ec8234141809a05020a2c04d0289050e026814281a3012c06840cb8096032a066c04b019902de01c80b6825300ec094413d809a04f28b0c03b025916c62c685b08b6716342d945d18b1e17422e7c58f0b9d17362c785cc841b00f41064215807a0852108c03d0421084e01e8212881700fc2054409807e1022207c03f081d103601f840c882300fc20843598dd60d621adc6eb06b50d76375835c86bf1bac1af503b8dbe40ea2dac58d0b691bd637386f48de71b9c37951278c5e449a855c04f2155374e13682691ba5457e3e884aaa2bb10cc87b515b8196025c04c861ca2b3018c08b874f0e59455e6c68e8503223b7a8aac61504ca) (ReplayFast.packedGroup 6 0x162c367527b82be05028b4d1690db949e621191cf24e614642e98739049200a411252779eee0f4c7c6527580ee04f2939c4230dae143a832c58f20c949c60b98eeea4df0fcc2ce503da11620f484a49b18d7a40f24d6c9ad136126ce38e86f4935714f44d9926d13621aec19c89aaa4db1c8c934526b8dae1732934c62b0de5499e2f2864b0cd9433e32690cea4cb15bc8c452638e4641da930c2530681497e38f9088935b0ccc4d6503f8c7640fa92ec2f7062d496e357836f0ddd12e60cc81c7244904ee0148023027612e292cc30903fd495e08581090d49495604680eb20a602cc90d80cb24a7115432e849e802b005400684830182105c3e5874aa4a300a48d2524f81da0792926cf930e55451e0b09146a4971314922c0f9023511f623e860908e91dee073877b0945490e17e826306bd48fe21883e3023210841fb523582c6049a919c5b9043948ae31a85b0a447039c3e884a308fe486a831c40d081218cc8314f938e6a086c14f80ca9f17182c30d84789f1344143c380a907fa099c2ca82149e4303ec0c48118830711343168182947f18a42f647c38d7e16d23cdc4490b8e18b483184268e8701240228f2085c31ccc3cd82e08b7f0fdc3e187408b4704d4278c0130435133e343869509b51326301860f08f1127e31d91c088431f0c3ab441f81161d0a12ec1070e710806304861b052904a611d8035008a053486c40ab8992133c352405d885e017402f841f24563e3c0558f75025203bc0798f8d1c9236fc2198439010e3e2c7c483e50402102425f84d11d4e4524922846b014e1cec3a8811901ee03e40a08ef6840310bc9158f8f01563dd40948f8d08823e4c2198f8b0cce03cc23c906d09ea19ac2c14129840202ac7ba841f007e3e3421984411f163e4c127905a815748cc0558dbf24563e3c21781290842127c27a825d01d63e3421c8f8907ca10248a8907e84bb48ac7c7849f09fa3bdc27884f5085e107c0558dbf04ba04a4921803919a2334c82d82491ee20c947c684391f120f9491186a50b7e168c91f45bf9dee3e4479a8533039629822d1c10d011e0d440c2449f825248ac7c7841f085e14c2210c12924563e3c20f842f0a6202ac6df812904ba171c2df842f083e48ac7c7803909ea13f42118421093e416c2f3840d0401127e77b8f911ee20b5c0758f8d1c920b4c151848503aa28fa094d22b1f1e3e340948527093d060e2d1840a825348ac7c78f8d08723e240558dbf04ba149c419841f085e04a41f280390bd2179482d840b01d64542094d22b1f1e15d47ca40ab84ba04a40558f6d085e060c7c49235246f16ac206412981563db4094802901ee09741268f8d08723e242d5923704ce083a924c10d0d4904a6094825ca48f03e408c5245a4563e3c02f84e109ea13f47c88ef701f207548f7c11923de1fda094d22b1f1e04a42678200825348cc094922b1f1e491434a85c309f620cc26e524581563db4094924506060804028824d097e3a9c01e80a124563e3c02f805d19a2334c26485ab07ca4524352811d03da1d4c107802f0e7a099c04280a4a48b02ac7b6824d24563e3c6688cd303063e2426485ab0d4a07b41084129a4563e3c09484d1040104a60558f6d24563e3c20f842f19a2334c0948f89087a10c47c98f8b2486049c1268029020a0c4c2d48210a48713ec298412981563db420f842f07ae3df41888129005610342d5825ca4830914112523f87ae3df291ec4d1024d1cfe02f805d00c207fc3c287550e7e48ee08b800d0149451e27e814084bb3e4c2208f8c815702ac100cf89030710e47c640ab84d6107c02e8061085e0974006800f01123cd47c684331f160f9491b840d08121654230820103061cec0559147247304040935237814248ac7c7805f00ba12fc2688ea72292046423587530e7a02aa12ec26b014248ac7c7805f00ba097425f84d11d4e4524052873b0ea248c6184811c84bb0974217923508190976135805d2462118405487410faa3e3412e84a0a46309ac2ca9231085e102491ac3e524673e2c2198f8ca46302849158f8f00ba018426892312292004c05282010f0a1cfa918c0a124563e3c02f805d097e13447539149014a48be8ee8118a45b03ec0c88118883f107c7c7922b887e3e32914c08f0165488604d817e883f0184217816102ca3bdc753852b24423e34219843908823e2c7c48f931066107c2e385b71ee20c94297840d0b2a16ac7b6830903ce080c10f87350ef9489e3c28754a44b021c06080a7220a1d12910c52b093e3e3290fc11723de04da24fc42f086610e47c591771f11097602f805d085e11fc219849f087e3e2c7c783e5084a138427e84f51dee3e442428e4904ba457490f8f3484bb334c66884331f1610fc7c7842f07ca109427884411f2641fc2e192230d4a16fc2e38051007e488479a8095021a00bc12e90e70599488e2d384cf081948862198f8b087e3e3c21783e5084a13d47c884fd1dee138402f805d243f03f40e5813724361d6c6df9105243b0664053473782ee1d9439b521b811a03ac0665219a12a485e81c8340a42b092c10850db807e436a909c7ad0ff1484607e8134a41f036c06c8f76a41b022c06044a781ce037472244a189420174253520b8c8e09543805209887e3542681cd431a0616e46ab47b3898604623b1c7b30ec512e625c85128b77))) (q (q (ReplayFast.packedGroup 6 0xc2408b51418892171c8a045a98b520c7a973c16109f20502972c1e70f1e1e140ff82d904354b8e01a814f008a110c8f152e1829603f40d9910b02694b7e07d819502aa130c86bd0d702314b762469084a5b7123c21252d9804a032a96bc23103ce080a96ac48f21f947be0a480f9039606548f752d380ee01ec29852d1834241ee0f1907b02314b3e222848f22ed4b3604580be9007200c6ba818d1af54b2e35d86b7042134761ec83d51a394b2614a829b01e602ca651c4e719454b1e04a909c8b674aac2d952c581b2316a595c5b916554b0e1838153022d48ee0a480f90269341691d8d3d08723542673cce71a0a33ca960c30b240d4afe0ac815118fd4af686c875302314aee07592b9811a032a95bc03d00720a6a95ac3d91a4934261ec83dd1a1148562c6859324294ace0ae80ff024d4ac69588c77060a31c2958c307061233a2673c23d046e339a957c037006a33aa91dc441087a34da5f8c0df01ce30da4f7c72f0e5a1cec3a7923a93db27bc2eb89ec97db2fb45f852ad806600dc63c52ab803a019c0594c518086314227ac44709e94aa63af8136a54f33540c48cb498d331ec2738c68a54b063c65f4bcb8902138c5e552a38d161bca950c15f03c94a7e3068613092a327c64c848109c62f442998c84a537058c8b05295829e139488bc137222e147a949c101025539ee3918e7aa0bf1f8c2924e81a0c201a42f145ad82ba16b20bdc17b03c539ee34586390de539c601180b29caf32ac1848c6a98eb01240228c9897df0f7463a4bed8b1a163c5f785d717d9319e1ee8d1098cb0a1c3384c258b1a164c126821092e70bb433944f58b1e164427a842885c30a8c1704851909a2144041484b9092212c0414953864a32224a6cb39065a2dca2f1c03b0bc523b6672818f03421cc46618c8300d24182474c1a1034a3092470c3dd1a291cc60c78730908733241848c6e8fa735146aa84e7193d1cc666181a1034a320c61d85e3820216ce047909c8b4f1adc37d4313808a0c4c718450d8e62147a20dc6030c160b42189cc6518ce011c72c80491ce616cc2e5831324ae106c8a38e7a8837106c2ca80471cb2319463380491ce616cc2e5831324ae171c74085b700b2015c36d85e30fa61f8c28685a70281106e20d80471cb2319463380491ce616cc2e5831324ae171c740831f1cae210c73d86db11da4a5418481251c39210e0238e5918ca319c0248e730b66172c1899257228d0c4e0248e73008e39642d985c71d02172c20d831318ce319434786bd063e395c4218e7b0156134c73888e91c3916ce0238e59009239cc6338c650b6608a401481f111c2141482f814091c3012473980471cb216cc1148029228e39ec8288e5708360c4c35e88431d0211242f648438d7a25cc36d8e7111da135494945b3808e39648288e57009239cc040807d0b6639ec27e8429005605022d9c0471cb20924740807d08361b6c47683091c3a16b607f812488370124739841b18ca319c18986c10a0a254c2d98e528837011c72c80491ce616b420d816120be39ec2e386db1d0116b61898303097e001c02a841b0246169c70e87df0e9e046a20dc41b06261b040238e59009239cc6338c651085169e18984bf00aa01640b085251cf5143618984bf009239cc02a805909c213f42908e7a88370c4c0248e73088e020403f807b0d8214321f6c16109fa4a62189c3ed009239cc4a684fd1cf6106c1898e1d11c239c41f2929d0d7e169c2d68e8091c30c4c70e80491ce6253427e8e7b09c2011c72c84c5253e238494d8595063e0c2472b529f898a1384003805500b20c0c08d90d78eae1f9428f431388360124739894d09fa39ec1f680471cb2411c18986bf1cae4a7473889731d02092486b49738db616644b9529d87ca103220dc0491ce6253427e8e7b0a1213840238e590102106c224844520a208a47408e711cae00a42cc929b098a387491a8584a537002c02a80590a3e0fec3e087e2929b011c72c80491ce641cc740929b1cf6253403f8445028239c407f929d1c39253694d8e7b009239cc0238e5920e63a0494f814102ba387436d84c312994a7e1f6802b01fe38742d686bf081a39c494ec4c50db625322d6c3ed0db6253447684c5061239c472b85ad08194a6e0248e7302c24a66223853091d30c242cc88e887db011c72c80491ce6319c63283ed02c213f42238843828200ac92b85cb085116ce0af8143027a0424282450d808e39640248e7318ce31942868229005207c428281408a1b39ec0238e59009239cc0268c6718ca171c2e58e8124ae1b6c0a088430836020a1f6c3ed1ca6057c0238e59009239cc6338c650a1a172c92b813c8a1b011c72c80491ce6319c63291a5005600a408482290a0a020421443ed808e39640248e7318ce31944a985050b66172c92b83ed0d491416282850d0d49254e0238e5903e20f741ea8e6120fa39ba4a4c7750e9e045a2d9ce7b008e39640248e73106639c482890731cae16cc74085991292254c28e8972a0bf01fc03e905ea52f03fc0ae8140a52b0574949c3091c394a460f4820ca51f1ae483b528d81e6414a945c2fd04c60d62944c163024917362e9916f0b994a1e0b29060a50b03cc23b52838c5a03c423c528181da45aa93fc58f0dae474293ec62b071a471a8e8c4b323a119de8bc86fe8ceb19dc30186748d9f) (ReplayFast.packedGroup 6 0x11c654f8a670432291a237c46f08e2187225ec3c109794f4e98280b2a7a344349ce429ba592023c14d53cd81e602da9e2c6030c1e11ca559d3cd06fa0de45594e939d2606849e253cf840e00ba850c02721410f9e1f38408a79b27141bb89a8a7971f5425153c980f64f1e03f81e4a78b3a4c0ca8f30a29345240d081a51af93a4e749818f1d4530366068b41065a2e1a9e1ca350a7e306a9e0c0f503c94efe04e808f08f1303619c833316352fa660c8be90aaa303283ad075277b1ce428c53bb804e03329dcc2fd24c20d82987c46b261d2c6619c8b18a0130ebc2b29008a76f18b4327845522a21254979929d08ed1c161d7855f0e094ed604780b4a76702740bf518f84b2463a9d8c3b3076e29729d7c25f20f1431e2b690c68b3f187c356859ea75b188416c827303160f7a9d5c03d00760c520f9c20503e54ea614a81f50b3e17549c542958c5e096c14a53a7a4c2490a876c37705b2094413850eb86d6095489e90ed21d517e61b586ef104641141d186cd21d617e48bc45eb904617e42f545f784ae18bc30e44df8abe05cc38287030bf217dc33f84dea73f112421251cd8dde42348e653738c8e159c05e93730dc54986012802902fd373e05183831b9d45e68bc909486db0bcc1b692608beb0da42fa51558dd64552413c58b104d4b9611d92e4a0f7054483d52d182964b42987c0e3261d4d9622293649e97012c7a5503d8d9a40f29c6c43f2719442e07e910aa69703749a553698d8a4da225cc0dd09714c4606f9310a5fb022c97e401581ba005209dc071027546de07f91b6a693110c9a4523182a648c2974c15325d14bfe06e92fe8b8309242e052eb829e4baa960c231258116ce01c85b2a44b035c912524b829e492a919c2372465496611d9258935714fc4d5538f82c24e7a99dc24d26754c06126938ea47b059491e5207889a4c02367c231240d190632086cea74b042439c52678c52499a8ecc38f23b148161259204a41f037490744a781d2129a3fbc1490fed1fd612387f4825b058c096539b81d64e6a9d1c72305a54bce04692f2a743058c91c431380860c4a94ec4452539082e35f820aa06318dc8185177888a45da840c1e9210141fe222907ea0df00f4837503d876640f4418537d85f64df286bc15521ad471617291c48bd741141a044058bd610128e3c391238d17d61d1816f207a0d122f7c5ef0bea48629cfc4ff02814e7621f80e90e554cee226933a89ab133426a86a4a737023490d865d01954e6687e865d22d54e5e022814f0e5d46e610691b9041d4e56040807b0ca20bba9c9c64f0ce24e463048498a71f16ac10847b381f605540ca87b2a71b1214251538b8c5e19c29a4c15b2691002e01b87bf0e5e002c1fb538981e64dba9c3d03509454e16882935aa70706d49665381813a026c30e537f813a117a856d0ad04514df617c802ea6f700b4107524183d249028ccc64f08aa18b430e4c058dd646625f2c2f905f642e25edc2b3152703bc40f4a8597b62a4c542855515352f6e5f28bdb0aba30125f2c5630ab22f929bcc16303c94d9e26c84d70d824182169c62b21110b2e16986110595169e31885a6a3474d9c2394633a34611e223ac47508f218cc94e53778b2216342065373a6e607729bac0ed21f94dce3b7883aa6e303c49b7c08f20a54db66fc81ab1d994dae316824f21b611ca9b4c6a90ced20964128ecca6cf18ec829847ca48f05249235365a0ba45da9b1c12724fe04929b0c50902814c3e9858481261d148e86c87e30a454d7e24d8833265241b432a8498a493102499483e70929043e0879248a6bb11ac0d5935b810e4d6a4d8c63313614d6e06b80a6a6b309fc30e535787c64c8a9aac481264515a62998568a6a701f403c81e4a6a311fc212417b82f6029a9a7c44701054bfe04592fea69b11fc2708424897311ac25c534b839a4bfa9a4c6db0a494d1e247921aa68b130c95e429da1b21de40f142938526182c14e53438d82136a9a0c4e10a614cfe0b392f08b8317043288226a67b139c28f533b8b5617b22d7c6290b5d25264a481e2a67306449775337889a103299ac44908514cce2278530a66303c4059532f89c2050a996c0f120a54cae01583e10282138420b532987ca1114204532781c611a4053532588d6029a977c089014d15c636a857125dd4c3e3e887cf0f76441498793238866105a885c14b0366442c09b5321810e035c060531f888e1092968c0f925a14c7604680eb01654c6e2748416a63304048f65317849a416a988d1050f0e4c4298ac4a30fa21f343df910d07ee0044060531381fe050232cc6590e314c4623681a507ee4c3e00880a68603006400f808283db07b4180530d820a049a985c4330902128a984c46d014d4c1e1f3840a9e43054479053058122024c30e530389f24bd2980c5ab081548de2269236a523091494852ff8906030297ec1c7054602fa97dc1c724194af601992bca5f300cc0aa843f257948f6080923c92e718bc4b952f78d721bda97ac16123a926264c4898f0ab6265a979c0eb20a54bc601c80f101054bbe32c871aa573126c22a84950992197495c47f986ca0e7c3fc4baf8d521bba4f3cbaf13ce2eac2a5854713d52eae4f38a090a9a2eaa4f3c5450a7a15044f352ed8916124430e42b385660afc30e523f81f60654263923ea5d7139c09b52e981f6)) (q (ReplayFast.packedGroup 6 0x209e3608827131615145434827943a187c37e86c10d4e1a2c3449499107220dc41a87fd0fda4294392913d06c60ebc5d593a7230e0e044d08a0910c2218c8c993d504b618ec0b490a123324efc01789f7020e114c29c84b1140e209c506864b292e4ea2413cbf30d8a2874353868d0d0e175c36e851b104d52668c18bf28fdf0ea43f75405a3162a5a14cc1812452096c14c50b1a1624eda5fcc53d0a822eb25f9cbf30d8250145fc40ad815a4eda1a3c6d1068d525e17283caa77b1e0c3d148318d1a1a1c9de850e8f5b1b8417a87ad10612fce5f986bb182d5256846913c97e71aec3608bf30d7614f4a4a4bf397e62fea5fccbf517e715145074a1d8d821afc50e8bf3143a2fe435f86c10a8a282a8bec6a70d1a45f293cc65524f140e6333861c982718b48664a1d97f214f42a586bf14390d16784903906892fe635d86bf14521b045fc853f1825525629f8a30a9270ccc5b254918666273a5ccc44708512e4e8ee9246880f101c23e4b8f9cfe06ec79546ff8d8a1bfa4eecb9313ba52445cc49dda7462e4c5c7853f13b952462a289dca66b126422d93348f170ebc4f145a38eba1e2c2d1548f850e4e22549c0ef1526193c06844c59fca3af42628fdca91b0e9c52a548b82c64182a44c2ff06c1521e3a9811aa90b18b4338548386f228d2a40c2f70dd6097c1af947fa70205faa3ec6632609467612f919c86cf0da41b389a8a8f71aec93654798c5a19caa3bc4d9096a102a2f9c0f92579137e25885f2876f0edc26f43ff88ae0ffaa1ec6a12879433637590cca8270df4a09540d887a50329dcc26327714fc61b593f0a71b03749c6534b81164d2a97ec0db25f900562198014827701a409d54518ad65142a0fc629283d16f636485bca83718b4a0d51c18dce4702359c6210d654936023924c8e171bac38554758bca43028a6d14d1d5e06ac6e4547388f211f42648457266e4352a38c44b0a61496e316866d26d619ca2f8c5f124b551be601853f143150960f7822ca79f0ad4a1246318c624f3a769c4c11da551ae390946aa8db15ac2bf54558c5e5152a35c56d219d487e07c921ea8d309541a0546786d20dac51a4bf797ee157c545546585ca4e2a1b2c36906ca270aa31c3e50815472e3d590a52395507e325941ea4df19c423985d524dd46f632791bca22f053c88b545f8d82135c26d840328bd472e8e58538a60307a49805461835e069c6df545f8246020a8e3c5270ad615f2340c639238d137e340903909bd51762b28c02a8b7144c36b907ea8b319441675457878e0b32a28c4b328a151561728672a8a718ac3919132a8a3149c93946e38c8a156c371544f8c12183c337428584ee0a1430e45d18c961742a26c51b0b093afe75381a71d7d512e36b8512a893096c17745b18c521afc2d854478bde45e2935c65724d520360848144868f15641a343ff87fe11ca2ffd25702890ab612882ac8bf70924115434787620bd437284af02e60d1c29c85ff0bf61eb4406434787620bd40b98346a663023c9985219877e42528c2c3b50c8e095490c47b9876e1ee42b29184a88b4e040be54438c5e0a5a200c40107e145f68e7917d24e5510631782988b7b18fc2de47a986e6094c31287a8a87f03b4066543d8d1616348378316a87705ac1a254399ff61b6c7ff54378daa1a922d8d3cf0b610c3618686a48553094416c82a8a86b18942fc543388461b5c32a85cc9e130eb4a184e5b9eea3c240dd8e5a8def1aec37b54318c8e4252a17c251275950b61c081e11f0d50ae73481c31f0d433632890cca8533fec7f884c51d8d509e312837f22f102a604380d7015117de32885f6a84b091c17754238dd2196c86654219ffa39a40ea8f14a83f1794338541d8c5a4faaa0dc45508ed47c607c814923e144468888136a7d34e049f45419835236828b2c3c122c9470631c8e7b23814f3e01f803d0b6916c69e785b09eff36f47c084691efd25260c48948a7f318948c382d904a24fe441554178dba13042ce53df8e42502c9ef49c58ca20f2a056c4550c9e18b424a9151253a02b423b40af86f60e044e240ad815a02bc06554158ea21f42a09c25105b24f92825d305016917ce1b586df073a0bd436885f320961bbaa08c17302d62892a07c36106ba0bdc1cc540d8b320fe2a05c53d0a962892a04c04f00a2174a3c6c21b0f1a1d7aa03c081044d501629e854b1441500e0f48226a21f443c0f1417b8112037c0c5817aa80303ec08b51f1a3e204d24a4c0fb02a225229ffc7d10f7e0fe258cc17316310416082812a868b0e7c12a8344880b1afc2024343873a0d0a9fec023024d4fee32e8494a7f31e5413953f782de2dda3f4c16f153507ce17c81f28bfb194c36985ce868f1b943f487eb1026422c2fe8346a7eb112c20453f38e5e488a12cc53f16e907ce12c81f2a7db11f42228474852700f401c8292944705ac0b98a228b631f0c9f685b0a7e30da41b389a6a7df112c2bf53ed889a10229f5c45508f14fa60878186a7cf0eac0f083dea7cb028c3138272a7c701f403b82eea7c33de479881cb1de54f7e390872327854f767238ef503aa3e129edc46b09554f661ec8e679cce3c4c0e18e269ccf06fc0dd8e66a7af37246b181d51b194f5612d82f707160d7a8c9c38b23252c66257855d08a614e254fca9f167e0cb45c24a9f86662c62523c25f06b9) (ReplayFast.packedGroup 6 0x46dc6474a2f8b1e164c14f822d145e0f1467d8333184128be2c78593053e08b467c8c53053e163c10c83cb154228bc0f0832519a2324c0af93c098a70a7ca4c949b079642c468592810546314aa4dc29f0c2a1a841e58360a933163c2c9829f045a33e61e58cfa991f323c1928cf8a92f4d3c68a4c2198422e1c10c8b08a927163430285910d16422483b840ea8cb28cca2ac33313ad509ea138d40a82f505c66b544788fe41fa904d209088611046a55209a412355aa13cd510b723402a0bcccb0b7233929dbc43d088634e29d8cceb25ae33f24c1cd350b3233b243bc87713054ea608091ea90ef0e0443b4a4995be0e9c5245391889e4dce1278700a69f16342c990e8a62f30cc2358d36a58f30ac666826b199132be65783dd194d089e1248226a4330f6490c526f848e42aa929c07300de0bba90ccd250cd6349a90bd3df17fd473630686050ce11e062c68593007a092c3c0820ea38b163c2c884fd085146ee268917ca363123c83f494f8d3e1a2c2bd8ce5129e1cc28cfc249215545f6225937691c32384672517b8d261a7c2bc857b0a1d44b62c68593050243a6125820ea1c3184c34f858d0c0a1644345844b08f2136c20750c3820e4b1a6adc5d71ab542c668583dd19a142a632894548e2f15b438b5095a12a3cfc0cc8dcaa12b063c0d28db4a0eb41d475881a51b1141d60d090748b7b43a43ff85bca0eb06ac6e547978c4a2eba3c9c7930f2d40963019390a0430e141c4885097ef11349244bf39cee121c8104baba05640942418e7e94d7193c028804b14d51bfe32286fe971b120c79b46538ca61b4ca044b81807a4c5a5b4c447228e13f40158424855709441554b458d2e41d258cc2b3103d2bd61df937295d311ac242922494f701449a747f986e2467a1b6c3a306d91ca63fc872921d929ae22a849694830ed450ec6470cf10cae1d8832a932b032c8b591b090c306d473648198baa190233ec67d0ddd205e2c4861f215244f2380c58f0b1a17b22fcc6ad0bf11b761d186798e0219e433e92168cf3425433c87008d8f093410742fd85fa098c1b046c1a60a02c235fce631efa06ec78746bb815a0c62341cf15037639a233dc38b05ee44b22f7c08f005d17ae341867f0cf60dac1d185ef288e17ac377463fa8ce278c1c08b9c8b9b02b401e803b063512b61998a5e815b18fc520853d015909ee39090d2815b02b43908861015a1a1c35386bb17e62874360863f14821934869911d20d2154c28e84ad0d8e1afca3c90d5049e175436e8819102e42943eb84eb082609ec22884570a724cdc29f816908fa03cc2e682ef056a174c1998b81082a2d722e6ca410c7e1aec9ea8a0313c22c644ca427b8c9a4354a3c824f0c5a1a1c88e868b0d12187413d82b1266e113401685cd0bd929065f9863f168a4ea250ec0ad28d61aec5f9863f143a14f45044a1d86662db2504c33316d1218e390911c9063461c86190e08c7f2fcc43186c10c7e209e1998b5e8c7f151452040ad8c7e1b040568bf306662d9a3f6c62f238918fe05686bb278602b4a05463d8c3611ca13dd2850d161a2430e8477260a09ec82940ad904e2ba42b3855f17e62bd45f98a090d8a18fc4188f09106e1fb44138ae90aca157c31e85530d7e1aec360917d1806151c0568bb2941318fc418882715d2157c31e8bf3143a1afc36086a714f629aa31fcbf3104e2ba42af86bb0c7e4732418c82715d2157c5f9833315b118fe57488270abe18f42b38a091756209c2a98ae90abe15945f9863d0d4e1b145c68a09075e2fdc31f883097ef151ca138ac094132fcc4138ae90ace157c2a98a0915e92eae2a38ba09063151c5d9883117752e365f9863d104e2ba42b3855f0d161a2457a925306662eaa57ac33316b12bce328946495d32fcc5748af186662982574c63d0d76524c29e8a6694f7187c14f85530d8a159c53d8839106e1ff43f68547282e175c5ef80ad177529ae413855317e61b1450e86bb0d4e1a343438a99182a15941df8a7b0bae29ac6014ae18a7a152c50a4a7b8c8e4862535c5bb082620dc28787ed22f520c632e868d0d0e49cc21191cf0a5214ac2e9883104920c04063849a8c7b18f44304a418666272a31ec8270d761b045fb88270aa62fcc3628a1d0d821a9c30f863d06d60e8c57891790c8a282453d855f1799282635f86c10d161a2492993b68c7b209c360868b0c7a290450486450c5a29ac2af8b8d15c22f32535c62d14d629ec570c4552199290636083af0752297231ec8270aa61afc360868b0c7a28241d783ad148118f632286470c7a2ba2504ca1d0c3e209c5f986c50d821a9c570917907021bf44c4855f14112b8622a8a1d0c3e2fcc41385530d8a1afc36086a70d161a2484a88390ffa18b49db91990c9e4fac13d926e8c7b18f432390b115c12bc62a9836b074644fc8bc90b715e6191457a855715d246ec5784bab8a8e2d3a413c827276214fc5d586bb13aa524e1998bf2a7632eac9d4cbf30d7647361998b7497572fcc413853d168b152ca484a078e060ebc1d4898493b7107424a49a1866627524c5c33314cd209e3608a1d17e61b14431882713160dd419986c11395209e43188270d8229ac4d0838113b5268650e861f0d821a9c8e68b44931744f4411903327621c0a431cbf30d761b04a4948278d821aec413949317e5218635d86c113cd)))) (q (q (ReplayFast.packedGroup 6 0x34f23b5c42f276e10dc367d1c51a690c66350868b225a0c6490a45df98f2054c9568235042e011c67581e70612086c3c487350efe1e7c9d8833b05be0c1439585df1a791ace07c91588b3f15ec69f43058cd634fa16fc0d50ed633ac0f383051a1a1acc16f8cd50e6a167c1e7d2a1192d0c160748d3685bf1df416f879f0ed633ac02d82350d6633541e78c5701ae30cc182928d00461b3c19d830306124a2463c46cf864a469464b430584ce0a1c36783051a3d0f3e3598cd50efa1dac67581e701aa0f3c133925926f231e21e7c04b0d6633543be82df0f3e1dac675805b046a185435087b71a560c841e7833b1a3e0c0c1848c79146a0d841c947b78d3e181434582bb24063114127911f0df615eca0d872315fe135c5fc8b0685bf0b7c3b5c76b1a1a036c07083d718ae30cc68f828d25e51dae2c68593240a30cc0718d3685bf0ce467586cf04ce0b7c6868d3701c630cc37d80dd18ad1bee046928c8d670f6406c80df1a3e315c619863f811a02c22cfc235064a086a2cec3dd19a90b8e0dd8c4683ef2c240fac1b3036a310a057c0af03ee07d41d3832d14a90b36025804f05a907de0fa80af074a07dc52480ae83ef02bc1cd860d0c2a163c0fb9051059a0b949a741f7815e0e6c306861503ee0b94166836715420b8a0fbc6a10d160c6c18b81f7015e0e6c30686150b3a013c43b82d1146a0d841cb459d8d421a2c18d831703ee02bc1cd860d0c2a0b3416a804b0b3d11de1d3839d14dd07de73d81f5015e07dc23b859d071a0e9c537459d83ea02bca46832d03e911de0fa80af073618543508359074a2b8c23b832d163d11de30686150d421a2ca1e8317269e0b320fbc0af073a07d62ce8b89015e0e6c306861503ee21dc0fa8adf05aa24441728abd269e0dfc23b858d16fa1a8434583170c7d11de9a786a10d1611dc350859f946a202c1cb459d83ee1674335868b03ee39ec55e80af0736183430a887703ea2b7c16a89d725e630f4051907716a916762ce81f71cf64d3c55e80af0736183430a887703ea2b7c16a89110b1a2df4350868b19e607f458d831b13ae4bcc51a8c3b0332330a2cec58f170616344708b7c83ef163c5c1858d16fa02bc0fb88e105c70f4c68a41f7815e0e6c306861506ce0b3456f81f5815e0eac53440af815e07dc0fa895283ef02bc17186050d160d8c37a87b7171107d60578d2705c607d45c48605015e4a8a0fac0af05c6163c5c1858d16fa07d46ad8b8683eb02bc2ea858d05c62df4356861f225a21dc16b890b121e34cc67a8d07227a354c11d81e7105620bc3fe87270b3a0f7c21c815701ce1ccc3c7821b053e0f141a689d7198a062c9fc8c3d050e2af2057c0af0cd607dc2c682e316fa1c8c5c480af0baa1bec1b1913d10561ff42cf81f5105a1dac48886150c0a0a5c05089d70d66044c2f18c0d07162d2455993f703612ace17181df27ee32ba359c2e30b1a2df43918b89015e1754350868b0ff630320fbc2e3122216345be8723171202bc2ea86fb06c644f441587fd0b3e07d4350868b157a1acc58d831b0c2a1834335836703ee0b6456f82cf146a29a41ee8b4083ef16341718b7d0e462e2405785d50df60d8c89e882b0ffa167c55e86ad03f207dc335861f0b3a20bc393879506ce242c4878d0b19ee0f7c68881df02ae039c21c873313ae0e5c3c7834d043650bc65746fb85c6275c17186050d161bec552cb89129f15145bb40af8b1e0b8c5c1858d16fa02bc470c5d7170d02be171858d16fa34c44708b891cf62af4057894f19e607f458d838d078d253e73d858d0b2644b4109838d15660f12057c6a10d16349405783d7292e0c5a470c2e30b1a2df4356861f11c20d8c89e882b0ffa16741f989d712221a7c345854b16ce253c26b48e185c634943dbc38113ad18fe8918b1a88ef0c6c1cc42e38b1a0b8c23b863f05ae0d8c19988e107be1edc3928c23227a3072470caa503c228ca43bc58f0b261ebe12382288c7f1ebc5508877078e0b8c3d78aa110ee0d34350832d0b1a164c345863f07162e6c47086c706360ccc5198aa515a207845a04b9b85c60cb431f838b0f5e2a8443b834d03be0ccc350858d0b261a2c5198aa515a230645a0816d06361b1c6614b41862246dc5a092f3258e2d0e07693789683183430a858f0b260b3c114807900fa07946578b099912071c6254ab38c2a18342c7905128ad2a862ea91cc946b00ec2c98591012a04040174a2f869a0e523f4d4110fd2265a43bc60d0c2a0b341b38d308f5f28bc1998b0888ef1c8c1718877071a39ec1b1833317362b44519825322521ebc3ca89b512a6163460e86210c26181416b937304e64f9422680a108ee2f1a4dac60d0c0a19b24a9c60d0c0a19ca43bc32d0c7d0d9e2c78593049208a2171c2e3065a0d9c31fc33316810d9e350858f0d160c5c18c905115410b8e17180af815e39ec55940af815e520c5a142e38d161a8418b858d0b260b8c035820f1cf621da171c6a1145e1854171835f06ce1bb431f43678d42185451782e306be163c345831720a218341b38ae3173a39ec9a7945685c726d4171836786ce39eca3342e38d4218541718ae307960d62171c6a10b9a1a2c18c8101213a02542c7831720a2183430a82cf269e0b8c73d8a35154e46dc9bc81e112a6332a4dac6a10d160c642f1838106fe26d43f689a89543) (q (ReplayFast.packedGroup 6 0x177c02180130c261634302859118de336c06e85b3089645f427a9303081612fc8358cd71912118423c93bf035a120c0a480f9199e02c466687830fa212923c1c0330b1a164c3a8872f023608bc11c830304223322395c58d01f205242c8840b08c22f5c39587530ebe046c19881388e57336c2f7c7c9094916ce2ef80b900261834309869f0b1a1a2c2d9849709b64a722d9ccdb19be177c2d980130d261a7c2c6858f20fe335c24185ef063e041c28a8c8909ce2f4c5ea86cf19ca175c5eb46cf8d3e16342c8868b09b64cda2f7c5df18de06ac61545df8172004c01f860d0c2616343028591237604042cf8cdf19b616cc84e85e3277e30ac205846b089a1114672849719ae120c36d8ba68b67336c66f80b90c1a184c026805106ce322424b911519ad167e309858d0c0a16440b1859d0816415423c459d82c601ec0f243cfa6ee01fc09342e18d3e154c349858f002641fc28782e10af90c1624284871a810b862c880130b1a103c1708ba10a9a1c8c5f142e18c0a150c2a28b9f1752155c92f80ae80271a4c30686130c0a004c63c83cf0b3a315c2cf8cb50202177c69d82e119aa4e842bd8527211234dc23984990e2612142d980af262e43d45d0854513c90b862cf8cb5060a167462b85df1a76070c0098c790202184c3028d3708e62ba417045df802631e42cf8cb50202167462b83cf0c2618142bb930319aa11cc64b8305037616cc2f7459f879e177c2cf8cd5031e167462b8d3b0a66184c3068d37093212144fd459f8b3e0f3a2f7cc330b3a315c1e784f51a6e4c5c69a8483244916761e7859d1a76177e2ba8d3e8b3b1674302861308e6012c0098c79146a32d40cc87b68b3b012c0098c79146a32d429986050c2611cc98e931713d5165e22391c48a8f14ec2a38a98879f1a2c34f84d7079e161c302861308e61c8c4f343cf8c0a184c239801318f21a2c9d0923513ce32d40118e7b0de602d42bc8c33262e34ec0cc853313d50d9e349869f009a014428a4305834e069468f8c33291e0f7468642e18b6630ca10ed2e320bd086e2c6858f13d9084e9fe90528407008c91a41ff809628d2009c2031a1a16741098c3301e207fc00986130c0a11cc2cb421383fe06ac009420383fe004c0a9858f0b26080c619819d04263352101c1530b1e164c1018213843a1ebc67e420383fe004c66a92a7033e523c68f41ff822608fc11d8d0d063233aa009cd3702a6004c64b80f9040630cc10981170ea607fc3c183ce842716342c9830306120c1c6758d1f051a084a101c013192e03e469b81530226183430280e303fe045c181830919d60c64612867083ff03e40228d3702a600cc2c785910e9a1d4c3ac90d9085e34142198d350852138409c832506ce33f2009cd3702a6044c01986a10b1e1a2c02686cf0f121e8c3a9884f0e56315c021872d0efe0b84675831b06124ba408b8cb501ee004c0ff8203063e30cc1358d0d137e086c19d83050bbd0c7e2c98591007217ba170cd37109e00cc36781530e56315c021872d220a1e243a9804d022618342c686050b26164401e831905c20c0c08b80f7001a03ec0178cb5011e30cc05282670d8e19c2170c113063234340218153006616342c9831f042633f413382e08e5734dc42787890ea61b3c0268153006616342c9872b1a1a21dc675803d218632d407d811706060c1c18f8c250426347c67e8d3d04ce0a341108c33220a1daa43bc7890ea61cac6868d37109e1b3c026815300660c249748117196a001c00990c30e5a00e43bf8c3304d607fa395c04d02a6044c18c8ceb06124ba408b8cb501ee1cac861484f82a6035407480dd01c6039c6868c571866335410e808d19fa0adc06547899a6e1e0c3c483cf81d203741e78d0d18ae33f4416c247056e42aa3c4c0331a6e1b3c0a9878921b11ede98e8c328f13011c67e858d0f120c7c6758309109d1e2608986a10b1e1a2c828831a8d9f10bc21f84330d9e34e23b5c08901c20292395c07102791bee15d916a8b2f06540d58cb5245230ca1e7cd370b1a164c07480dd01c6343462b8c330c7e481437d8d1f19d6099c96042df81c61cb2110c047046e1cb210dcc7910ee33f4350858f0d16086c18c821919d60c6c18489be843b03d410e8325079d087611083051a7a34fc36d821c844334fc11083051a7a086c11a804705be4abc67586a10b1a163c3458b7f16f217642cb82eb1a6e2ae40fe833b162e1e8c18b90d906c6038c9fc872317090b7e11083050e5634f467581e701ea086c14f823505de099c3b58303120a1a7c2c7868b16fe240c2dc80831a6a111c16f84d722c11dae19d93bd03fd0b7e67586a10d160b7a395cceb0d421a2c0b182df98f20c6c1848b16844308d4023858d0b26481490a8c3306060cec3d18d3f006219ac69b8d0501c6436210dcd3f0436055c0ad8cd5043b15ec69c421b8cd634f416f821d0ed608d4023858d0b261e24896934f240a485468f82671cf630cc18180310e5a1cac86c91050e6a1e8c10d82210676003c2eb80a507022dea3c4c04719d64abc0f39166843b087419291b7192d1dae69f866b1a09177e2eb8d3c843b0c642ef8325192e31e467581e702a64ab411a804705be0ccc69f876b0e56018c39a87e5043a19ac69e85b91a6a1e242238d39098614923c4c58f0b2210a48e284e10a4634e23b5c76b0cd6) (ReplayFast.packedGroup 6 0x339418c8cc9047a00d466d84410f461cbc3e88461088212aa3d1c69f0b1a1a2c024804519ae32243c4c445253a471426d43198c1a18143c483190ce11e266728cdb0c26163430285932376337c36d91cd240a44b46158479199e06bc23589f0860b004c4da844d018718343028788813f004c04f80c3060a004a3c4d3730ce51cae6a884831a8d17ce438833310ad05c60a4921e8187163c23f907f19ae120c66d409f813e030c0b844a58c26181423c41718172004c0b886130c1a02e424b858d00261294226858f0bda02e43068615049e09246878cff059e0a8c4d744a581721834309858d0b1e05c424b84a51a8d17be39e80a482e31834309858f0e55030e04f80b900261834309858d0b1e104c0b88cdb0186125c6a884a593fe1e244fe42e1829217ca061c4130186035c22680b90c1a184c24b8c370602217c978824f04920b8468882a31a01030e20980b9094a17bc061808705c1030e05c84130bde12942c68591089a102c23080c30e8a441405382e1889a18343098615092e30dc42f8301135e0b8497845ef889a4dca252c44d053e467c68082a326e634420b8c4130866027c00981710bde12922d9c69f0b1a1644345840f0b66102a2f7c6130826183405c849700261634302858f0b2227f44ff85ef08f2102c4f2844d08d61e2461d45ef8026184c209860d0172125c21980dd008603c42f789fb0fa61e8c180885f08064bc4117846110ba128c3e8872f0f6e054c63547b7a3761edc65e47d393ca02dc2a08e7b14051ede230840309464bc43e8822f02b61cba3d1c58f13fe16344fe8591266e330c3c4c5d7140117be07886130826183405c849710be004c349869f0f06178c91485ef0d9e14544fc87890af243522f7c0130602217c3068613109d1296309860d0172125c06e858d0b22329c25287831912217c2f18c6f0f46112c8be840b097e118492385ef0ea51e8e637869f0d16136c66f84c313ed129606e8c2b010e11ac05393cb0e810b8612482ce82e3184c209860d0172125c0b8846b08c20b842c68591081601fc03d8a031cf602dc0f28c2a85c315044fd4171882610cc06e84a30f9a44340b892fe83ef03c49bc417181ba128c3e787bd0fa21f843a886130c1a02e424b81710c2618140fb847913c907de0fb80f1060207920fbc0b903ee337c3d98c6f01fe4a5c0ae812709c212fc0ad851e82e3184c2c686050b2246ec225917d081612fc23c854f02e221dc63781530231027e05c80130c1a184c2c6858f094a027c65382e119b603740cd8195199e31bc8dd8cdf087e1e8c230841f092e335c24188e1094633843e6910d25fe4d2c0b5816d03ee2e2c5ee8bdf0b5a4a5c1c6856d015e2f8c30f86ad216d107e06e80b90c1a184c2c7907f106611fc24c84a30a121f340fb841e8f47336c05c860d0c2616342c8840b00f6111405b849719ae39ec48542e1994e0664615409f894a004c17080b9007e184c2c686050b1e16443db907f0f4601b4217844b21c2027c23c80f701fe103c25f890f0af21e244a98cb7197232fc24187d292a706646138c39038e445a487c4bf0c0a184c23c868b0de6243c0cc8c27186a30e40e384e7222d243e65b8cb91217120c2ef47a38c26163430285910f4524160a784e70a190c0601f869f0b1a164403f807d00d201dc0b393770602102a3dbc6130c1a02e424b86130b1a18142c884450f450b8605c80130c1a184c2c782e10e5741fc419856b09310b8625282e1002615dc3954301a8be0c02395c0f10e564f1c9bb472b81e21a7c345937909b50c0634f868b0806136c0b183010249177e2ef8ba90a8a2e822efc5430a9a2f8a170c6130026183405c8497060a177c3db91bb0fa61cac23082e08e571a7c349850f0c26183405c8497120a35046a1872b206a4e32482c8e11a96138c2998bd091c3073c06e92ff0e961f5498547d38d3e1a4c28786130c1a02e424b8cbd196e138c5e885450afa1c8c5ec47b78026177c18280f10f6e059c0f247b78d161a4c34f850f09b61edc63f819519791ede309860d0172125c3db8cb7197231ac2618bca8f6f184c30680b9092e06542998c7b09c62f422efccbf0bbe065464045df997e066c6918d451a9a10cc06e86930d3e0c142c685912376143c6aa872b0e961f542518461081611342ef472b81ba4bec94b929e8bbf03c4306860518ca02da182c58f08fe41fc18285df0af2354a2efc58f08fe41fc24185791a91146634f868b09b5129605c80130c1a184c2c785df094a1cac24c907f060a1a4c3db87830d3e163c009860d0c2602e424c907f0a324dc473d87d30f1221de0b39054909f15ec92d47d38c1a184c05c849917a215145ec47b78026184c2c686050b2243843d1c47908150c161828d4d090635123c4c7d30f12138c2728c988f13350c2748c9c8e5712942ef80b9002618343098ce10932336c06e84850b1e41fc66b8c6f19c206ac6158783191213a49f7858f20fe41ac637869f0d164ddc25f84db0a4e1caa3c1c04d020e0c7a252c5df0026163c252878320fe15ac41947838f061a7c34585790aee136c9bb806d21c20c7c0838ca48f07184c30680b9092e1a4c34f858d0b2204bc3c19377081e45f421784610a2a15e4a498d491aa6037424184a30fa21f846ac814f09ce147c2a58bd88f071a7c345857709b516ce22584da894b))) (q (q (ReplayFast.packedGroup 6 0x86e0d2846b043627c20ffc4e105d616342c981ff00621e8c185c21106220f6461842eba62631d20ffc4e102b2039c302861308f243643f1852503fe039c0ef857f0b0e1c84410847f0ae507fe61a81a508d6086a08fc0130b1a164430280410c2611e42058445089a10bc20784bf0b66027c6a58c371aa235040ac803101be0124121850d09c2139c94b8c9a8083027c009803f0d3e1a842c685930d16010406a80e701ca1d546a58d1100960234902909d016233bc69081a703fe047c26d8c7d063a130c18589ba823f4bcc73d804b007e023484e882d0b1a163c08f929d284e129208fc11f05d507fe2c68591266e1b3c127811f21b5010604f80130d3e16342c7868b0f9a482402085b309b611849bb929d00da07fc1e78d571aa2351c64184c3141a0c7c18084150f06128c66187d10ea23c8218fc4c321ae4b7c07b831f19850f3e0ff858d00261a7c345804109b616cc2c785db079e12942eb8a0f144214f451844a5945a129450643cf879e282a2edc68b24c5129629e8a1e879f44045144371836a12920ffc0130d3e1a2c02084db26ee01ec036858d253a1f3404f803f0e6207fc1b3c18f034231aa0ffc1ff257e1a7c34584db24121a4c2c6858f0f064dbc28a8c751cf60d9c5f6854b180e30244ac85db0bae148a1b3c1ff034231a210ec1a118f907fe0d08c7e808308743e6809f0c1a184c1b881ff24721e0c2f184bf00a20d9c955849708c20f3c0208c6306021cac49f404180a21e0c42192090c2a01043ea87e50956352c6a0933d19350106020858d0f12175c2ee883f00c51e26020858d0b1e25bc42085e100c5185602887831086482430a87d50fca14946a58c5d1a86120c25146158c1a013c02092090c0a19c43c188430b1a164c902948f19ce018c0d3803519d10f3e1b38051009e16342c7886d10d6219468194270602175c40a43718f9a185443b809f02ae004c904860d0d42163430285930d1619c4902831701620a1c011808d279a0f3c23084bf06e221743c448778c2a1f34009809f0c1a1a842c686050b261a2c3389205062e02c41438023279a0f3c23084bf031e0dc230ac7cd043a004c8b0812505d7008c01f860d0c2a163430285930ce20bac0589205251a100c96442eb8046007c30686050ce24a3407982eb0105087600987cd241200fc34f858d0b261644345807f00fa01a403b814726ee102ca2f84bf09b6047c23085ad1d020844017808d043a217466187898f12318a42ed209013e0dc43c48c5b18ba1b6c40a4371997a32e41b88814843b027c0ef8013007e23b442e818f197a32ac10e8c8490bb063c1b847cd802611343e6807d0e011f36009809f03be163c42e87cc90bf10fc25190f90a3d1f3604f8013089a1f34380824f0fc30f7468747cd8f9a004c367809f002611343f08701049e319a3f0c4350092027c0ac858d0b22004c226840b08c24cdc25f858f09561f443f085ed2676147c11784e109ce1cbc94b803519191f3642f87cd1a85217e04f81df0026163c42ed07f28da20ca3e6c0130d9e027c226858d0b22102c42785e3197a352c2308613086612ac3e6910d10ae3174075936b07ba344a42bc1b525fd213e0358700847b1e8c61d8c39185e056411e850c908705640a58c9c8fa701240238cfe8f6f11ac9ad47a3806a00c461747898086027c009858f036a1df40f1829f0ee61de4886920d08fe41fc3c490d9006a33bc97f8cec8f1308bc8558ce68efb06d488793828eab039c962459f8b1e164c3968ce71a3a1fd468444a589061dea18cc033006a31c2180cd571946351a04fc0130632027c180924e86e332f436d8cc2860b0ccc4e6409f8026027c18283190b3e16cc620860d0d3e1634345857b0af2316c62e84db18be453c261929d18b245ec5e5435995c251ba194c0fd222d0c66182809f0026312c18c866b0026027c6258329063211343808ccd047e336c0748c6f02a600cc2c8858d266e12fc226840b009600fc30986050b2609241268ccb1992210c023835919be11e4046802f01ee046c3a9875521b24b948358325238a32221acc51b0d9d0ca62c68591063211342059337009600fc30986050b2646ec66f8cdb08f210fc075808d005e03fc08f81211912436c612814f045e09241278cc91996333401a832503ce03a49264319a39a0ca48dd8cdf19b63394025803f0b1e164c2c8882d19960c640718c2b011a00bc07f8c890db60c945bf857f2362505a18cc319199220b466581e701de0ca48dd8cdf19ca336c220823d006a012c01f85930b220d64615808d005e03fc644814f064a49321accccb008e46ec66f8ce519b61104664823d006a16342c8835921b21f8c1b8840f097e4d221b8c0a109490d668dd815b19bd0ca66728cdb088231bc1ac8c2b01c647340a98319199220b466581e7008e339411e8035007e16342c8872d220a1d3c1948ca726720dc49164329905a332c077804b012a430c644924d06521bec6684371897e1184207435998de054c02585910b2600fc046802f01ee31bc66d8ce50632332411e869f0b1a1a2c3d180e9199a20b466581e725760a7c15d83592186329c0ca8843022e1d3439a92330f12335a1acccd1199220b466581e701ee02340758c6f0d3e1854350868b19120444194948f1f26333c18e83590e9a1df418592c1022e0dc458647a3a63a) (ReplayFast.packedGroup 6 0x15542588845083e14e43f5908b0685164e1cb93aa89bb12cc26e4491839e071c77f43019ca2072c71042938b6623ac1968902830f0c042cf801909a6196c38d8713007600fc26c84f50072005c293871f0af611f42c982bb030e12441ca829327e216cc01c803f127221bc0f08f7e8b2700fc01d84d90cb6134c18087130af61c7c293859f09ea164a2d9c3330672235a2c9c019002e05f42c984908b3f00ec01f80ad0b9a1a8c26e459380e2006409e839506ce4f641b593dc860300ec01f84d909ea196c01c8017003615dc2c984dd0d4615bc2ba847d0b9a117c18092f723820e4a2c9c03b007e13642bb80390d7215d423e830086cb0dac1b24301860200ec01c907489eb00ec01f84d909a642bc2ba91be89a700ec01f86870d2a1372248c01900e2050401d8039122e23cc2488858894b3cd48f38ef68923078409991568687220c43f83690685107e0b7816d1105103e31d8296868f0d1c18f43719af63a940c58e94868f0dc41a38019002e06121a3c3710e420d1c48a88f900e20064863814112862234099927112890d1e207891f1206431c4ab889f068e25dc29e8962868f0b244b889630d620d1a207c07100ea431c2988333007600e447d851d1eca3b6c704819110a50f461998906879f2474164892086e30c7c1e791e10e3a0dc41e7c019002e05fa1b8c3c104be449ca074367920e23bc1988976863f25ec199890c8633249c2ab892a86033e9c43942718b1220143c8827085d700ec01f852709b10b2635b86308587013c025861b0c1e0b5204bc0970c5a025c3a1862905863c8c0238f0505d6025c314906f1e060b246ce8469115e24cc13585991e16199c79442eb8c5e025a164c0970c5e010c9798e2e85873c7c067c44528c5025e0218e2f008e3c143a18ca1193e025c07780cf05860b2406382ea819f010c717809701de01e40238f050e8608ac2e485c70ce1025e0218e2f008e3c143a18ca1193e0c0404b92ed03de08943a180471e0a033c2e38ca1008638bc18080970922091c33840cf8e86011c78283011942010c7178097193e50949764097819e009c0128097013241c4a0384268603010c71780471e0a1d0c6508c9f05860adc16492ed05d718748a0867085c7496491392e8847b420c8e1822484630ebc1d08ae2843b47f4056930c83eb132c26986a4823f02b44dc833913bd030e2bd844f018502365f8823d01ce03543aa863f011a348404f83d11a59027e15d80ca80831e3409a40138c1a181408f867105c6027c0fa81510066004c020917d097e112c8dd858d0b1e4cec2f6806b045e0924118907f0fa60bac3a8872f060210cc10e923119dd0c060fa8013008245f425f809f19da068491842eb85c6027c08f8013008246ec2d984610fa20bac25584330fc10bae04f811f18cd0b8e08f809f047b039c0728d108463027c08f8013008246ec2d9846108fe08c43e884a118cd08c63028013008246ec2d9861308f2027c0fa815122fa12fc01f860d0ea208c424b808d213a03dc175811884631d443028013008246ec2d9861308f2027c0fa815122fa12fc01f860d09ea1264046909d01ee068408c41f5802601048dd809f17de047e00980410c0a46ec2d9861308f20c04a478013047a01048dd85b308c245f425f809f007e1a7c350811f01ce1d5463e8cb900960234790909d0eae04443f381610a9e14cc0fa8d4c823f0c04a478013047a01048dd85b308c2027c0ef811f18fa31ac1188c41036a0b8c3a5910d0faa1dcc0f1805f0946107c2418c7a85c7027c0da8013008246ec2c78857241a511c63d42318b2616349028013008246ec08f8c7118fa0c04a4783190b661184225809f007e1a7c350804b011a20b484e8c730222011c1188157238a31ec21993f2823f0c04a4780f30026010422591bb007e1834309869f0d42047c025808d213a04440b091c5019a12540fac4f90285047e180948f0b2616349028013047a01048be84bf013e0b8c0fa811f063e32142c9858d240a004c02091bb01e600fc2258301291e395c65c86a10d160c6c30686130b1e05848e28083092e093c1238cad196e330c2418b2a863f03ec0da907a823f027c0a88013008245f425f844b188e316c6278c430476471462c80490866047a0fac013008245f425f809f025e07d2171c09f02a2004c020917d097e0134028831f06ce07d607c907b03ea0b8a1b3c013008246ec2d98461013e32646218c8508660dc218fc09f0eaa004c020917d097e316c64d81bb25a10c2e21990d88603027c18080e706390c06009804122fa12fc180823d013e05442c9858d240a46ec958811d0e9e1d442c78d1d0fea0c7418585d524310c761ec8d208617027c95a8013008246ec18c85b308c21104110859f24463142180c09f002601048dd83d918ed08f600980412376027c474823d291e0bac0d38c7685d7068404f423d802601048dd8367013d086e07786fa83ff03bc87e411f831203ec95e40418082027c00986130b1a18142c884790816113408f81ff1aae086c61c41ff813e047c009858d0b221814020861308f2102c222844d085e020420784bf0b6605640ff851f0fc61f2407384ab08d616342c98c3500920c2c11e41ff813e047c009858d0b221814020861308f2102c222844d085e020403f840f097e16cc27081ff252e0c020ffc24303fd)) (q (ReplayFast.packedGroup 6 0x82c03a85cd05e251a4845882f227a134a03ac017007e0a4c105897100ca43ac481401780e20a4c00b859280e723cc199891e80e30d1c149406f9b1606ec6b04065802e0d9a01ec1c103a63bca01dcfd51bce09bc7d740399d4606ac6dd40178592005c4b882c909a5005e391818700e201bc0398075002e212c465803911864a3c4d588c68073061c2a188ca802f005c4b19139274624e429d894a802f1c8c0c3803924a644e434080170672237200bc723030e00e49298681002e0ce442640178e46061c01c92530d024e8c038803b007e01d42a1894507ea005ca3588e50a62254408a851d1da1005e00b833911e100e601c82d90c561c8c03a82c900e600f42f6864b0ce500f600b866f2236193445d40398e4601c4037803b007200fc03980750c5644e49d186f3015a00f46ee8eb7067206ac428403d867223741fa88de802f005c0fe83d100ca0eb4323827503fa1b1478488390f320aac41e8727106a1eac01e8267030e494c16c8017007600e4164825111ce4eac1c6836310d20f3c1ef93e7034a468406c89491af1094601e827500e201bc039807504a20d8c1be93ab10a1094603283ad04ea07f43628f091072162431088070c56094416c883d0e4e1e541ef8273034a114401c803f08f6119442d41fd807a019413a83ad04a2005c2d98f09107220d441e87950f561c9c4bb82c912e223ac9d5838d06c621bc48f93ad0ff100f613a8267030e494c03282d9075a094432380170dc200f41bb833905d61b244bb86e7059218ac4b889750c421ca40fe858f0c9609c448f8fa91f5611441a5861c85d7019413a8339002e3c2441c879521da25dc164897084eb09d49d5829284eb005c13a88b912ee005c175892107160ce447742eb8d8a0d8c0328017230a0bc417985cd11dd09d613a82eb071e0d8c18c80650c8e095481e831f05e646143628902863f019412a8647109a23ac36285f511c90c6648f833911b50bae45b82750672229a13ac36300ca191c1c8838d1156095481e88a880cb061c00dc8bf0666234200cc3b509bd005e18c8623064e061c1b680170b3e00642ca82eb09ba252c46388b1070a1b143239179077623e200cc01706da0c640c38019117a229446681fd030e229445e86ed007200f442483991b9d00661b68017003222d4453831f227a208c81990bb1151006600b83270032137481d8823206642ec480401980e201bc03980752042094432383190dc201c4037807300ea44f440b882b0ffa006405184630b42214200cd13d104640cc85d882b0f2a0c64128862304ea07f446b401786da0c642308187002e0d1c00c8343114900661b6831908c2005c1a386230c8e006445a891d04a20dcc27a401986da0c641a386230d5a0064455836b227d006635687a900320e2442c40198d5a1ea489e8823206642ec479401780ca006400b801b05d616c21b6c03b007a0db405685550716410a2aac36d007e082c18c8623030e15542da88c1123a191c1d686ad22f21b3447945b5807e082c18c8623030e44c426f88cd0bf222fa2aac36327550db618c8623064e0db42aa859f0b6a0dac90545b58c5e16d41b192b704b60dec46d45b5864e167c2aa864706da0c6431191790d8a16ce36689028b3f1ab435784dc8aab0c640c3854111950db60c3913686330c6489c88dd065a23d218cc319030e00f401f836d0f8644e44618931115a0eb4356861f27560d8c1c5920b1225137e12a8a1c86330c641a384df2272244a26fc62506e6094c52084de89eb0ed433c44df830e00e401f88c32262506c33c864511890d0e46688c1117e1ab4a1a4319864e0c6446f832d11f10c6618c913911b90c661c28625030e44e449c88c30686191c293831926d1137646f82eb11cd0db6316862f11590c9e29e854b10cd0b8602282e0830f0c9c27a836d09ba061c29e88fe89bb0ccc27a44d38666240218fc387108d061e19384dd030e0c7c19c9127114d0c7e269818727560e4418f44d3830e449c45c4187830e25dc13384d30672164c47744d3830e134c1a388ee89a7061c19c8976830f134c26f84f50672061a27ac32709bb252c4b1853f10dd061e2c48327030e13744a588eb0d624eac1c68363123e094c4b184af12061b343d644dd89ba0ccc47a44dd89ba02b493144df8592134c89c893089a7137c269854910dd137e26983330a7623fa26ec33311ad134e193894b06db0ccc47c436787a225da193c4d3064e4e8c0568366864f13740c384d3015a1a9c19384df0c4e099c55586ef104641142a0891906da239226ec4d3015a1a3c26f826727460e6426e44ed85a2420c16544dd84be006400b817f06bd134e26e84df2746134c0c384ed12a225a43549187104640cc804889489db4e8c26983270a820f4226ec03b007e137226fd3a3064e137c89385411171137e89388b289a70c9c4b1854310dd0c9e193913912710c9e193913905d624c2193d1390d5616240c386c50686146c29383271046449c9d188ad127a40ec2cf88dc864f249c0c386e120661f5c4958319096213b43818685064e23d220fc04522410d1e17b85cc868700ec01f84d8863f0ccc4544187868e061c18f42eb807a00fc35e86290b69061e175818700e2006444f84f5027a21fc44184d3112a15bc83490c90e3e224445186a909bd0bae0c3888909ea0bac448889508a6) (ReplayFast.packedGroup 6 0x196c167485b8bba125a148c29126b110de21e8437202121660a992bc909700cc01b80311afd205640a884a90a7407c218901690a306f40dd8e6a909b054c0a68e84902b039440a484b902a03a40708dc490930d543524847812a12623c4ce851d4e074c70844a58f12129231ec60b0c7920fe0e48f328f071e0c0d981b91e451dde022883e88b7070c70f43cf9c5a0f3c78c430b8932126c22d842884a3039c0f187770ef21cbc18582508f073d7c0df8eea894f039425344a5894a1e0c71981d31dbd1ff63fe84a6908b3b8c0dc8f0a908706cc0de81bf1ead1ff607487fc908308ec1218fac907f011c0218e22905f039c0f1482b808a20aa416ce611e9e071c78648219ef606cc78645938b2639bc7ca81bb1e391ffe41087fe9057010c71048238ea61cf499c471380961c4a410c821036a06cc70648219d0a071c70847898f061e240e081bd1c3d205640a80df01ce377a40acdbb01c63dda06bc815102e035a3e3c7c71c99205e07180dd1ac5035e6e280d71c99205606f80e701b235b2403c3d51fad153e299854e900b3cfc72981c71e011f1e1e78f8c894f483c2538e5c8f871f1c3e18e0c9007092c18d46078c0e185c23c42d785ae0f5c8a947d782a21f5a3ffce0f1d2206ec74147fd81b639323fdc051088a020a3fcc0fd03964a523fac1bb1dd51fae07c81388fc3011448247d782aa052477e47cd8296056474547c78376070474447c3837a385a3dcc46b02ed1eb601b916c86df1fdc0c9875b02e21d9c1b781788f53119c91f40bf88720f8c05f47a384d63dba210c235048608fc7de42c988420b223cec2b70f33091c11244f585fe13d23cbc3710346200a3cac6d70a291e467238f33038e3bd23c6c193032e35da1b8d12f06e11e267738f35037638e23c1c783039a06dc0e48e208f0712940da81b31c510036151800c89230c0424881b3037238ba180c78309220c023c1ce331dbe075479e43df886612041ef40a5972602923bec77d08d6119c6ff477da03211b4702476b9cc2120c7ef4755975612142408e728b6708ec11f8fae800b10e4002403b8076374c2d9467d938e0ccc4ef4659835e372a1b9c1951d610d062b7865884a70dcc12986250cfa0d023a5c5db212d18d61c786f8861b095c2c686350c390c1e056830c8237053407c830702350006233843901c6128c3e887cf0f7e441400093088e9310cc98d47438c26183424b42d1812a026c1684731806627ba394c5ab26f6481a15cc0ed25b6123c9dd428583d20ae4027844d0b5641bc14285db260d12460da84908e4f38d479881bb1dc51c7e36889d683e307c4114471d8fd229ba38dce9f06123d0238bc43f0a491c4e07780828e171c2c6c381951b651c2e0cc81ab1d3d1c0e4c4855f0ace27ea166c60b0c060b3237dc037006a00c46e846f582a6056c76c46ef9dda06ec71f46dd85f2083a195c2f5065605cc36e46e181a60344012807904491b768e5879c8d9f1a9426b86b187e6004a357cec506123ec2355c37f04a61b72342d06f0d0a4142353c24d06351a162f285ae87d311341f4840c8b7f102420586bd09b5168e07692d482ef038c99c40bfa64e11a42df404181fa071c0bb400d8466168c3a380bf001a003c020467984960c5a337d15125765072320c245280518fe373864b0c5618722e2c5c520a10fc6015802d07e2173409346319b3e38242738e0086eb19043ff909a81830dd4a1d4003801a000c06e91af0181005e00b8a7a8c4f005c8de4615802e2f922ffc01726f917e600b91548beb005c38543ef802e0fba2f4c01712b9178e00b90f08bbb005c85c45db802e428a2e6c0172131172600b905a805f005c0174083802e020a2dac6eb03010b662da854d0a860b6458045b58a9a150c56645b39be209ac7d945b18c9a27122d4c6e9286d168634f86950d361a342ff459fa5961bd22c9d04103a607047804135829a04d22c4c14f09ce120c42f4555890a0754251903526410c2e024830a843b059410e44f58d462d1226fd40b278501ce024807284171a6c10544778dd646721d4c3a908ed002e0a4800a870b03ec1c2411585ee045226ec37f0f2d027e077809e89a71b5438b43ff8c5a0ffa265c0ad235111ee0568c04862f02b418b4097808a025a232c62d28e5118e9bb906288a31b5c93c4417815a1fea08bc6cb0f71006e056925c801703e408b400588d2002c39d80a7000a004400d43fb815a16a21fac28327110c2e073830a87bf07540a480f909d20bac95443d187aa3e1a18cc38106310f3e0e081d31df50eee343868d0a290ed60e081bd1c5d0e46872849b273613221c2c19325850db61cb839906a20c6e056831a86cf13e484f43478bd2421a1a1c26d032e1daa039c43700e507d60b281f504390c9e06c877c863f00fc5188c170a862f1201fc03f0a9a1504510431986f60dfc4cc42f192ca21c42a2897885d71d243e380c10022105a164c3e308620fea155c1e725ae175c10f429383c20ce408e4275829e1432139c6eb05ee49fa138c98f150e152c54c426f8ac2159c546425188721104809420b82ca132c10e41fd896e05fa0c3cec7033a37c208ac0ad07160c5a03ac3dd07a63e52039c03523c501c60a7813680cb0c8c91d403f93e215145de401b806e11a421c916c802f061c00d801700e201ca00bc065052600fc1b5839f002e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b9a4dac1cb03a23bda4d7cf3f1ca607347ca49ab836e06cc78d49a5836a06cc71349a19cda3c6c0dd8f90933f0404017499d81f2445a4cccff909863b124c9cdbd03323cca482c1a51f0d0a0e141890493173cf40e48efe92f7033ca0f883289af1a5426b4659834e1962182c305142d25de36586cd139912b62568a8e92eb053477e4971a8fa4a324b7c9a1146125a630582ce91a3262c55146778c3e19da355c6250d55094e3d5872504a5229645288d092cb0dfc4cf4963849646e24aecf11037639924acc10128891ab6356867692af39440e98efe92a70ccc51c49518c12183c33944978c9e125c8b142a386662dda150c2a305420a946b242a3854635aa4a5c01308da119c61b49499e4606f48024945889e19d24a1c33306722c3a24bcbdb092d0ba6025805109350b9e17382e9010524fe26486708567421415942bf857e3112158c2b1057a187249ec1cf1c9124e65df82a1054a3962499c1d703b238c2183c307126607240e68e30926739040e98eee860f39bc78e81c71eb107b618381ec886f0f7421b42c18bba4fea0f7c2c103dd1bbe22d8e4b09233be40e38f3688b7116c71d81bb1dd1116e0da81b31c550c0624883010dde06fc22d491988aa421247dc91919c632a40e88cd291e323ec4784931a36e41d247dc8fb171d24ae08391ec924f06843e1490f921e07d2002c0e30009248673393dc921f1a3c487449182d21242137c55b04dd247e0a4924491ff03c447f47eb82921faa3e6c1510f99205e07388168e530934394463f8b1e18fa200c4570801082e34a820a8beb0d542fa4275808a09d2155c237055524766da826b1e85246648c81b9038a32ca48ccd2f036e330201ece5b007a38940de8e44922f0f747f04915874a0e7c52b4231875608c23c5c3a10f15232e4d28333133501d603a88cb1fb5244e6c681ab1d0921066b181ab1c210106045804085470a8c6eb442188424a44420482381c6208a487c69d0d4221b247ccecf032a3d6247ac8f511f2152c2a28bcc921b40341e98fe6920f08fc11d8f6a90ff068443f48dd851a415c03c820e8ac32fa42b0855b0aae2f5a2b0cbe10ac230022f3c0cf0bce20ca45dc90711ba22ec92a486590ca37f42338e0290cb11ac23690148413082443243d99fea0f647d148dd91ba063c0d28db291bb3cf40cc8dc881b3039c06c8e74915b243446e88ad03363a42486c8dd115a3a92485c90b1e7a0654757490b831e068474f4907a54a338245dcce3031e330217cd241045a0be418b48a3914622ea482c24b0429240e9c4886e918f119c2358dc107aa37ca43fc1a51b0121de46388771b4206ac7484877833206546bb4315862a21fc7554315834221da10ac3150429230e0ca88c2920336846c681cb1b9123a64748f3f1e02072c7d248e991d206cc0dc8f2a80df069403748ff9ce248d247dc1c3037e38c2457c8af1ef509c6138853f0a8a2a2a3aac75517e62eaa470c397072a0a3418d485390a6238475848538342214a47cc8f5179e14fc5f148f593ee280c29e89fa91e703740748e6091e33c047d281d51ca523be2a6854316e923b61a682d691d703840718fe2830f061c7c3474989021d220d1c1a3033e3622474ceef037e3da2144c28927c1239e23d81808d071a0c7c348e59e1a06f47ed48498e222122470c1a71d8d214e0d68f86886f0f547ed425184a20a7421b885291bf1344a3848dd835a22b40ca8f3291b7264c1998984918b226c10c888086e723141b9818f1d41235e23e8637209211e422b840c91a34fc44ce837f13c107be0f78224919b06240cf8f5491970f547bd48c78342063c0d28d74918b06841b9c3731e7d230e0d581ad1b4d1ff60c881931be1129e25387fc916b3c741908f068feb22d446181b50fe9230e71e81b31c5923060e38f54917f39dc7b081c71e49229e453854d114e150c54c48bd8576311216bc2d722a60f647bd48bb9b8a06bc7c048b991723cfc78081c91f2922e645c8f59037a3bba45cc1b722e522de2468b18916706d473744c79d7a131c7ee488d916622347554845850e4f322a3c5471089201640288b71c8206ec77745478a8e29cc2a3853d14ed22de0da81b31c611c9e39388b7036a06cc71248b79c8a071c77948b59df639340e38f38904320847a748b38342063c74d48b1a81e0e5a457cebd03123d3a456c1a1034e063c74a48aba4c2450c423c17f0bba211a006c14d001918ce23e802708b218ca403d27707ba201a454c19b035e3682439c1a710e5229e53b854514e507c682881f1063522961b4838106fa2afa451c1a7034a37aa01cc039034a06846bc489f8c0a184c2394315862a1aea36ec319134e0ddc4e143158dba0c5244ac34d072d2246374810f02fd22360ca8f38911317fc35d484594e22a1c2a08a8a8c2b185418b400d864a00323cbc165247110de128843705391e3617c831a851321140df81b31e9909e6144827886e31e5c1b8878d28323a42441c37b13c121b60fa830f10d921fe0d58dc490ef06946c1429786220a5a0c2c08f02020612439c1a5031e369a438d1a3016521be438886f035a06bc6bb4871834e06840d28d7a90df36f40d58ea4909b055c426428f888e10aa13ec27d051d21b60b2915a90d70cb45ad486990d20f4c1ee8f9090d33f641ea8f7890cf0ea452b83a314d1219635e922a90bb) (q (ReplayFast.packedGroup 6 0x4c1f9889e811b02343068605018615ec057866c81871a2c9368692815f030c046c08d00260fcc44f80af05ce4aac4a542e78b1a163c49d89370bae24d2057c04b00a21d0c00983f3113e213c6a88c6308ce1cac492408d8d1649b434c858f0b2202345cc8527163902362cb801307e6227c34c860d0c261634302858f011a339466d8cd708ce19b42ba849519c212045d28ba30bae2e9a046c59700260fcc44f86990c1a181404687010b062c7425f85270a5e14b439086710f020b9c93780af1296119c422831c815f184c306849500260fcc682889f0b1a163c0578d51083233ba057c013165e1f443df83f7015e0f8c6a344198b32509c5e140af815e004c1f9858d083235144c191031771106600983e315fe503467885610902175c20c47018b2e183430286990aea19b22cbc01307e6227c34c80370c1a184c3029391089e19cc59587210e0215d4057822f04921f4c66d8ce1199610e42338b2f008e1f443dd872f162e165c24a8cd707c612049aa855717411f4e34c858f00260fcc44f85910fa62e6429389e68fa71a642278701049208bc9c88b2b002600dc59687d318ce2cbc3e881570e5d2c7600983f316392cbe23384aa8d33004c1f9889f0d271a6434989e6965b004c21884391a812cae0468cdb01d2333258ec89f13cd185602792410c292c6e00f8069024d26ce31589b2909f01b44274b1782ae05346444a699c1229a476d478da4821e341124aad8c9a28fa529c75f00e1292e285850308f522d605692688cc3198481c4323864622d24d7d2410f1a45ba4acc62920dd060e0c186748d3b184430c860b12b117362e684da821b1a740869444920b197c3329304838326bc0e081b71c810c8698c88528317241419183211b1e3b840c58ef0920b24141928dd71ee2062c7a249d793ae292c1998a52920b3bdc6c9818b1dcd0e2637589f90cd218721c3c65912090e0e1c1838707122ab258ac841229207040e98912883310cc20c918109512af61528841957a210241fcb15162e20fc77a4b0d9c9e071c77e49f79f920c9478e46678cc2199c9c041a9a51e2c320c6c9f7035206347584b199dca06ec71b4b17837a06dc7724b159efa3c3c0d98f50947f19d451f86729627398c78781c71ea12c46012820c9187230c6bd81991d292c3e33986750c9617b243fc87f1d5206ac6e14b0d8d7241248b8497582b6055c4ba4497a8361154419849696132c246d881a51e752c260c781991b8d2bfe21c93ff095529265248bf495d316b44564ae195c22b8e0d781ad1b112336466819b035a3a82570cdf103563b1a466cf55032a3b1a0d4c8cd03263cfa0d1c1870346372c0d48eb0831b06347504adf9d7a06847bd4939832a38ca34fc1951e6d0416346869b0d2a1a7c2598104854f24e47ed8fbf054e39821a3c34704492b663059124868f0d1c11642278b8e089a568c36906322b1e12d9440957f28a48d54abd834a06846ae4ab98a662532543c62d08b211e22f1cf8b08f2178c1b047d78a22144c36b84268f9b1f343eb4a298d0e1a34289499394522a1c598425984b22d7c2a28b6484b3152c12c48a995ba151456c487390e622a44c94a779e6a0654753494389f644aa435ca77128621aa4f2c1a1031e3a623ebc7d713ca053c7424ab395663e8421d8f96956710fc21c8f988277432409d4aab887e2aaa15ec0f3057a4f4a558d2412102423a555c43b1fdd2a8602280431c4d0c6618c8ab0951b3a1c77281911b210da61bc8368951710fc286413ba2c204ac8fe813a950f0ccc5884a7b96260ccc59a4a7792862cb2538ca9f14df15144a645198a3211bc26c4a29865a0ce45b147b5865a0ce45b5436986d20e0458e43ad875a28a43da943094d306447b24a659b8e06ac7564a578d5245a2524c549177927be4f78eba948b45dc239845920da01ec8294a41948206940c78da494833cc40cc8dba947721dc1a69148947300b4214494d929a2c541998b38851f0a3c879842c946b4e5c8af4a318c5a11e24a6c339129928b6172865128f128a61d690de943b4f7c5d84383965e0e0c5634a0d8a922f02413c82717e91b966fd81ab1d9d1ad637282f30d6a484a505c6c52861280e2a28c0093ff15145b942a385463062321c1951d890aa61d28643055127f6a0d88330721044609081108f2703749c3920c8d433fec78a84e51ff90aa6a09879305511a4e34986a0936302dc829846f0c5a024c239445f805a18a4103861d1362117a358c62b0dce21140588287251e024c4b886b108e527e612f944893ef3b1c7c381891ea927c61c791fa920b24146f843d187a23fb20cece031daa06747d140db9eaa063c7c3400d81b60032062d083018927be0d58de293573ccc0e58ef49317262c4d58f9093db26d479a81d71dbd27963e687d71d59271611a823f1f7d216611f80db10b124564e28ea6873b24541ce49d786720cb4532439d94760e7451c49c7a8ee429a367c033006235ea350c68b0d421a7c3674209819e08243fd49c59c2207347484995948e26524e1c58d0d7a043a4a9c953148926fe4df89bb039238ba0f5c1eb21d10e161c28fe6937f07344dd43859c163b747fe838523ba0d0a307c6090c1e19c24c5c9ab131526ee7368f57038e3c6a118c23110cd24fe316893e90c326ec0db886093773d5c0e08e3e935726ac4218eed038a) (ReplayFast.packedGroup 6 0x204423384390b360fe2262cf7b030a3f8c7a780e725c20ccc54b443791d60664044846b0e6e029a101c4bf0afa4acc78682031fca13842b58fe30b0e10fc21b93a11fbe3d3c07e80710eb61d7c88282eb1cc250fc90d80851bce23ac0cc93248407080c8db8f0c840707b47bd93a11e9e04bc0e5882d1fce15ac101943e886f3f8c21f85091e1a138426284371d791316261899c886f3f8c21f85091e1a140428384e11a36058c1fd8f4f065212fc94d8507015a240a1fdc8e729150b167a784c5086d069e9c785e0830b077c56f818f1e9e069c7ea81a51bce10dc1a6818483db07b40ef8821098a2392148cd1b006208564248de683db07b47f381c3037207147308f4f1fb6041c04a81df11da05f20f6ca931fca22bc27085091fbe46dc75e8033153a10d402487c103da07be261850c83db22bc281850b15fe3d3c8db82c51a3608bc4e282430b6607a47f483fb0d4a170421b835503de24f40f686090b4a0854148944095ff2a4c45785091fbe138438b8fe5086a4b7a457c2c5028913160ef91a705ad0b1654981df0056008c07b80ff020e22bc7a781b5036e39847ed8a9d15fe124c2478fe31fbe01242b581431d7a3f9468d807f00ee032c16382c5138a4be425f846309892bfe0838f4f036a398407f8ebd00462a4c7f280cd00ee3f8c21f814309c24b7a549c36715252a760738fe2952705847f381b919163d3a3e0c14b02a23c3438bd1b71d79178627986a4866b3f8c03e815f02ce058c0a380f11fca3af4261843f11e600cc786831302523ebc3e0874d0ea61d5c2f0875921b21f94230871724520cd4416923a8f83247c08d83031faa415c1468b108bc310fc3a987c9095504a607c81290612521a170c14901f20b8408c822f0ea61d5c2e487fb0f821f947f48fdd07fa17848894a798c5624ea4f4c9e90ab229e2548c3cb0b620b3a0edc55f03b52a1631693c5115a1b04a3c47158cb61c520bdc46b02f52a0e261851e8973121425c4a818cba195c83f4a7d86662a7253dcf23064a3f3a536cee5134a3bd239cc84f0e710a6631a829894af295c26e4a5b909e0512525c3cb06b90cc64f48bb7066251ec5904331969a0cc45da49e9976615144f44831875620c204cd1950132034a35bd3a324c651e435b8465278a19d43259337089a009c2f6807920a5286e9d1862b0dce498c37c94790d6e1b04232471f92ee1c7c50d49fd835e069c9eb49e38ade49944fe498b82c6057c55f46898d121a6c26d494588661dea3f4c7e91d5e38440e78e908fd31fa470d81b51d3d1fa60e181b91c1d0bae06e848305d5175e3f489e30bae2e5a345d31f1fe516264a28aac8617193c18542cb93161624165426f950a1a2c542826f0aae157c53e4a2396ea0ccc60b48438c5e210a509d0e9062d276e2f6866c858317744ed802e844712ec11182c093db0dac00c4099813218722cfc9c1066626da14dcbad06662d2a14cc38f274e18e412d91d90536167c03c824b053126fe7ad8eed09ce3d8a345c26f0d1526d62af855b8ab62a0a4d8c16d02de29b2009c013149519860098660920b004c48246678026199a086c0130219125e00984968d3b004c34e438980260e224a1c013128526ae009915a88bf004c22f4997802626c24b8c01312e1243e009890e8563004c15841ed802607b2473c01311cd09e60098278916f004c45b49918026412a448c01311210a46009829084fb004c13e486d802621b23a5c0130e950a16009828488df004c2374477802611da4c7c013182516a600985a88417004c10541f5802607d210ec01304391b0600986c0931b004c5ed4983802652024a5c013152524f600993e88c4f004c313493b8026433249bc013270124d600994228bef004c2fb44d580261352492c013233111ee009847a821f004c087490380264c3246bc01326c9227e00992ec8a0b004c282486180264742427c01324ad21260099254893f004c24f479b80261e6a055c013015517d600985f4903f004c40f481b8026206a423c01320b913be00984ee9087004c83347e1802651fa30ec0130c391a9600986a48fa72bc454b47b595020ccc52d4781865a2dd23a1c9910abe287a366c6c50d9a274a395c5910b1e265a0ffc1ff00e91a6652f855714c116362c686988e3b05b45118b948e03004c37488488b1f163c4c68557131d0a5e317825705ca0a5c3f64699981e156460d46939522155c54c468b97a2159453f4613a4c2211a306d0bd0b2518165ac927316e1175e0b6871c8b2f04cc76f45918b1e286c2ac8a248b1f157c2b28a148567311400980ef056516362af945c818b02dc9e6807901890a2e009828a884326ac0dc81bf1dc90b2e4c5842113da210c77341f1849207c2062d31d016a02dc1658025018916260e289ec857b0af42c481d1038a07647194589857a218479e81cd1ca10af615e8589127a3cd22c4c1b9038638e215ec8611f210a2e9e6828b057915869ef8a12818710e406141c1873607022aac7b514f50d1e3cc834685d305a44df420984124ca2160c2e905810fc601383f08a5f11ac2974421837226d213bc23f084107ae13b81ea84eb139413a4003800e000a1f8c02107e10a4e0a882928a5f038c2aa441981ba162218ec4350fc10b9e48188ac811b4a3c46b400183560002009c0130119030e23480e3264e02be88384aa8027))) (q (q (ReplayFast.packedGroup 6 0x17942fe433586660cb419a43cf895e1ad21bdcb510a822dca1b7c0ad0bfe1a921acc9cf0a82272219ec365067a0da44f0433d86d20dec1b589b8866b424c59f83350a2e270437986b921c50cd659c89c10a8a1c8c59f43278a2228a4259945b22e90bd63e38851079d0b8632582c98e46286a162c0dd01c638cc90d8da0844f46dc2524215875e2d22109cf9511663d62104cf1303663e12101c38d23fd07e618091b70fd107b68d291f50daa213a0c2c73909fe427a0bdc61f07022eba0bcc4d507d105d60af91b7027a0bec35d4173831e442a0b8c68709ad04be1648118816f08d4192841e815f27ac4ec8173130d029e3818989144a1574502408b861e1a92042c14b2421010622482270b8e28e2000c0011e1a01040428fe502aa1c5a042c04100023c349d2808b252e0212045c04100023c3468d852709fe13cc35280ad208e02160a98ebc808301047bd82c500823dec0f6808b1fca00047868fe30b0605ec27c8de7010a11fc0b08141243600ac98f876a810b01047bd818503da3f8c4178773221a05ec6f380e71a3648340ba404181163f947f185771fce0004786804109fa3f7c2408433009214a402680850a663d3c8db80a71d7a4dd40198e6111e602bc25188290f9e08bc882933f26ba379a042c08b1fca0004786808504ba3d3a053c107009a126c07693990c2502160458fe51fc615dc7f380011e1a010427e8fdf090210cc294852709c20584053856914fe1fc41c887bb26ae0212053c0011e1a022c7f2804109fa3f7c279852909fe149c27085771fce3f8c68d81cf274a398435280ed015a411c75e81950f523f749878de724364e6c95c924881170004786871701161ecc7a780a70002004478640af88c211ac17a40a78a36161a045c1130e9e1dd40538f7b15be2a7404540a780023c340af87570fca3f8c21f932f1505022e0f681e2810b4cac2048fdc808300048fa8f0c8023041c8d2400181163f8c68d800111e623ac10a4001800205c47f2857d00823af40088fe3087e3d3c04284bf0406029c0578de7033202060448080815f12fc0b180f1025a084c3408358814f118423588ff1bcd021621f814f1e9e03f40978d1b222e20b4042846b0429021621f851f0fbe441442f847f243650fc6f38085243900467f1843f1e9e00446f388eb033202242358081815e029a008c4e71fbe13840b18f4f025e03c49a38e6111e620b4040846108ce02dc0088fdc8103139c7ef84e1087e053c0b180450f2611fc8bb8fdd098202042e48fe9048600dc21f8a3482ef009c1f5887081030204117842507c21eb20b8c0411d7a058c0008f4f01fa3f8c2bb8fe7039614cc21b90551bcd01060008f4f1fc601042618fe50aee3f9c0e581711fbe120427485690ec61fda0b8c0011e9e01042618fe50aee3f9c0e5853302ce044c26384bf032a4ca494e846120924a6427087f702e21d6c18187670f7a05e42a8833d06de0e547ea404180023d3c0ca814901fa3f8c08c874d0ea6443439e80411fca15f421f90d709c2139c7ef81f91fba119c0bb8de701e24d1c479833505c107e696791771cc223cc23f92fa808305240008f4f01fa065408c87570fce1d343b28fe302ce15dc7f381cb0a6647bc2a7843700821384274846108ce379c7308fdf23d23f7407880118ff6179c10440019fc600440fc8e6100020c9c75e400187be07e4730801100023f747f193a1247a13347f2857d03ee379c23584191fbe45dc28383fa87bf3f8c0fc88f31cc200440008fdd008a11fc1ef8ebd274248f426691c71fca0fec98c814f087e379c018846b083220a47ef88330b9627121efcfe303f239840088327829203e41fc41f980223f8c68d80ed10924dd46f3847f26f223ac75e814901f207e47ef8433052311ac0d584a3282a04620fcc0ed26f23af407c81491a3621246f39375052200440008fdd008a123c2458fe703f20c9c4758fe30afa471c0d58167002e046411785e70ea643642208fe8864f379c8e381ab13c61caa0fcc0011fba111423a9328802300047ee8d1b097e4e8475e84c31fca15dc225801110924a049ba865d2492115423a8390802312fc9d08ebd09863f942bb8fe700023f747f18e6111e60f7c7ef932908c200047ee84bf27423af42618fe5089615dc1f2801109c24d7c98f4011897e4e8475e84c31fca15dc7f38e6103aa3f8c24287f70ebe1f24250400187e607e426381f91d7a03e40a48fe31a36131400888490002379a008cfe303f23af40a480f9098a0c9c21c8037008a23cc25188290fa21f3c11787510f7e247c1fe83f7060607ec0088faf1f1212d2262c47f26ea39841fcc3f9096b379c19a905487f306ac917935c83f33f8c19383f3008a058c9d08101291612fc05683f91fce15dc9b38fe522ea4c6493084b5029e47ac6f38e6111e610647ef81f908fe167421241f9887200dc25188290fa21f3c11787bf220a0ff4054859503f2099c1078fae87f34e8425f8fe3064e10e49d48e6111e607542429314864f118423482f5a662379a045c5871ef60b147bd81ed029606147f185830aa6346c0b4817b098a379c29b8535011605d64248e608117039c88592e10da2138407e81ed029620bc3ba87870ee61d94886851b1a32345c42b808b064e4bec7ef84eb02ea192412a847f088e45dc21287db0fb20bd47ee83e10c02) (ReplayFast.packedGroup 6 0x56c024843500ae43643a991b70f663b1a02bc1591eaa022408e91b703d2015c7fb41598022001208ed1b7119902fe0088f5480af3fc4a1480be800b0a147f9811d1f0e143c0d18157036a3fec17d8293091e4b3c90d92971fe250a47fb8df102b2015c0024293836a3fec17d8f87023a143c0d18313252e05620dacf8702ae0a147f9811d0a1e068c9818f55036a078c3b9910d052639a4906847f16d10a4e22392db00564b9a0dad3031eaa111c08e8f87036a4b9c24b8e68850b0d9c08e92971ff610d47c380490a1e068c0ac41e984760a120accffb1d8e130c7c3803307ba3f540ac81e921b20a7487f8753052507a611a823b1f8a3ecc0f4907d07a10a161428fb2823b46dc27c85091fe63e1c28781a31d8e3fec21a8f8702b2138408e41a3a36e063449581a285f710fc7fb42859a5208d411f82431f8a3f547ff828500560bea295c04906264b3c7f94517831e48e47aa450f81ce3fda17dd301246e0a1417d81210d7513c62d286c689d7171408742df82aa00cc21f82de89d3208c91644d788c21ca2126c24d0b564dec91b43e989660fa2263c6d70a610cde26893a0823b00cc2618a8321ae1f7c3f180070e9e436419b811c898b02b40c244b59d9a3a7c0e48e8c89471f0c753449f9d7e06840d68f7c892f00ac96d44778d2e0c3c4d54475937611ce23981cf039638a2239ce3903aa3b9a1b7c36f09b90b0637480ad05824f5222cc47b078d050e0a1880481e7211431b80b108b2009c079828723221984358847321221032184c4c30356491a007c04504760c24398800b0e7e1d4c00785ee88af150450a445588aa14fca32445596660ce45fe44518ad60b34939444f94b6427c8db84ce8813009c543840a880b26f419c8a2088030cd44e983fd866a0ce44db43fb95120ce452743f9a7c64f021f7c45508ed0f7e2ac89be871b4a5c84f81450286168426d84d9005601fc8d6436fa11a460a1a3ca3b108207648a6413b8b5a04ea0fcc8bb1216044c0fc42f98792474a178ce9714ed0b0e32682c2859b15ac075c42301d50b0e9ea80ad0dd218bc160c9371121093e036849e803b00741b7424b803a0b02103c01d10b507ce00e85cc83e3007499f417d803a189a0bdc01d25e102ce00e85f4815700741f7409b803a17a2041c01d0bb901b600e85da805f0074017406b803a020a034c72100cf019c1c5864d0c5a1ba4339866d049e01a407a82ef13f20f048f0892521de4dd49bc81f105a901a617b80ad0dd2161c03484ef219d01a62c38067071649f417b801d0c9a18b4336844f0ce6093c37486c100d243bc2f685e308fa16ac91e836c80d31934316866d089e19cc37483c127c614c42c1847d0e2202aa033c01d05ee02b4316864d0dd201a403386d50b5217e425d87e080d31934a3c406785ee4594326862d00ce490c9ea835f068e284c30d83df062e092c1779285267619b2033c067015a18b432686e9126e01a4369889080d30074374864d0c5a0d5c30e8457126e0bdc8b282f900d207cc3a58101111101a600e862d0d760c5c080824b005e0bbc103807b13b5019e326880923be447434a90ef0dd2026c8c9928d25160bdc3168497003a284c202842b0d7610044cf40518dda2614533854514c1013e43b886f069a2c52026c3bb0ae500866ce81c71add007e0e98eec803b0fec00e801f02fe0082025c1bf1c910086027802112220ccc4be40218096013425184a507360c042a9804f00a229ac2b980210dda17cc034806700d601b42a5854505e2251c8ed9109106a256c392817a80a300842f9854d0a8a24ba027c04f0ca617cc028801f003a15b42b7872102fe05f4059889b1126222c4438899082a05bc7ae40b3816605f42f9872100421bb40348067096a07941cb942c8167194c027856d0ade02ca0bec04f0ade15b43298021058602cc2f98545113102ce03385f300d2079400e801f02fe01341fc81e101661144166817d02da165c47b417d803a17cc00f817f01660fe402582cd082a05b446784091c65013e329802100a2012c026946b0e42126c86283fb02fa0b0c1c6834d11e217cc028804f1102226c449888b10f6105410c83811f810e36028804f0096013418083fd098e220444d847510f505f61fd804b003e0074026817d0602128a059c04f009601342624021804225e419989088043007c059801d02fa019c03481e50dce17cc010806d0e464e8c8248b1b081a21dc54292aa8407193430e40b381660e3405689b3003e00740bf82028167450c0598069003e17cc092806703ca00744f8905310ed02ce2d88067003a1c8c50d80b3228601a400f85f3024a019c0f2887687fb012c02683fc899b3c9c0e38e78898f012c0268301111513167788e43038e3cba25ac25705ca194482642c387820b0a257c3251f89128e4508333110111d610c9134859b257c20a8940816f053405b42c385860b3449a445191fa232410c8954888b401c2419002886f120c0dd8f16881302f446241398eb21cd4278813887fb0c0444943fb80d2019c0f243f980a2012c02686ee87d7191435543e9899e46ac26c850f0d7a033a13dc5670aba306a075c6d70caa42cc8e794090492113ca2890e50a56020c13d849b092a2fdc06380eb01da03bc30b845128a6254434683e9135e21b430a43e98796151c4348807118e28742af894c87bf)) (q (ReplayFast.packedGroup 6 0x4dc41fa84610c7609fc000880f20ca08fc8bb90ff1fe250e43d683e1273d003601b8ec7000a3c540a480bf007639a402084e1001e1a8406d81291f663fec2738ff30066011469488cd15c203c4998937107ea18ec13f8001101e419411f800d22ee43fc7e28177278a1e6ca1c40bf80c2003c7fd80051e2a00dc7638149006601140f7800f1ff6001478a80371d8e05240f48ff12852147c3ee87df0eb21d3c3f5832f2495018600782fb1ff501060078ffb006e3b1c02084c3001e3fec0028f15006e3b1c07c82fb21ad01060078ffb000a3c5401b8ec701f2011401d804125f23fda020c0051e2a00dc76380f9029200ec08c87570fca003c7fd84e71fe61a842708d2900c21494a1c823f046a11247ea8fc50912010415786608077003c7fd803709863b1a007c0051e2a00dc7638149001e3e1c287803b017e039c0f187730eea1d643a7923b065e002a05fc00f006e214c01d800f1f0e143c0028f15006e3b1c0a48033008a0a747fb803b001e3e1c28780051e2a00dc7638149086611047f98fff01ce078c3b987590fee48ec27080be81cf003c06dc03710a500ee0078f87000a3c5434181b3037a3d547f6821b07ba0002007c0051e2a00dc76381490066011469481670aee3fdc7fe80db2842072c0eb80ed1eaa3fb4940884926ea086c1638df115c211fc0008fc501c611ac1198829086611047f98fff17023ecc01d800e81b7236c0b3803720aa2b82038c849030d016e21982ea806f3fdc02d80711eaa036c06a803701ea00040768e6901e237c401880e71ff610fc096847f00f6120c7f98425005a001478a81c700f204bc96692fd053e08947e2412f806e036c0788df100e23d540a08744825b001478a81c701fa4bec3a3875d272e4bac12082331fe63ffc8398fc481cf00dc06d80f11be203b473480711eaa001478a80e709723ff2073c577006d020623580e3010101c603880dba6f200da038c03700e24e84a4580ad00b601ec06a80f501da03c40008e691be200c42358577097e001478a80451ff6053c21f84191fe643cc214842508fe036c41440718afa00dc98c8df11ffa4e840028f1509a23fc421c852f275239a202dc03700b601c4073948b050a4e82073cf5500b63fc40388ffb0876001478a814f09c2130428f812f0fbe05046f840718a4e34a410e803727423d5402d8ff109c2001478a84f709f63ff47f981cb07c63fdc3a484810f761fc42b4405b89c200dc0028f1500e2134419b8f5501fa15dc7fb8ffd0396039c27d8ff3090215a43f887f30f761d743e49355026e0f8402d93f508c24c2a073c0711a52134410e40718afa001478a8ffb029e138402280e71be200c40388ff701c607a45454071806e12fc9d08f5501ce37c401880051e2a3fec0a7804500e2071c0e48e691fda0bec2b5812d1fee47cc45e873b01c60b1c00081b50e5d01c60028f15006e12fc9d08f5501fa039c6f88ffb09c201c43ad8141a20a04b60448ff708d6038c90e40e79ff600dc17d80e7025e12fc09686f704e2236a097c0e709c2001478a8329222e3d5407b91ec81cf001478a8d29109239a498c88c081b709041198fff0b8e3f1201bc037097e3e1c28780db1be2161c2688ff10efa3fdc21c931101cd036e7c3850f006e12fc0028f1502963fdc2c384d10a4e3fc421c846726323d5406d81b30ef604bc23f83e107c61a2a097c43907ee1e1c073c7cf095500de2c38f8702ca145c0b28f87006e3fc43cb8f550896143c0028f15268205ca01bc5831a5204bc7fb8467087200dc1f98f870a1e05940028f150296011469481270f2e087401580291eaa4ccc07381b31ffe09447f9877b048208dc2418150825f13dc10e40e7888e131c5cc40bf800a3c5483984ae800b068c09780e7017e3e1c0b0825d000a4a5c0a08ec701ee143c83d41519cd23f543ce8fc4825f05447fd84bf07da02fc7c3850f02a23fec002825d025e3fcc7fb84330526078c3bc87c90951001607380bf1f0e00147fe81b925ea3d5212ec0e7017e4bd406d4151817e0014a2640e789c204bc05f8f87000a3fdc2c280e709fa149c7f9804908660d9c763803302a20974414806308c21f2c1e8425d817e3e1c1b38ec702a200142c284fd1fe614a429381611fee13847fe822f04ba0fa4a158713047e000212ec005017e161412e80da87d310cc09780bf1f0e20bc3bd877308c21f141e8d35726463fc41f093f486cf001405f85850a4e13fc694821c852702fc0ab8f86825f02fc23f80051ffa3fdc2c28481025d068e00280bf0b0104763fe8f54817f02fc0b4811d000a47d47fe81a31ff60a0c8db8ec6850b02b48ba42838a66044c26187b3104e1d5c1f487e708c2153a0dac2331f89068e84f84f309fe34a48d2802b004600740028ffd020e2ae47aa412f96d23fca002c367000a04bc0accdf101c63fda097c0051a52212402bce6901ba3fda002cffb00ae37c48db8ec7098605647aa8ec701f6056c08e80051fe6012421a92bd047e08ec0f48fd51f663fc41418595025d00160ac8f5501f60014078815b023a057c9a382fb06264af411782430b923ffa02bcffb02b6056408e8f55000a057c02b8ff30a120bec9b0929701ee3b1c7fb81a309d211a47f8852b03d24af20d1c0311ff6056c25f94290a564b3c0f493291cd21cb4230938480af05647aa80311ff6) (ReplayFast.packedGroup 6 0x36220b0cd85032a236a0a3c1610396051c70285791c05051e0a3816702c605840e481cb01fa071c022816900fa15e41218d86828f059c7048163028e130c6c4414782c2072c0e381631ae236243d987570fca382c0af8167028e01fc21f851f09c20ae431842438e16381c6b78df9098609d46f1823f01d24be20b0c15f02c6059c03e8d731b3605dc3d984c30eae1f943f38d9f048615e46ce81d10a9e364c14182751b32118421f846702c23654271897b1b2d090e6af8579048509d688c9203057618bc4a54243838e073c6ce41ab8a921e4a0bbc1951ae5000e0a9800327924d4c9e089510cea2b6431f90490bd9054e046800327924d4c0bd93c1029a00045708a2f076105360a68199032a36220a6cea1035636d2046c9d72792000c8b084bf024a00ac2d6948b03ca03b406a935302f64f040468313000222fc7778e411b6a053411f81d500623da42bb8f6508d610fc18e8a8b10524d347ae408d811a071c0cc8d70811b16b40cc8d9e80cb054c239400383ca03b42bc80650006522c2d683ed011a11d40a9c1d703b2074470f408d83ca15e4076808d0af6019400185ad22c20fa481293c926a605ec9f593a3114d000e032808d03ca03b49e4935302f6000c0a98d831ada06540d68daf07a2466c1f08df482a706bc0cc81ab1d823a6c70c919b07c23b22001c0650af602340f280ed01aa4f249a9817b278205dc00181af033206ac23581531d3a3b0c75c919b07a63b2a0a9c031090a010c0ad843f271a20a43e7823f046a08ec8828eb51d6602a41339290800701949e093c926a605ec0f280d501da02340bb8485008615ec0a98d791b0a08fc0ad80031aea073c906824327a1000e6c2815b1af208fc24280432142000c27081a91096090c0ec8d7d23361b3c56885a707c5090e44e833910f906a621f88290a922a2a001c43f090a010c8ea8d7303aa1394001888f2221054e0ca803300ca4f049e4935302f6079406a80ed011a05dc24280430af6054c1218da51b6208fc261843f0a1a09d441484e109c6362c23081a91b5a49ec1f2810b0b7d090e0d693c127924d4c0bd808d0af6090c261829a848706b49e093c926a605ec0f280ed011a01940bb857b05f6090c11f8235047637646ea8de51b9a466c9808ddb09b207641fd42fb82a606b4019806527824f249a9817b03ca0354076808d02ee1214021857b06ce475417d843f21ed0bee2bd82fb1b350d9e02184e115160a6e6f68de123360f4c6fb417782ee35746b38195035a35846b4919b07a635aa0bbc1af033206ac70a8e0f1c26466c1e98e1680cb15e42bd808d03ca03b406a93c926a605ec9e08177053601946b781ab1c350a6e76a81ab1c05019602189ef047e1bd4385829b1b0e381c01981ad098610fc9ce83670a1a1d648cd84e126da47546ce81d300c90a6e4f7870b035e0d9c8cd83b282ef15e42bd81e501da03549e4935302f64f04a4585ad024a458425f83f302ee35bc0cc8e3e82ef00ac14d8d9d02ee36ca14dc097006206647a68f63047e056c21f850d09c20a6a1f9cf5f0332380a14dc097006206642358f631dda10640ad843f05350fb62bc857b011a079407693c926a605ec9e085ad024a4584081802b00520fa424d83ed085228a48ba83c7079608a412f8a81059d0fb62bc93530caa126430d83c727460d7c1cc941f0422510a1f4c32704dd0f8e206903108150f860ec89d687bf2a7c2a58992811b1c8404642fb83aa275a14dc82926a23d6a0bbc1c713ad02369e4935302f60f7c2bb8a71011a05dc8248187138e0a6c17d93c926a605ec1ef8a71011a15dc0bb9049138e10440c3829b03020a6415843dfa7924d4c9e0918915590f466f581ab1d810ece1e9936c87630f4c37243679d8a06ac6f743378c0625a2197c1e502ce15f2175c2eb13d22f02195c9fd1241080e3748202865316343498aa68647132c0c042b185620c8a0d1c8b5212a068c83a43239db606ac0ca8e0926e23d9217dca69098636240cc8ea085d70cc42b2855714e50b4e0b683de855f036c15742b189863b4a157cb8916ba2bd456e429d888a39ba149c0e901c23812142ca09180109fe461932d115909768f5809524c204040f942518c421ab2124c39700d20e62120c723209108de258832a83df1c84a3c41ed83da50145f041ed8dfe476c1d78a7e83d3174c9cf85ce81e70b2481b939501e506d645a899280df063c03741a99b56119c6d741a385a64a4a0c3c5430a924e8c4134177916a04948b0802b096e06a20b9c669056100e60ac8abd007104a60a6812882c305545414159947621ba0a8c66912e1039e24980e6806f1a3401b41418d1e11da09bc6e903d904be0b3898a810b06cc04240eba39e42cc124842301d6195424e82c7044a1b5c630807725b104b60aa81932801047634485188233010c42c40e781de22da06dc32313ed02fe05f83bd07622c7a05fca4d07662952038d191132d0186314898d283d003e38e800e80af03fc9c7890e80830adc622403b82ca237a01bc6950966240a007c9b11531003607692a0800b001402b8d2910920564002c00f1ff600dc0028f151a52010405f86a109ce3fcc030800d00e200dc76393470b460472006c041017e138400780050d42036c7348ffb1e2a139c7f9803b006e3b1c0a48033008a34a40948fb3001a071c7aa8ae12662)))) (q (q (q (ReplayFast.packedGroup 6 0x3902046d095029a058c9e080010526088c27080b900860c1c45f8241006206bc0cc80051dde050404680ad0622211c1e385b3022a24747ae8157090604c40d48f648483367c0e38db4816f486c1898307100a15dc45f82411eca3bbc720843f01ba07dc05b424381e6152c29f8966816f056c07888cd1d4200cc26180f90a1a04a405b823f1e863d24000828d279d09060ca81f71d1e071c70e4223998e066461f4153848615b40a941f581e615b42b585530a8a229c1388a97153629fc88486c50d52191433b8a9482a703cc0af93c926a6054c0bd8013030e46dc1e386e4822f03cc468405182ae045c028836f13fe274a08bc157022e12cc29381f50a8a154c1bf862514c2159c302913b0d522dca0fac9cf0abe236a08bc11703461a6208bc11714be0dbc5b5411783ea191c3228223022e274c1b788da822f15143168a6106de045c56d8b4707de2d6a111c37b06de09041ac41f58d960dfc312936904a207d4111837a8483153452c4223a182432c2ea89d30a8a2d641ba947516e1055e07981571575088622890b3084615ac111421b8e4200120bbc0f302ed085607983c90e3a060417c85791ead058632787210ade42a40b041b59ec63b640c88e0683573cb40cc8db6834f3684799826b06223cb20cfc3c705e1061e1d4886707420852059c0ad232602cc9ea40f38e4622d420080f30c9a0b24a3d81870356079a08fd11f266a126a079d3a3043651ec0cf8723044241dc37c8363036a14fc2cf828301e618d408f83a305c242a40d389ac81e751ec110824101e50a0ea3d819f036a14fc1fe41b5a7461c8c0da4221a7461c8c0da819f0a7651ec0cf853f0b3e0cb44e4421b833e51ec9d18454833f1c8c45a821b0506088412087232746209c0798285033e0012142ca0d144903ce9d187230dce03ca141c247155e0de44d1424786fa0ddc2cf419f8d8a0ce41c983630c561c8c4de8aaf14a207841d68ad30ca20b240cf86728443086c12087230dce28849d18a4901e71be435b80f308c9087e137890c84371c8c31c90890532090410d86f908ca28b4164828707924f1433a844d161e4d4c03a421b8e461a04202818703cf2c8c19c8bbc83770edc4e741a79456277c507858b0d920f3a0d1c5650abe0a120cfc38f033e4d4c9e480f507f2026c9bc862b14f242241f382b10369067e1c793cd034506760ce827b17c626d45f5419d9532156c553418987960d744ca86110c3612620bcd15d1c920d34723404d8afe013426d4177914a0a0a0aec70b0af221da0abc99b0a8a2ada09ac17711b5007e1748475003e38fa086c7af05a9037e54f8a6f0801036621f9396810b1944338938b12b20cda02bc0850606015c76a8fa3122e0f540c4900501b23c8c0dd91f114f60ad4123878c81b302b46a78184810b015c7d189170312100202bcfa31a9e05941ec89170282243c34380d900ae0cd404240d981fe057202bcfa301b20f641888fb9122e40ac6a7890f07aa4014384866b2052037c7e78a7b00ad037e15a83ca811702b404540d986063e8c1ec8917065a02169438f5f02ca16b48b081251e46134401180850162063c3ad8e0310ca441406f92ee80af3e8c48b81bb1e46015c76a818923e1015e01a8fa307aa401448b83d9046a055c02b819d04361e5c91e810d1c06036425f817880af3e8c0ab8f5f033e0cec1ec86db204e015c791878301fa04d43b0878f0f0a0aaa02bcd4f00ad067e0f3879f0f421e9c3ac87350efe1f94042821f25ae0aac79185b70b7216542ec8599203a4054419929d09c213f425f8521204d05e61109311202905760d39296821b353c080810d028248e40cf9027088610ec21a9029202a407426a85c3059a41fa086c15d02ca409c21d8435202a40740bc86970d460d4428991771066409432a810c82f305948138435203a10ec80a8443205205746a783e502020b349cf907f0b86512c2f28178859b193c455419f9a9e10bc91e890f202a10f42189029203a13ec2e1830b085506767d1948f122d062676a8fa3033e06740c48ff5291e3d7a0ddc7831e4625240dd821b1ce90ae693086c684271cec97741bf837e362a102c6af067e1c6a0fac1f503d62dea0facb6f27462d8429f89d083d727442a28b6e829315ac21182cd28661444928857e813b197c332861c81071bac04a809d0b620f2c0b982ce802f005c16b406b8292084a00bc1eb0996161c0b282f70cf202b4375858309de00ec00b80250cce1e5c2d7852d057201aa00bc4cb0b0e0bdc37580ad0b0613bc0f5801724fa0c5c102803b251a0e1c23e80050efa25944f9401785ee07d483c86eb015a13bc080802f002e02ac04187010ae5005e17b867903ea1bac05684ef0076059433085af0572005c1f842b985da284a0fac101244107ae2c384cb05ee1bac1ad835f03ea0c5c0f592670b0613dc38886d8855b083c18b429b960e308c5678c1f17ce0ab45c2417d8dd605f4132802e848b091418b4283872e0012109c04500661aca0e0c1c10425090e8db837283574e8c391853f036905de2a28aa282c30f0c38c4147828e058c0b38161028e05a40af816302ce01dc46d8177032a066c4618d83087e06ac6ae82430e1614cc3fc85490a9615f45398a9912321bc423c41ab82c606546c1843f02be05dc0b4814705061c2c24281ab0ff10a0e0b182438af2) (ReplayFast.packedGroup 6 0x206a016c3bb0f2a0f1c4a6825f27aa194440d815100f601e403b82cf024e08a48ba802d004a117c237840a81bf03cc0ca85030a1646dc48a845901bd035e37586910d36207428a811d024632a406b816b02da2e2a091c18f034246dc636411d9976063c66e40bb81e6013404685790aea15ac2a9815d161202ec40e86070bbe045406b8cdc822b063c0c540d799b2120c62640bb81e621cc8db87f500de07b404781c71b4211ac05488f513ce04ac241847d015a0c3c46b8214815303cc0a7843f09c212fc259851f0fbe106488282150152141c133809d81160e62047cedf03323632026c0f3001e02342bc85750ad613842da92610176177c47a8461097e027402691b72632040426491eb12ea093c06b8383011e217c0838f83034a37b2083c0f30731023e17a91a711450136079856b11ea12cc25f85df08c2060412f808d0af215d42b684e109b2023c083804d0f9a2a0408e83150246217c06a90fd102d023e0bf808f150d027605691ab0242060417b85b5015a211c328825f24c205fc9d991eb00720b4404e82cf234e49ac1228228817702342bc8141017615142a588270a9a003c0c0808d022a09cc0a9c0f314e1045625990a10b6a15e42ba856d0ad6154c0a9804d263204040bf93b3150e17dc08a8bc106de2b020a9d07f084e01fc9b340bb817603cc51141418a1224ac08391b710fe0c548f5848303b502ee0798543001e02342bc85750ada15ac0a092171792003c0c09261011a15e42ba856d01760e9c0ef414181e614fc322814117f60ccc12c41418aa603cc2a1818104be428493085b502d21c140f083af10761dbc0ee80b901760c7c9bf83391276027459386690836021417b91a7062d02ee12f8651131e01b4080811d02b1003e079808d0af215d42b6856b001e054c0a08169030249848ae81f516022c2c29f854315ee2b9c88483cb01e62c1457b84b311aa234c2a984e103c20ebc0d78f8f1c9201748a2814f01761434283822f08f6084456a81fb1ed907d62b5800f02a615b42a2854b0a9a2c0c4138ae522122bf41c094952315054e0798aed0a8a2bba0a0c56d02820f2c0a9418b834a30a20a9c0f3001e02342bc856b0aa6054c90d815d236e22a4370818a82a7089c0a94141811a15e405c81f50282129210ac0b908b612420fac08d0af214248db80b9111a120c4f2869f2295076e8db81da83db38cc0cc8d62801f050400741e781e618cc4f341418ada0f2a007c08d0af2003c0a081e707560bc20f3c08d0af206040f3948f075605620f3c08d0af215b424f83b9077e077e0798aa4828315ac0078c45011a15e48db84a50b6a49848508101005e00e63318669126d003e04685790ad6154c0078039030246dc1788e9302ba0a9490d8152807305048db803912560bc474982a502a7077c0d08938818332cc0c78cd2801f02342bc85750ad6154c27081ed23920efc41a87ab0e4a003c2a2854b0a9a030441381e72212054c1c0913d1721054e2a58545104e1bac0a084a502a6056423e8101080610240bf41e7925a24a40f341538a961514413808f263205fc24f91ab099e270c1b180ad227a054a007c56b011a15e40f683bf03ea15d42b6855309c2003c0a084a5094e0bd410a9319094600cc0d0882b1f1e130c0f34215894a4ee40ac946102021afc0bf8975042a01f41128777054208fc01881a508d6017472480bd10510856079835102021bac830936323260c4411682d91caa0a84543826b15850506375921b01a245748ca887310ee01dc0a08360801f03cc0c08215001e12940d2921b1b5107d67a5803c83db03cc04685790aea15b427084df03da25fc4c081e683db03cc2b684df011a15e42ba84e10a8a25b44b581e783c20eac7ba8ef71f1a3e3c16d82dd029e2a2a0efce11031e383a0edc92b108106be22981db0eda1dc4852883d0a7219fc371412394ca06840d28d84822b03cc518831e811b15b42b5808d022a048c098857703be06bc49591b715c106be0ef8131000a4dd40c085430a7e06bc0d681e715c635c46cf8e051c124e84a458163083212cc139936720fe38020f3c4e126323b6c76b8e1d02b610fc06e90fb0a3d077e079813126ea49840c091a706a6077ca47937112564d4c276823d03cd077e0988011234e49840c085450a7e077c37281ed01e62a7a0f6c0f3015a46ac1d78bfe83bf03cc1a9835126ea077c2da81692742522c0b1827310c24f04361935309da08a41574131826200148d381ed126241d49d4859283db486c495859282630d8c0984123824607b40798781167507b6079856b02462f8c2b68c1b022a02340c085b502d2154c05682f7108e0ebc0f0918b10761dbc0ee80b903da00148d3829c83db03cc08a856b02462f8c046855303c205a42b68c1b075e462c41d876f03ba02f4580837d21522b32098c3210cb1048e08a808d0302152c4138527096604c4056801304e6097426d80f3020248842a58827024649841c08005234e164c9a993c1045213b40f3c2a701b622a2098c3810aa615ac2a58827026207b441a87250a9a44f40a9910903cd054e59b8339182104c62b68b3d0ada0cb44a7411581e602da046c0f3011a02de05b8a9903ea03cc1c08a98816f03cc2a288d0811b054c2b6856b09c202dc84a8577011a045484a814d02c606649278d70822b42540a68163249e)) (q (ReplayFast.packedGroup 6 0x1b4c9a993c9016e47d451f827507f20c2c9ea842b0802275c169894c816f026c51f4075823a1c8434b8075097a03149dc80b6818b4dd40ff40b784be196c369810d211d01d636a87210d2e04740628075020a02dc46d41058c1a070205bc697023a031439080b702a601a40c5407580ea0fe48c980db82a6100203ac6d50e4201d48fa8697023a03143698105054e036a082d3b90459036e06d81a1135902f60e091f5060d028e36a80a3017a0f0408281211591041636a80a30e4202f48548333156902f637486d50da6028c39081050e2204c4387811f0c5e210c04c902f017a1d5457540bd8daa1c840828711023e1ba438786d3014604c43178099108640bc0dc81e11cb23f347e880bd090e0ccc5ab41e18eaa2f5410c8b56837317ec827944e823f1ba436a86d30e4204143878711014604c43178973103e047a098cab506662b22082c72101461b5434b811d020a03140988aa9146e45fc56241318daa04868c98554823b1c841a04105820a0eac1d38ad6820b290c1d28a5e817b2a3c57c80bd17ad03160ef915d06c102de09881c081471b4c36a80a3020a01a419884ad016e2dac09089cd15ae1aa40f08830816f031418282a90a9a02da082c267020e091c10d40c5823a15344d640a383721c8413383c1018a1b5419880a308ae0412051c0a31bf6066c1d3818a83731a5c8b2826703710526110814884133da479581c71cfd07ee235846d1fdd07d617581be83db119c6f441e79dde0754720404b83aa012a0efc25f23290776140810683b70f1c4c783ca833b10841048f5281e703cc0ce41bf81e60ca20dec0f3053506e60798248836703cc36e41b181e609ea0d7c0f3067906ae079896e835303cc18c41a781e609620d0c0f31151066e07988ee831703cc453416b81e623d20b4c0f311c1050607988b0827303cc44a413581e60db2095c0f3063d049607989e6824703cc1cb412181e62db208ec0f315f504560798c0a822703cc4d3411181e62752082c0f31431040e0798a1081ff03cc4f940df81e6300a06bc0f3182903360798b88816f03cc60440b181e62f22054c0f316a5028648080a1037206fa050cd9d036636ca04ec0f307290056273801481230dc446d408d811a024405688fb059606142bf408d811a02740e281d11e6502767be81b91ea1024647d82bd10920b2c8db837101e6167c1b286dd23f6220a046cfeb1ea606dc7c2408b81e602c41438091116101fe07988a480df03cc2a3405b85e61b7c41b883510261c942f8404d8a7a5242022ca9701e604d201bc0f30c9a07bc2a3403594fa298a016c0f308e1003e079800f016d005602d801514a5003e0f085530ad602342ba8579009a011490d80d7005a003c0b6819b032a00dc01a80ff0fea01bc5864037915a03fc01b406f887e003c0ca816d0aa615ac04685750af20134022921b01ae00b401a80ff00fe38840a7806f01e602342bc856b008a486c016804d0aa615d406b800f02da065401a80ff1056040c01180b1094e12ec27081110622096441389070666090c291407f81e600b42b5808d0af20134022921b0aa615d406b800f02da065401a810301fe12ec03780ad0222211c47a8483042901be007816d129900d625d802300561ffc2858509003a452c594832d16b1003e2b58045243600b4011804d011a15e42ba84e11c663ce479d804301ba003c4568e91016200cc0aa84c3020a3a4a007c08d0aea15e40268f3b1e7215ac022921b1c66154c00780d7005a008c2b684e101fe040c03780f3006a3ccc18c836904ae0d7a01ac0f31dbe053c252839b022638cc06e804301420d8c058839903621c9c14687691e5a40cc01a8239151606a438384de80df03cc08180ff097602b40888847171a23d2022c0f3005a12ec026800f011a15e42ba856b0aa605744398b0901fe01143fa806f013a07b404781c71b4211ac05488f509060854283808b07bd011601180cd21ce01dc06a81e1148203fc270808f008a053c03f8da11e7200c406f8105847e2a2a06fc0f3148221cc1b184bf0a9614fc4f391611f160c440d3840f159901fe07f808f029e011407b84e102da06640e48dc51b7e10fc1638db9046601fc121852301770ccc20f407f829e0114270882715160484471833912c100b6026808d0af215ac016921b00fe027608a8ca9033230b203fc56b011a00b402685532436057405d84bf0af215d4584800f053e13848db807f12ea063c0d28daf1b1610fc0de851f1b521f741638da3046a0c9409c407f8aa60134046856b005a486c0ae91b7017612cc25f857910e615d4584800f09c2023c022814f01be141c045812500fe01dc06692dd004e098421386570c3a19a45208815047e027431d830d04fa033c55986fb0a190276079809d10e5037e079804d011a15d42bc856b005a486c584855302ba46dc047814f008a02ec25f8873001e13847cd8153061e0c440d580350476143406a881525ba0afc4058279072d02ee90d812700fe01dc0f380cc805b0134007808d0af215d42b6856b0176078401685070a12140406f4037806e391a06fc0f3094a1164538402d81e613840168e331e6e3ce479d82c50906177c47a8461097e106442f8edf02aa46dc7484037838e29b2016c0f3032a05b40b5855301ae037c25287ff005a12cc0828037104e01dc2a58b9527aa) (ReplayFast.packedGroup 6 0x452036c06d01b5045686e857282230e3409240b1854615142a180b0816701140fc81bf0a9a07d2036c25b0dd64f541c59079022218bc08a9441052a463c0598849022e210c9c580ab00da11642e29458822f096c1c585b120f10456172806d84b60e2c83c806d079504461c58111022a4f040b184ca822b04449a993c90cf618bc58741118716005a075c3b512ad031e1658044813b028c86940038302000a002c04b038a07647104003813a001400181af000201140638ae9107d031e0758045000606bc2d680c7033903ae00188ad0001031e38683c6800706bc00080c7013a03ac7a9800302c6190a075c1af0002011407580e502be000a075c1af000203ac6588e37109204440b188c2822306bc075924f1c6d03ae0d78001008a072c001815f02c6389c6488849151903960e781d51dc9032e80681cd1cfd03260b38002818f02742bc8005835e001205fc00f0ae502be293917502e21364056813a808b045c46d80450a8a2bc2048c23f0e5d02367858f4d038e397a045c05b02c101b605182c280b30d6408840558e421582029c03f2275012e0eb804a8093523c0454047835206ca020c95d1f0500be9438586804b01b44c74019868647740964009909206741b88b4306c621249d48872800f006400386e10032001c0208097058e00244344019800e00648f980471ee6001c00c8c450229006600380970012011c7b9804700320f547e34019808e0aec7dd80eb000e025c004c091287d001e02380af005e001c7a380090032031c7e340198032246c442816d0cf900661d080e5112d00260238007012e002404f8f728013011c00380091f8e02bc7a3802f036e00641cf8878803306dc4424009805e0f0a003c097000e0b1c0124007805e01240039001001215c40c340098092025c8fa83d51f3d001e04b800723ea0514014879d10d1001e2458097236e00bc05780090ae2463427e9051011a00a4084879d063621a40648007017e3d5c7f58ecd1fb23ed40c9826905c5001e04b91b7005e11fc003805300aa01640c38019200a3b3441282911bf102fe04b91b7040a02fc46c40c9808e01244ee85bd12450236245918d012e469409e807d04560adc434402f815e025c04680c904be032c16382fd06c20bfc406802f083a13d2065c08d04be197406480af012e032c17e836105fe092c40640cb811a011c063c0c705763eec06580eb87ba3dca065d2a1012d023604b811f004a003404640258242032c012802308ba08b40758144824301e403b8225005204f2046c11f011a0d2c375804700923f2c7b9889f024203bc08a4121808e3dcc04b80491f96032c0119147022a19a42c2411f812e011c04f811f1f8e0f547b9411f815e0bf43cc8868813f03b408f409180464692046c0af012e023402d9201234902360578047011a032452382c7013e3dcc7e183db1f75023605792bb012e46dc048808d0796016e390805a823f469401180ca815f02bc04b411d91b621d41de8854822b0f747dd40e781ce0aca089c1fb03d904368068e7f03a63caa082c03f022503960b788da817b1e444d28b18815f025485f40758a8a152c41340738a8a0a8a034c12308f6041a033c0670a8a232a033c15706662b2a02dc0a320d100fe1c0803f29220e041bf88cb0c5e15041c0807306fe232c02d840100ce27d4051864d0581019e1c0805b080200fc039803700ce515201fc38100e6016c200803f00d228ca039c6fd00b60e04200837f1196464c9ea825b015a1bac1b183cb0c5e16c43f685f705ca2bcc4c18849040213ac548405b87020002026c67509e219ca00cc1f702d100060d5800100e6006485480378e42519200cc0190cfa0dac19981bb11b5006600c8a330cfa0dac05e8a20803301cc00082570cfa1ba400a8721218e196c1cd830511b6274c4b982e50bee05848428a0110ba158c10b8237144100060009465135a01d402686a90cfa17ac362839f1416016c2cf836b068a19f41b580190c4602bc33e836b00e600dc41380bd876e236a01bd03f006d01d633e836b135a19f412a8647207a274a039c0730e4205da039c67d06d6236c03989a9076e268a039c8db0cfa1e2c129883506d651941db83eb201242d418289fb00df052450f403786d609544f686470c3e40f40f5400187860002016c02d142d00d61e08014805b280c08a401580021c84854871500ea05da000c72109a604744318001017a04fc8ae91f31171000643186870e4243bc269811d0dd21f4c00a8035089e0a3c01b90031f2a3c740a58001188a413c7e4802d0a8a1504803829d1289000600a8721006e3e5443186870dd2134c3268035089e3c740a5811d21de0a3c80187d3000207bc072818b03c61de40378fc90c8217ec7db8073201d01be016854114b228f410c8a74806f218c03a839c806b1c8408e84d321de218c03a8035095a1ed420a839d200610b421583ff00dd005639090ef10c601d43e98015006e045c01a8953209e0e747e482190a7a297200ac8630d0e1c8409b90c50aee04748f9807521de134c147839d1cde400c8038f1d002a402a062c545169d02f639084d3017a01d40c040b7869a005c83040a380ea1c84388858300ea0f04388870f0e421b4c36a869726a64f24051834d250228fc18580f508564de43aa86bb10d5028e03a86d507821c4438787210146))) (q (q (ReplayFast.packedGroup 6 0x36740e48df880170074003803700124d4c0058363004221240768b4304ea07940a38197007600c41368019020a0c0c563800280770f5c75d40218016001c00480450042064c0cb80428017002c02a8021803a001c02282090076008402b843f0101015e73a81c71e4500ee00e8007006e002402281f70076130c3d987570fca4d2402b81c71cfa000403689052659015e26180fb1c5e3c8c21f811900020234036815080ab002c0038009008a06640ca8043804207dc01dce1b038e3a32005c009006e21245a1870b001200dc424800701da07940a3935304ea2d0c00e803b02b6025c01880e1047e002c7918e8d087e03ec9a240319d763f84261846b0279002e11f80e10062002c76a846b01b2084a005c0e10112002c13384c30149002e091810706920c0c18d800b00d61d4c221843b087e1cf4814901509ae4ce201dc009000e00dc42480ed03ca051c00e8b4326a609d404b8fd31e2608fc07e82751fa60384762851b13324be47fa402b80761e2a00ec02b00860074813404380124d4c9e48042805700249a993c90056010e390946b2312022c8fa804301361622021c007006e002402280431e4e06d40e38b431cf100ae0048007006e007401580431c0e0224071846b01864bbc80d87410faa12ac250805f0866110423f9023205a45dc83f83e50bca4cdc25f832709d246dc76c4043a6a64f24022817b1092057c266402b832a066476c81f71c0d0076004816703ca03b49e49353013615ec0f88007006e01140658209078e46dc262806d020e0e12003c009003a001c7b1857b1ed1001e00e80370142001c7af80dd01c638fc4248db2800f02bc004801d0056001c021816303ee015c6d98f5f00c61f549ed4043808602bc004801d0056001c74f805521fe14943ef874f00ae057c776891f047e046c181871b1e9a07747a94057803a00249e0823f1e99015600e8043015e002401593532792015402b93c103ca05ec7a68f5f01da38fc7b48db3000e05743db80910e75015e28d800702be3bb47b486db1ece2afc26c8f5f0cd63d3411f90f7063a11fc8bb8f5a80ab007474f8043000e00dc0048f691ebe015403b815f1dda03e436d81291ece3d0432f866b1e9a08fc97c815d035a01c41468f5280ab00740048f691ebe4d4c9e4804503ca05ec0768db302ba38fc23580550206021c1b791d68087007404f80a3097e028405780430a3a002400e802b236e48d402b8eed01ee02ea057c01d02aa053c74f91b71dd9028e00e800901aa07940b1809e8143007421f8f5e808700740218057013f130c74f4057803a00240228163236e2d0c9e0823f0119010e25f8009003a00ac00380450e66148c3d284c31d3e46dc94d8eed060604cc19d402b806600c474f81f71b65001e02180071c7d0076004804500ae027c00e946b23ea079a00ec09f00ae002401b8045014246dc0af91a5278200ac01181090216390433a81d901b63d640ba831b003a0f1c1a585c51521028604f805703ce011204fc05700e70024076832e80af00dc004857b0e42015c42480ed001a2d0c03980998a222afc04c812480af1c84022809f003e0f1c04e806d00ad02763908045013e007c1e383cb073600242bd803705ee028c288809d015e2a04050409d824a027454093c481471c84039c04500e61642050c0ad0e4215ec2888413013a46ac93f812f07d207dca0e93c12726175405094650b761d0a050c0450162157c2dd8bbb0a9a035a04ec125229e027204fc0090af600dc8db91f5234a042405080ad2356141404f40a1a34a04243908003026e47e204fc72109360276053807501e5026648c93ec80e701140df81a300e5022e390809d0001015e083804701ca38da01dc09f04be045a01bd0590dd61ba402280371a5e33041d785d6806f0024022803703a2073c0e58c95001a315201bc009008a32cc0eb81d9190e00346244009808a002437586e9078e23ea004c57f0012011418084c501b500260228057236e00242bf80370a4e087434b91fd018e028c27d812106be0f2c4058289062201b442480a1024a0e441ee803b1196029c3d1403b808a015c01b857f0a4e087427d8125072205ac00480a303f201d40d840378012015c8db80450afe082c03680ef08f6028c0228057236e00242bf806d109200ec474847d025602cc01b8591119621941b780fe8013015c8db8045000200240918003018e21241e3864d01160a5c317809880af212402b88770001015e02b806d026215fc262813f09fa041c090835e8263015c0368849008a031c07780ad05ee15fc4a18527024a11f41c88a31026222f43074131849a0c6a077c1070275015e424804500ae000c0a280c7014204c40ce800901de0a24563826d119503be45e82bb01de016c0c44145a13e15fa098c1370005015e2bf80ad030a212443b81490a3600049ea82f7008a0284465814501de160c39085910e3e00dc02b8407127e1754098405782560dbc02b414590ee051402cc12b0666016202bc05708d603fa0a4c84925a604940a2c919146104fe3478184827b0554274413b808e067209bc06d020d04c60d58a57082e289a096cecd1d3e073470d41218c22186c24a81de823f01b4001404b886e4512002c005009501963e187888097012c71481c31ded007e032801e81d703ac4d04117802252248d2411588de) (ReplayFast.packedGroup 6 0xe42bd801303fa4d0c06d40198032004c001800700da15ec9b880db015a4ee40f98a87003d00660098003000e01149a9806d001615e406d80ad05ee132c9dc831b06a6083c314941f215a43440928075034e19bc19981bc8027000c08093b326f24a0c00f40058016011400c8003002646dc0808025000a003c9d99319146200740588041077a2c9200cc003002604048f583c70026000c01585b5236e0114080834d06aa01b400c85b124c24c640bf832b010624dc01082450c520ab200cc003016e05942c34013800e00640ac800300da036c2658353027204d405686eb008a004c04a8023005a003c0128029021e02fc36c864f091a123c03086c720de1742012d1eb0005008e85f8002802701140278037002600ba00cc00700da036c2658003026a04e41a983630dd6523c97993b526de2ac425387b108c218b44928077008a322c002884d007a0bd40328777124e003c1e9823f006605e402e8a45003220a2003c1810007008c001800727aa002c021803e800f001c001802327aa002c021857921520f3411888f88047047c001c0030062008c09181410076008c02180070af20532011c04310ee002c9798003020e048c17b86eb006205040218007001e16c41e58053051651644c889590635000e0188003236a010c011807f1185008e018802523ee18b499680930406008c8d292f3008a000c8da807f03b6061c5894025808622b2001c0310086000c1ae8025006a063401dc6eb01e216c403840358086011c46140258086011c461800300620d7c17f9243000e0d743868a4b004a011c2d886eb008a4bcc8fb807124ea02f2018c61b0c3200c4025803500921844305803b01ea015201dc0430076041c091834f04be014402486110c1601567ce800680a3200c177403b809201440188043118600ec023405181e24642024c043115a014401886110086048c083834f04c6099418d8055016a012446e94850b5618f202ac04310ed0146018804b0c36186401ac06d0bee002c1184031801600c48cb800b00a2186c30c8043078a00d4130827e8063186c30c806d006101461a583c504ae048a025c04300960bc42bc8006809723e4021c04b03ee010a025c0430016011400391b7001e012c97984a500a21bac2d883cb04be007c029c00b0c5a0452028d1b7008a010c02592f3094a002c1e3404b808a002c03683c7030e129406088488087010ca0e8007001602fa021c007001e46dc02280430af201046cf81991ddd010e003800f236e0114020808f031e06946c54041803a04cc19885430a9a037a01fc187033d00ee8d9807e806f0d1c437403580fe00c62fb83c4802b4a0400a402fa17a4792016d14d038a075c4894001835600040368031005e163c4bb8a0700ce00dc41a872509ba00b401a4037806200bc2c7804506de288201ac02f139e014429e89ca805b00fc0178031005a155c29e87ef141e04ac41c883510021c9489e8a27219651d48608a01103228aa018c045000200c401786fd00da232c3128a210d520dbc029806f014d00c601786cd000201b4465802f008a157c29e8a0700620dbc5074031906a1c94017855f007e0dbc89e8a27221204aa017c00b28c900ae1ab869c8043000c00580bf004201b40d4402180061bac1ab89250c9e4284010802b291603242bc8f9d03061364092402b80061bac1ab8925004201b49da864f08fe0d341cd90a124c201140ac88a3102a16b4080928720c225d48f5817d040e161c03e8aa10082199431480cf041a09dc0898aab0df620a2010c003069a009c03680030dd64e24437802102024f8c9d98173005d009e07a93790646036a010c2e720c221ca00cc0b900960bd200bc8030d4e19d200ac10d126639bc0ea8f1c801b0ebc1d380cc80170114a358721003200d4036800b0042005400693e302850036390946b0c9a51e40888721002a008400c800b0019005601080190e4200548d3801701b50086390864d003200d403683f928f2016400c806d0e42193401a83f928f2007e0958333003b066c06280a880331c8400a83c3215205da005c05b006a51ac390864d01a2311437080d300f601e4013800b147d0036402804480171b4c0f44005800a03aa004c60901ce2542003c00b01b6002404e800901b60114003800b0396073c01b857d098a38c2004c0090e4201ca004c00901da07940b38b43001a00dc4248099000e002c0228591034605b4151400b8012002c0af91b727924d4c0bd870b0012002c00c808b003a00349a9815f278247d48d283cb00520424085825f28b201b41af82290dae01a200ec0010012002c8db93c902be4d4c0bd870a8033002c01b91b700320074424870a803b006400591b7000e01140ca812c8033002400591b7003a001c00c8ecd200a10fc96f84e123e9006600480150016057c9e091b7003a001c02281cd0032397c73a80e91c3608fc07d84c3023a4be200cc02b0089002e00e8007006e011404b800b003e212400c8021006200ec0e48f0b047e038402184b501f63c8c26192f880872d0c004403b801600c47ec8f1b008a001c01b801f1092006404b801d00122d0c25a8309047e1d3c16f900480630114003800b006e007c4248019003a00249e08163096a1ecc3a9873d0f723c8c0e4900480430114003800b006e007c4248019001206445a184b48033)) (q (ReplayFast.packedGroup 3 0x58c0938b43010a2a442e284d50d09003e0368006801b001c0018009069a009a004c0070006004c036801109960d4c00682f7002e0c6c00780f500a202b49e081670ca2001c03686eb2772083c3149267215a187416a80090af900460078003020e009a007c0db000e01b400686750026000c17b831b0572003c005800d0c5244cc2b9821e801f0114006801300060044003800f277201b406d82f7063601343288014801b006400e86690cc619ac2bd80f50026000c00880070dd601149e09353279201b4005857927c627e41c4937101b642849d793b9026a258c05584630fae09bc9b680750019007600180070dd6) (ReplayFast.packedGroup 1 0x1000a001c375800300120d341aa835700160f2c006800f01b602b4265801b0202))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26950 : (runProg 6 (evenMask 217) (s26950,get4 s26950 0) p26950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h78 h79 h91 h96 h104 h109 h112 h120 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26950 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,Z7779,(R u1 Z4 1)⟩,⟨Z887,(R (R Z4856 u78 78) u124 124),Z887,Z887⟩,⟨Z1744,(R (R Z5793 u109 109) u124 124),Z1744,Z1744⟩,⟨(R u53 Z2736 53),(R Z6868 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4064 u79 79) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1113,(R (R Z5009 u79 79) u124 124),Z1113,Z1113⟩,⟨Z1982,Z6158,Z1982,Z1982⟩,⟨(R u57 Z2922 57),(R Z7036 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4346 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u91 91),(R Z5290 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2226,(R Z6426 u104 104),Z2226,Z2226⟩,⟨(R Z3233 u64 64),(R Z7201 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4731,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1516 32),(R Z5501 u91 91),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6741,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3491,(R Z7447 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R (R Z7822 u64 64) u104 104),(R u65 Z27 65)⟩,⟨Z942,(R (R (R Z4880 u78 78) u109 109) u124 124),Z942,Z942⟩,⟨Z1805,(R Z5867 u124 124),Z1805,Z1805⟩,⟨(R u53 Z2760 53),Z6902,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z228,(R (R Z4112 u79 79) u124 124),Z228,Z228⟩,⟨Z1134,(R Z5050 u79 79),Z1134,Z1134⟩,⟨(R (R Z2051 u48 48) u56 56),Z6224,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u121 Z2943 121),(R Z7067 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z476,Z4414,Z476,Z476⟩,⟨(R u28 Z1346 28),Z5354,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2266,(R Z6546 u104 104),Z2266,Z2266⟩,⟨(R u120 (R u112 Z3298 112) 120),Z7275,(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4758 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u32 Z1556 32),(R Z5655 u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2585,Z6764,Z2585,Z2585⟩,⟨Z3582,(R Z7474 u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,Z3954,Z88,Z88⟩,⟨(R u4 Z989 4),(R Z4927 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1837 4),Z6030,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2818 53),(R Z6931 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z303,Z4198,Z303,Z303⟩,⟨Z1166,(R Z5130 u109 109),Z1166,Z1166⟩,⟨(R u46 Z2147 46),Z6284,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2982 121),(R Z7131 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4524 u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1469,(R Z5416 u124 124),Z1469,Z1469⟩,⟨(R u46 Z2356 46),(R Z6630 u104 104),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3380,Z7317,Z3380,Z3380⟩⟩,⟨⟨Z713,(R (R Z4796 u78 78) u124 124),Z713,Z713⟩,⟨Z1594,(R Z5686 u109 109),Z1594,Z1594⟩,⟨Z2646,Z6785,Z2646,Z2646⟩,⟨Z3637,Z7590,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4010 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4958 u79 79) u91 91) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,Z6092,Z1924,Z1924⟩,⟨(R u120 Z2892 120),(R Z6981 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z346 4),Z4275,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1205 u56 56),Z5225,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2189,Z6338,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7175,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4637 u109 109) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1499,(R Z5467 u91 91),Z1499,Z1499⟩,⟨Z2418,Z6715,Z2418,Z2418⟩,⟨Z3428,(R (R Z7387 u64 64) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u32 Z761 32),(R Z4824 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1659,(R (R Z5729 u109 109) u124 124),Z1659,Z1659⟩,⟨Z2681,Z6824,Z2681,Z2681⟩,⟨Z3727,(R Z7675 u104 104),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3806,Z7788,(R u1 Z10 1)⟩,⟨Z903,(R (R Z4860 u78 78) u109 109),Z903,Z903⟩,⟨Z1760,Z5809,Z1760,Z1760⟩,⟨(R u117 Z2740 117),(R Z6877 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4078 u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1117,(R (R Z5018 u79 79) u124 124),Z1117,Z1117⟩,⟨Z2014,Z6174,Z2014,Z2014⟩,⟨(R u121 Z2931 121),Z7044,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4364 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1302 28),(R Z5311 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2233,Z6454,Z2233,Z2233⟩,⟨Z3244,Z7229,Z3244,Z3244⟩⟩,⟨⟨Z653,(R (R Z4740 u78 78) u79 79),Z653,Z653⟩,⟨Z1520,(R Z5508 u91 91),Z1520,Z1520⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6747 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3500,Z7453,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R Z7840 u104 104),(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R Z4892 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1815,Z5968,Z1815,Z1815⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6908,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z251,(R Z4130 u91 91),Z251,Z251⟩,⟨Z1151,Z5064,Z1151,Z1151⟩,⟨(R (R Z2055 u48 48) u56 56),Z6236,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2947 57),Z7075,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z490,(R Z4481 u109 109),Z490,Z490⟩,⟨Z1358,(R Z5365 u109 109),Z1358,Z1358⟩,⟨(R u112 Z2273 112),(R Z6568 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3341,Z7290,Z3341,Z3341⟩⟩,⟨⟨Z669,(R Z4767 u78 78),Z669,Z669⟩,⟨(R u32 Z1560 32),Z5661,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2601,Z6770,Z2601,Z2601⟩,⟨Z3589,Z7502,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3982 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4936 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1854 68),Z6040,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2822 53),Z6937,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z323,Z4220,Z323,Z323⟩,⟨Z1174,(R Z5162 u124 124),Z1174,Z1174⟩,⟨Z2164,Z6294,Z2164,Z2164⟩,⟨(R u57 Z3010 57),(R Z7139 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4567,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1474,(R Z5430 u91 91),Z1474,Z1474⟩,⟨(R u46 Z2366 46),(R Z6650 u64 64),(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨Z3386,(R Z7331 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z717,(R (R Z4801 u78 78) u91 91),Z717,Z717⟩,⟨(R (R Z1603 u79 79) u96 96),Z5707,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2658,Z6790,Z2658,Z2658⟩,⟨Z3647,(R Z7604 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4026 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1087,(R (R Z4965 u79 79) u91 91),Z1087,Z1087⟩,⟨Z1937,Z6102,Z1937,Z1937⟩,⟨(R u120 Z2900 120),(R Z7000 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z353 4),Z4291,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1218 120),Z5258,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2207,Z6362,Z2207,Z2207⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7181,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z599,(R Z4642 u109 109),Z599,Z599⟩,⟨(R u32 Z1503 32),(R (R Z5473 u91 91) u109 109),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2423 u48 48),Z6721,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3451,(R Z7396 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z840 65),(R Z4840 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z5751 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2699 120),Z6840,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3737,(R Z7687 u64 64),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R Z7797 u104 104),(R u1 Z14 1)⟩,⟨Z914,(R Z4866 u78 78),Z914,Z914⟩,⟨Z1764,(R (R Z5825 u109 109) u124 124),Z1764,Z1764⟩,⟨(R u117 Z2745 117),Z6886,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4086 u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1121,(R Z5027 u79 79),Z1121,Z1121⟩,⟨Z2022,Z6196,Z2022,Z2022⟩,⟨(R u121 Z2935 121),Z7053,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z436,(R Z4368 u91 91),Z436,Z436⟩,⟨Z1331,(R Z5317 u91 91),Z1331,Z1331⟩,⟨Z2237,(R Z6470 u104 104),Z2237,Z2237⟩,⟨Z3256,Z7252,Z3256,Z3256⟩⟩,⟨⟨Z657,(R (R Z4746 u78 78) u79 79),Z657,Z657⟩,⟨Z1544,(R Z5560 u109 109),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6754,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3527,Z7458,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3880,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4901 u78 78) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z5990,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2784 117),(R Z6916 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4150,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1157,Z5086,Z1157,Z1157⟩,⟨(R u57 Z2095 57),Z6256,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2954 57),(R Z7081 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z499,Z4490,Z499,Z499⟩,⟨(R u28 Z1398 28),(R Z5379 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2292 u124 124),Z6594,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3355,Z7295,Z3355,Z3355⟩⟩,⟨⟨Z673,(R (R Z4781 u78 78) u124 124),Z673,Z673⟩,⟨Z1565,Z5671,Z1565,Z1565⟩,⟨Z2608,Z6774,Z2608,Z2608⟩,⟨Z3596,Z7528,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3988 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4944 u79 79) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1871,Z6050,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6943,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4242 u124 124),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1179,(R Z5191 u124 124),Z1179,Z1179⟩,⟨Z2177,Z6314,Z2177,Z2177⟩,⟨(R u57 Z3015 57),Z7147,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4590 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1479,(R (R Z5451 u91 91) u124 124),Z1479,Z1479⟩,⟨(R (R u46 Z2372 46) u48 48),(R Z6666 u104 104),(R (R u46 Z2372 46) u48 48),(R (R u46 Z2372 46) u48 48)⟩,⟨Z3415,Z7353,Z3415,Z3415⟩⟩,⟨⟨Z721,(R (R Z4807 u78 78) u91 91),Z721,Z721⟩,⟨(R u32 Z1609 32),(R Z5717 u109 109),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2662,Z6798,Z2662,Z2662⟩,⟨Z3691,(R Z7631 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4040 u78 78) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1098,(R Z4992 u79 79),Z1098,Z1098⟩,⟨Z1969,Z6114,Z1969,Z1969⟩,⟨(R u120 (R Z2908 u104 104) 120),(R Z7015 u64 64),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u68 Z371 68),Z4310,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1235,Z5268,Z1235,Z1235⟩,⟨Z2217,Z6390,Z2217,Z2217⟩,⟨Z3199,Z7189,Z3199,Z3199⟩⟩,⟨⟨Z612,(R Z4682 u124 124),Z612,Z612⟩,⟨Z1508,(R (R Z5483 u91 91) u109 109),Z1508,Z1508⟩,⟨Z2444,(R Z6730 u64 64),Z2444,Z2444⟩,⟨Z3467,Z7414,Z3467,Z3467⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4846 u78 78) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R Z5758 u124 124),Z1706,Z1706⟩,⟨(R u53 Z2722 53),(R Z6847 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3753,(R Z7747 u64 64),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R (R Z7807 u64 64) u104 104),(R u65 Z21 65)⟩,⟨Z935,(R Z4874 u78 78),Z935,Z935⟩,⟨Z1788,(R (R Z5836 u109 109) u124 124),Z1788,Z1788⟩,⟨(R u117 Z2750 117),(R Z6895 u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4092 u79 79) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1126,(R (R Z5034 u79 79) u109 109),Z1126,Z1126⟩,⟨(R Z2027 u104 104),Z6206,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u121 Z2939 121),Z7061,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z462,(R Z4390 u109 109),Z462,Z462⟩,⟨(R Z1337 u92 92),(R Z5325 u91 91),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2241,(R Z6491 u64 64),Z2241,Z2241⟩,⟨Z3261,(R Z7259 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u46 Z661 46),(R Z4752 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5579,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2576,(R Z6758 u104 104),Z2576,Z2576⟩,⟨Z3540,Z7463,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3884,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4922 u79 79) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),Z6010,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2788 117),Z6923,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z281,Z4182,Z281,Z281⟩,⟨Z1162,(R (R Z5099 u91 91) u124 124),Z1162,Z1162⟩,⟨(R u121 Z2123 121),(R Z6270 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2978 121),Z7113,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z517,(R Z4502 u124 124),Z517,Z517⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5394 u109 109) u124 124),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2321,Z6610,Z2321,Z2321⟩,⟨Z3373,(R Z7301 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z709,(R Z4785 u78 78),Z709,Z709⟩,⟨Z1570,(R Z5681 u109 109),Z1570,Z1570⟩,⟨Z2623,Z6780,Z2623,Z2623⟩,⟨Z3619,(R Z7554 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3994 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1056 117),(R (R Z4954 u79 79) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),Z6074,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2846 117),(R Z6970 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4255 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1184 32),(R (R Z5214 u91 91) u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2184 u110 110),Z6324,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7164,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4613,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1495,(R (R Z5456 u91 91) u109 109),Z1495,Z1495⟩,⟨Z2414,(R Z6686 u64 64),Z2414,Z2414⟩,⟨Z3422,(R Z7369 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z725,(R Z4814 u78 78),Z725,Z725⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5723,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2669,Z6819,Z2669,Z2669⟩,⟨Z3718,Z7657,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4055 u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1104,(R Z5001 u79 79),Z1104,Z1104⟩,⟨(R (R Z1974 u104 104) u110 110),Z6138,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z2914 57),Z7028,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4330 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R Z5282 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,Z6410,Z2222,Z2222⟩,⟨(R Z3208 u110 110),Z7195,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z622,(R Z4724 u124 124),Z622,Z622⟩,⟨(R u32 Z1512 32),(R (R Z5496 u91 91) u124 124),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u112 Z2490 112),Z6736,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3472,Z7431,Z3472,Z3472⟩⟩,⟨⟨Z877,(R Z4850 u78 78),Z877,Z877⟩,⟨Z1735,Z5777,Z1735,Z1735⟩,⟨(R u53 Z2729 53),Z6853,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3763,Z7760,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,(R Z7781 u64 64),(R u1 Z5 1)⟩,⟨Z888,(R Z4857 u78 78),Z888,Z888⟩,⟨Z1749,(R Z5794 u109 109),Z1749,Z1749⟩,⟨(R u117 Z2737 117),(R Z6871 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4066 u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1114,(R Z5010 u79 79),Z1114,Z1114⟩,⟨Z1984,Z6162,Z1984,Z1984⟩,⟨(R u57 Z2928 57),Z7037,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4358 u91 91) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z5291 u109 109),Z1288,Z1288⟩,⟨Z2228,Z6430,Z2228,Z2228⟩,⟨(R Z3234 u64 64),Z7212,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4732,(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1517,(R Z5502 u91 91),Z1517,Z1517⟩,⟨(R u112 (R (R Z2504 u104 104) u110 110) 112),(R Z6742 u104 104),(R u112 (R (R Z2504 u104 104) u110 110) 112),(R u112 (R (R Z2504 u104 104) u110 110) 112)⟩,⟨Z3493,Z7448,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,Z7824,(R u65 Z28 65)⟩,⟨Z956,(R (R Z4881 u78 78) u109 109),Z956,Z956⟩,⟨Z1808,(R Z5872 u124 124),Z1808,Z1808⟩,⟨(R u53 Z2761 53),Z6904,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z248,(R Z4114 u79 79),Z248,Z248⟩,⟨Z1135,(R (R Z5054 u79 79) u124 124),Z1135,Z1135⟩,⟨(R Z2052 u48 48),Z6226,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2944 121),Z7070,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z482,Z4419,Z482,Z482⟩,⟨(R u28 Z1347 28),(R Z5355 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2267 u48 48),Z6558,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u120 (R u112 Z3304 112) 120),(R Z7280 u104 104),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨Z666,(R (R Z4760 u78 78) u109 109),Z666,Z666⟩,⟨(R u32 Z1557 32),Z5657,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2598,Z6766,Z2598,Z2598⟩,⟨Z3585,(R Z7476 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3963 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u28 (R u4 Z990 4) 28),(R Z4928 u79 79),(R u28 (R u4 Z990 4) 28),(R u28 (R u4 Z990 4) 28)⟩,⟨(R u4 Z1838 4),Z6034,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2819 53),Z6933,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z304,Z4206,Z304,Z304⟩,⟨Z1167,Z5136,Z1167,Z1167⟩,⟨(R u46 Z2149 46),Z6286,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2999,Z7132,Z2999,Z2999⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4554,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1470,Z5417,Z1470,Z1470⟩,⟨(R u46 Z2357 46),Z6634,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨Z3382,(R Z7319 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z714,(R Z4797 u78 78),Z714,Z714⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5693,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2647,Z6786,Z2647,Z2647⟩,⟨Z3641,Z7594,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4012 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),(R (R Z4961 u79 79) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,Z6094,Z1931,Z1931⟩,⟨(R u120 Z2894 120),Z6992,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4281 u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1211,Z5234,Z1211,Z1211⟩,⟨Z2194,Z6340,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7176,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4638 u109 109) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1500,(R (R Z5470 u91 91) u124 124),Z1500,Z1500⟩,⟨Z2419,Z6716,Z2419,Z2419⟩,⟨Z3430,Z7389,Z3430,Z3430⟩⟩,⟨⟨(R Z780 u48 48),(R Z4825 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u1 Z1663 1),(R Z5730 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2690,Z6826,Z2690,Z2690⟩,⟨Z3729,(R (R Z7677 u64 64) u104 104),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R Z7790 u64 64),(R u1 Z11 1)⟩,⟨Z908,(R Z4862 u78 78),Z908,Z908⟩,⟨Z1761,(R Z5814 u124 124),Z1761,Z1761⟩,⟨(R u117 Z2741 117),(R Z6882 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4080 u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1118,(R Z5019 u79 79),Z1118,Z1118⟩,⟨Z2016,Z6176,Z2016,Z2016⟩,⟨(R u121 Z2932 121),Z7048,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4365 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1305,Z5312,Z1305,Z1305⟩,⟨Z2234,Z6458,Z2234,Z2234⟩,⟨Z3246,Z7235,Z3246,Z3246⟩⟩,⟨⟨Z654,(R (R Z4741 u78 78) u79 79),Z654,Z654⟩,⟨Z1531,(R Z5534 u109 109),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6748,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3501,Z7454,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R (R Z7841 u64 64) u104 104),(R u65 Z32 65)⟩,⟨(R Z968 u91 91),(R (R Z4895 u78 78) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1816,Z5970,Z1816,Z1816⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6910,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z254,Z4134,Z254,Z254⟩,⟨Z1153,Z5074,Z1153,Z1153⟩,⟨(R (R Z2056 u48 48) u56 56),Z6238,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2948 57),(R Z7076 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4482 u109 109),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1367,Z5368,Z1367,Z1367⟩,⟨(R u112 Z2275 112),Z6570,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3351,(R Z7291 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u46 Z670 46),(R Z4768 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u32 Z1561 32),(R Z5664 u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2602,Z6771,Z2602,Z2602⟩,⟨Z3591,Z7503,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3984 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4937 u79 79) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),Z6042,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6939,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4222 u109 109),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1176,(R (R Z5169 u109 109) u124 124),Z1176,Z1176⟩,⟨Z2166,Z6298,Z2166,Z2166⟩,⟨(R u57 Z3011 57),Z7140,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4578 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1475,(R Z5444 u91 91),Z1475,Z1475⟩,⟨(R u46 Z2367 46),(R Z6654 u104 104),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨Z3390,Z7334,Z3390,Z3390⟩⟩,⟨⟨Z718,(R (R Z4803 u78 78) u91 91),Z718,Z718⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5708,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2659,(R Z6792 u64 64),Z2659,Z2659⟩,⟨Z3651,Z7615,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4028 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,(R Z4969 u79 79),Z1088,Z1088⟩,⟨(R u46 Z1939 46),Z6106,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u120 Z2903 120),(R Z7003 u104 104),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4302 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 Z1221 120),Z5259,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2210,Z6370,Z2210,Z2210⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7182 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z602,(R Z4645 u109 109),Z602,Z602⟩,⟨(R u32 Z1504 32),(R (R Z5478 u91 91) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 Z2432 112),Z6722,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3456,Z7399,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4841 u78 78) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z5752,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2704 120),(R Z6842 u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3741,Z7738,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,Z7801,(R u1 Z15 1)⟩,⟨Z915,(R Z4867 u78 78),Z915,Z915⟩,⟨Z1765,(R Z5826 u109 109),Z1765,Z1765⟩,⟨(R u117 Z2747 117),Z6889,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4088 u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1123,(R Z5028 u79 79),Z1123,Z1123⟩,⟨Z2023,Z6198,Z2023,Z2023⟩,⟨(R u121 Z2936 121),Z7056,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z440,Z4374,Z440,Z440⟩,⟨Z1334,(R Z5318 u91 91),Z1334,Z1334⟩,⟨Z2238,Z6474,Z2238,Z2238⟩,⟨Z3258,Z7254,Z3258,Z3258⟩⟩,⟨⟨Z658,(R (R (R Z4748 u78 78) u79 79) u124 124),Z658,Z658⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5561 u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6755,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3528,Z7459,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3881,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4902 u78 78) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),Z5998,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2785 117),Z6917,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4158 u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1158,Z5087,Z1158,Z1158⟩,⟨(R u121 Z2112 121),Z6260,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2955 57),Z7083,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z512,Z4491,Z512,Z512⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5381,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u46 Z2299 46),(R Z6598 u64 64),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3357,Z7297,Z3357,Z3357⟩⟩,⟨⟨Z706,(R Z4782 u78 78),Z706,Z706⟩,⟨Z1566,(R Z5672 u109 109),Z1566,Z1566⟩,⟨Z2610,Z6776,Z2610,Z2610⟩,⟨Z3613,(R Z7530 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z3990 u78 78) u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R (R Z4949 u79 79) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1885 53),Z6066,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2843 117),(R Z6945 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z333 u79 79),Z4245,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1180,(R Z5200 u109 109),Z1180,Z1180⟩,⟨Z2178,Z6316,Z2178,Z2178⟩,⟨(R u121 Z3036 121),(R Z7151 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u28 (R u4 Z560 4) 28),Z4599,(R u28 (R u4 Z560 4) 28),(R u28 (R u4 Z560 4) 28)⟩,⟨Z1481,(R Z5452 u91 91),Z1481,Z1481⟩,⟨Z2401,(R (R Z6670 u64 64) u104 104),Z2401,Z2401⟩,⟨Z3417,Z7359,Z3417,Z3417⟩⟩,⟨⟨Z722,(R (R (R Z4810 u78 78) u91 91) u124 124),Z722,Z722⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5719,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2665,(R Z6805 u64 64),Z2665,Z2665⟩,⟨Z3692,Z7649,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4042 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1100,(R (R Z4994 u79 79) u109 109),Z1100,Z1100⟩,⟨(R (R Z1971 u104 104) u110 110),Z6118,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R Z7021 u64 64),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4314 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),(R Z5269 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z6394,Z2219,Z2219⟩,⟨(R Z3205 u110 110),Z7190,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z615,(R Z4683 u124 124),Z615,Z615⟩,⟨Z1509,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1509,Z1509⟩,⟨(R (R Z2453 u79 79) u109 109),Z6731,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3469,Z7420,Z3469,Z3469⟩⟩,⟨⟨Z859,(R Z4847 u78 78),Z859,Z859⟩,⟨Z1712,(R Z5762 u109 109),Z1712,Z1712⟩,⟨(R u53 Z2723 53),Z6848,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3754,(R Z7753 u64 64),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,Z7809,(R u65 Z23 65)⟩,⟨Z938,(R Z4875 u78 78),Z938,Z938⟩,⟨Z1799,(R Z5837 u109 109),Z1799,Z1799⟩,⟨(R u117 Z2751 117),Z6898,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4104 u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1127,(R (R Z5035 u79 79) u109 109),Z1127,Z1127⟩,⟨(R Z2028 u104 104),(R Z6210 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u121 Z2940 121),(R Z7062 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z464,(R Z4391 u109 109),Z464,Z464⟩,⟨(R Z1338 u92 92),(R Z5326 u91 91),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2242,(R Z6492 u64 64),Z2242,Z2242⟩,⟨Z3263,Z7262,Z3263,Z3263⟩⟩,⟨⟨(R u46 Z662 46),(R (R Z4753 u78 78) u91 91),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1553,(R Z5585 u124 124),Z1553,Z1553⟩,⟨Z2577,Z6759,Z2577,Z2577⟩,⟨Z3550,(R Z7468 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3885,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u28 (R u4 Z984 4) 28),(R Z4923 u79 79),(R u28 (R u4 Z984 4) 28),(R u28 (R u4 Z984 4) 28)⟩,⟨(R u4 Z1833 4),Z6022,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2789 117),Z6925,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z290,Z4186,Z290,Z290⟩,⟨Z1163,(R Z5100 u91 91),Z1163,Z1163⟩,⟨(R u121 Z2125 121),(R Z6272 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2979 121),Z7115,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z523,(R Z4504 u124 124),Z523,Z523⟩,⟨(R u28 Z1418 28),(R Z5395 u109 109),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u46 Z2353 46),Z6618,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3375,Z7302,Z3375,Z3375⟩⟩,⟨⟨Z710,(R Z4789 u78 78),Z710,Z710⟩,⟨Z1571,(R Z5682 u109 109),Z1571,Z1571⟩,⟨Z2634,Z6781,Z2634,Z2634⟩,⟨Z3620,Z7575,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4002 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R (R Z4955 u79 79) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),(R Z6078 u104 104),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2847 117),Z6973,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4258,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1187 32),(R (R Z5219 u91 91) u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2185 u110 110),(R Z6326 u104 104),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u28 Z3072 28),(R Z7166 u64 64),(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨(R u28 (R u4 Z566 4) 28),(R Z4626 u109 109),(R u28 (R u4 Z566 4) 28),(R u28 (R u4 Z566 4) 28)⟩,⟨Z1496,(R (R Z5461 u91 91) u124 124),Z1496,Z1496⟩,⟨Z2415,(R Z6710 u64 64),Z2415,Z2415⟩,⟨Z3424,Z7380,Z3424,Z3424⟩⟩,⟨⟨Z728,(R Z4816 u78 78),Z728,Z728⟩,⟨(R u32 Z1620 32),Z5724,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2670,Z6820,Z2670,Z2670⟩,⟨Z3721,(R Z7659 u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4056 u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1105,(R Z5002 u79 79),Z1105,Z1105⟩,⟨(R Z1975 u110 110),Z6142,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2917 57),(R Z7030 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4334 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5283,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,Z6414,Z2223,Z2223⟩,⟨(R Z3209 u110 110),(R Z7196 u104 104),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z623,(R Z4726 u124 124),Z623,Z623⟩,⟨(R u32 Z1513 32),(R Z5497 u91 91),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 Z2499 112),Z6738,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3475,(R Z7433 u64 64),Z3475,Z3475⟩⟩,⟨⟨Z879,(R (R Z4851 u78 78) u109 109),Z879,Z879⟩,⟨Z1736,(R Z5786 u124 124),Z1736,Z1736⟩,⟨(R u53 Z2731 53),(R Z6855 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3778,(R Z7762 u64 64),Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3801,(R Z7784 u104 104),(R u1 Z8 1)⟩,⟨Z895,(R Z4858 u78 78),Z895,Z895⟩,⟨Z1750,(R Z5795 u109 109),Z1750,Z1750⟩,⟨(R u117 Z2738 117),(R (R Z6873 u64 64) u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z175,(R Z4067 u79 79),Z175,Z175⟩,⟨Z1115,(R Z5011 u79 79),Z1115,Z1115⟩,⟨Z1986,Z6170,Z1986,Z1986⟩,⟨(R u57 Z2929 57),Z7038,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4360 u91 91) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1299 28),Z5301,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2230,Z6442,Z2230,Z2230⟩,⟨(R Z3235 u64 64),Z7224,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4736 u78 78) u79 79) u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1518,(R (R Z5506 u91 91) u124 124),Z1518,Z1518⟩,⟨(R u112 (R Z2505 u104 104) 112),Z6743,(R u112 (R Z2505 u104 104) 112),(R u112 (R Z2505 u104 104) 112)⟩,⟨Z3495,Z7450,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R Z7831 u64 64),(R u65 Z29 65)⟩,⟨(R Z964 u91 91),(R (R Z4882 u78 78) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1813,Z5958,Z1813,Z1813⟩,⟨(R u53 Z2762 53),Z6905,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z249,Z4122,Z249,Z249⟩,⟨Z1137,(R (R Z5055 u79 79) u124 124),Z1137,Z1137⟩,⟨(R Z2053 u56 56),(R Z6230 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2945 121),Z7072,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4472,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u28 Z1349 28),(R Z5360 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2268 u48 48),Z6562,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3331,(R (R Z7282 u64 64) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4765 u78 78) u124 124),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u32 Z1558 32),Z5658,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2599,Z6767,Z2599,Z2599⟩,⟨Z3586,(R Z7487 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3974 u78 78) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4934 u79 79) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1848 68),Z6036,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2820 53),Z6934,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z310,Z4210,Z310,Z310⟩,⟨Z1169,Z5139,Z1169,Z1169⟩,⟨Z2151,(R Z6290 u64 64),Z2151,Z2151⟩,⟨(R u57 Z3000 57),Z7134,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4558 u109 109),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1471,(R Z5421 u91 91),Z1471,Z1471⟩,⟨(R u46 Z2358 46),Z6642,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3384,Z7323,Z3384,Z3384⟩⟩,⟨⟨Z715,(R Z4798 u78 78),Z715,Z715⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5705 u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2648,(R Z6787 u104 104),Z2648,Z2648⟩,⟨Z3642,(R Z7596 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4016 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4963 u79 79) u91 91) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u46 Z1933 46),(R Z6098 u64 64),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u120 Z2896 120),Z6996,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4282 u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u120 Z1212 120),(R Z5250 u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2196,Z6342,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7178,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4640 u109 109) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1501 32),(R Z5471 u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2420,Z6718,Z2420,Z2420⟩,⟨Z3441,(R Z7391 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4838 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1689 65),(R Z5731 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2693 120),Z6827,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3732,(R Z7681 u64 64),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R Z7795 u64 64),(R u1 Z12 1)⟩,⟨Z911,(R Z4863 u78 78),Z911,Z911⟩,⟨Z1762,(R Z5815 u124 124),Z1762,Z1762⟩,⟨(R u117 Z2742 117),Z6884,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4082 u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1119,(R (R Z5021 u79 79) u109 109),Z1119,Z1119⟩,⟨Z2018,Z6178,Z2018,Z2018⟩,⟨(R u121 Z2933 121),Z7050,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4366 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1319,(R Z5313 u91 91),Z1319,Z1319⟩,⟨Z2235,Z6462,Z2235,Z2235⟩,⟨Z3247,(R Z7237 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z655,(R (R Z4742 u78 78) u79 79),Z655,Z655⟩,⟨Z1533,(R Z5543 u109 109),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6749,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3503,(R Z7455 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,Z7846,(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R Z4896 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1817,Z5972,Z1817,Z1817⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6911 u104 104),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z264,Z4142,Z264,Z264⟩,⟨Z1155,Z5077,Z1155,Z1155⟩,⟨(R u57 Z2086 57),Z6242,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2951 57),Z7077,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4483 u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5370 u124 124),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u112 Z2279 112),(R Z6578 u104 104),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3352,Z7293,Z3352,Z3352⟩⟩,⟨⟨(R u46 Z671 46),(R (R Z4769 u78 78) u91 91),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u32 Z1562 32),(R Z5669 u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2606,Z6772,Z2606,Z2606⟩,⟨Z3593,Z7510,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3986 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4938 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),Z6044,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6940 u104 104),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z329 u79 79),Z4230,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1177,(R Z5170 u109 109),Z1177,Z1177⟩,⟨Z2171,Z6302,Z2171,Z2171⟩,⟨(R u57 Z3012 57),Z7142,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u28 (R u4 Z554 4) 28),(R Z4579 u124 124),(R u28 (R u4 Z554 4) 28),(R u28 (R u4 Z554 4) 28)⟩,⟨Z1476,(R Z5445 u91 91),Z1476,Z1476⟩,⟨(R u46 Z2368 46),(R Z6662 u104 104),(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3412,Z7340,Z3412,Z3412⟩⟩,⟨⟨Z719,(R (R Z4804 u78 78) u91 91),Z719,Z719⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5709 u109 109),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2660,Z6794,Z2660,Z2660⟩,⟨Z3689,(R Z7617 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4032 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1090,(R Z4977 u79 79),Z1090,Z1090⟩,⟨(R u46 Z1942 46),Z6108,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u120 (R Z2906 u104 104) 120),Z7006,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4303 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u120 Z1224 120),(R Z5260 u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2212,Z6374,Z2212,Z2212⟩,⟨Z3158,Z7185,Z3158,Z3158⟩⟩,⟨⟨Z603,(R Z4647 u109 109),Z603,Z603⟩,⟨Z1505,(R Z5479 u91 91),Z1505,Z1505⟩,⟨(R u112 Z2433 112),(R Z6725 u104 104),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3462,Z7402,Z3462,Z3462⟩⟩,⟨⟨(R u65 Z845 65),(R Z4843 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z5755,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2716 u124 124),Z6843,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3743,(R Z7740 u64 64),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R Z7805 u104 104),(R u1 Z16 1)⟩,⟨Z916,(R (R Z4868 u78 78) u109 109),Z916,Z916⟩,⟨Z1782,(R Z5830 u109 109),Z1782,Z1782⟩,⟨(R u117 Z2748 117),Z6891,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4090 u79 79) u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1124,(R (R Z5030 u79 79) u109 109),Z1124,Z1124⟩,⟨(R Z2024 u104 104),Z6200,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2937 121),Z7058,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z459,Z4382,Z459,Z459⟩,⟨(R Z1335 u92 92),(R (R Z5319 u91 91) u109 109),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2239,Z6486,Z2239,Z2239⟩,⟨Z3259,(R Z7256 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4749 u78 78) u79 79),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5564 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2560,Z6756,Z2560,Z2560⟩,⟨Z3531,(R Z7460 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3882,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u28 (R u4 Z978 4) 28),(R Z4903 u78 78),(R u28 (R u4 Z978 4) 28),(R u28 (R u4 Z978 4) 28)⟩,⟨(R u4 Z1827 4),Z6002,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2786 117),Z6920,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4166,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1160,(R Z5093 u91 91),Z1160,Z1160⟩,⟨(R u121 Z2117 121),Z6262,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2956 57),Z7095,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z514,Z4492,Z514,Z514⟩,⟨(R u28 Z1403 28),(R Z5387 u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u46 Z2302 46),Z6602,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3359,Z7298,Z3359,Z3359⟩⟩,⟨⟨Z707,(R Z4783 u78 78),Z707,Z707⟩,⟨Z1568,(R Z5677 u124 124),Z1568,Z1568⟩,⟨Z2611,(R Z6778 u64 64),Z2611,Z2611⟩,⟨Z3614,Z7536,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z3991 u78 78) u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R Z4951 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1900 117),Z6068,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2844 117),Z6950,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z334,Z4247,Z334,Z334⟩,⟨Z1181,Z5206,Z1181,Z1181⟩,⟨Z2182,Z6318,Z2182,Z2182⟩,⟨(R u121 Z3037 121),(R Z7160 u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4604,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1485,(R Z5453 u91 91),Z1485,Z1485⟩,⟨Z2412,Z6678,Z2412,Z2412⟩,⟨Z3418,(R Z7361 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z723,(R (R Z4811 u78 78) u91 91),Z723,Z723⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5720,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2666,Z6806,Z2666,Z2666⟩,⟨Z3696,(R Z7651 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4047 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1101,(R Z4997 u79 79),Z1101,Z1101⟩,⟨(R (R Z1972 u104 104) u110 110),Z6122,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u120 (R Z2910 u104 104) 120),(R Z7024 u104 104),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4322 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1248 57),Z5272,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,(R Z6398 u64 64),Z2220,Z2220⟩,⟨Z3206,Z7192,Z3206,Z3206⟩⟩,⟨⟨Z620,(R Z4698 u124 124),Z620,Z620⟩,⟨Z1510,(R (R Z5486 u91 91) u109 109),Z1510,Z1510⟩,⟨(R u112 Z2486 112),Z6732,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3470,Z7425,Z3470,Z3470⟩⟩,⟨⟨Z864,(R Z4848 u78 78),Z864,Z864⟩,⟨Z1729,(R (R Z5765 u109 109) u124 124),Z1729,Z1729⟩,⟨(R u53 Z2725 53),(R Z6850 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3756,(R Z7756 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R Z7820 u104 104),(R u65 Z24 65)⟩,⟨Z940,(R (R Z4877 u78 78) u109 109),Z940,Z940⟩,⟨Z1802,(R Z5861 u124 124),Z1802,Z1802⟩,⟨(R u117 Z2752 117),(R Z6900 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4109 u79 79) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1128,(R (R Z5048 u79 79) u124 124),Z1128,Z1128⟩,⟨Z2029,Z6214,Z2029,Z2029⟩,⟨(R u121 Z2941 121),Z7063,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z466,Z4398,Z466,Z466⟩,⟨Z1339,Z5338,Z1339,Z1339⟩,⟨Z2245,Z6534,Z2245,Z2245⟩,⟨(R u120 Z3292 120),(R Z7264 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z663,(R Z4754 u78 78),Z663,Z663⟩,⟨(R u32 Z1554 32),Z5586,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2581,Z6761,Z2581,Z2581⟩,⟨Z3574,Z7469,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3886,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z4925 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),(R Z6026 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2806,(R Z6926 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z301,Z4190,Z301,Z301⟩,⟨Z1164,(R Z5101 u91 91),Z1164,Z1164⟩,⟨(R Z2131 u109 109),Z6274,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2980 121),(R Z7117 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4506,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1447,(R Z5396 u109 109),Z1447,Z1447⟩,⟨(R u46 Z2354 46),Z6622,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3376,Z7304,Z3376,Z3376⟩⟩,⟨⟨Z711,(R (R Z4791 u78 78) u109 109),Z711,Z711⟩,⟨Z1572,(R (R Z5684 u109 109) u124 124),Z1572,Z1572⟩,⟨Z2639,Z6783,Z2639,Z2639⟩,⟨Z3633,Z7576,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4005 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),(R (R Z4956 u79 79) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1913 117),Z6082,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2848 117),(R Z6976 u104 104),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4266,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1190 32),(R Z5220 u91 91),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2187 u110 110),(R Z6328 u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3073 u64 64),(R Z7171 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4628 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1497,(R Z5462 u91 91),Z1497,Z1497⟩,⟨Z2416,Z6713,Z2416,Z2416⟩,⟨Z3425,(R Z7382 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z729,(R Z4821 u78 78),Z729,Z729⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5726 u109 109),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2675,Z6821,Z2675,Z2675⟩,⟨Z3725,(R Z7666 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4057 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1107,(R Z5003 u79 79),Z1107,Z1107⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6146 u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2918 57),Z7034,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4336 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z5286 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z6418,Z2224,Z2224⟩,⟨Z3211,Z7197,Z3211,Z3211⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4728 u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1514 32),(R Z5498 u91 91),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u112 (R (R Z2501 u104 104) u110 110) 112),Z6739,(R u112 (R (R Z2501 u104 104) u110 110) 112),(R u112 (R (R Z2501 u104 104) u110 110) 112)⟩,⟨Z3488,Z7444,Z3488,Z3488⟩⟩,⟨⟨Z882,(R Z4853 u78 78),Z882,Z882⟩,⟨Z1738,(R Z5787 u124 124),Z1738,Z1738⟩,⟨(R u53 Z2732 53),Z6860,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3780,(R Z7767 u64 64),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3803,(R (R Z7786 u64 64) u104 104),(R u1 Z9 1)⟩,⟨Z899,(R Z4859 u78 78),Z899,Z899⟩,⟨Z1755,Z5805,Z1755,Z1755⟩,⟨(R u117 Z2739 117),Z6875,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4068 u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1116,(R (R Z5013 u79 79) u109 109),Z1116,Z1116⟩,⟨Z1995,Z6172,Z1995,Z1995⟩,⟨(R u121 Z2930 121),Z7043,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4362 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1300 28),(R Z5310 u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2232,(R Z6446 u64 64),Z2232,Z2232⟩,⟨Z3237,(R Z7226 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4739 u78 78) u79 79),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1519,(R (R Z5507 u91 91) u124 124),Z1519,Z1519⟩,⟨(R u112 (R (R Z2506 u104 104) u110 110) 112),Z6745,(R u112 (R (R Z2506 u104 104) u110 110) 112),(R u112 (R (R Z2506 u104 104) u110 110) 112)⟩,⟨Z3498,(R Z7452 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R Z7834 u104 104),(R u65 Z30 65)⟩,⟨Z966,(R (R Z4891 u78 78) u124 124),Z966,Z966⟩,⟨Z1814,Z5962,Z1814,Z1814⟩,⟨(R u53 Z2763 53),Z6907,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z250,Z4126,Z250,Z250⟩,⟨Z1146,(R Z5056 u79 79),Z1146,Z1146⟩,⟨(R (R Z2054 u48 48) u56 56),Z6234,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z2946,Z7073,Z2946,Z2946⟩⟩,⟨⟨(R Z488 u78 78),Z4478,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1353,Z5361,Z1353,Z1353⟩,⟨(R u112 Z2269 112),(R Z6566 u64 64),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3339,Z7284,Z3339,Z3339⟩⟩,⟨⟨(R u46 Z668 46),(R Z4766 u78 78),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R u32 Z1559 32),(R Z5660 u124 124),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2600,Z6769,Z2600,Z2600⟩,⟨Z3587,Z7492,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3978 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4935 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),Z6038,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2821 53),Z6936,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z317,Z4214,Z317,Z317⟩,⟨Z1172,Z5146,Z1172,Z1172⟩,⟨(R u46 Z2154 46),(R Z6292 u64 64),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3002 57),(R Z7136 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z546,(R Z4560 u109 109),Z546,Z546⟩,⟨Z1473,(R (R Z5428 u91 91) u124 124),Z1473,Z1473⟩,⟨(R u46 Z2365 46),Z6646,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3385,Z7329,Z3385,Z3385⟩⟩,⟨⟨Z716,(R (R Z4799 u78 78) u91 91),Z716,Z716⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5706 u124 124),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2649,Z6788,Z2649,Z2649⟩,⟨Z3645,Z7602,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4018 u78 78) u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1076,(R (R Z4964 u79 79) u91 91),Z1076,Z1076⟩,⟨(R u46 Z1935 46),(R Z6100 u64 64),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u120 Z2898 120),Z6998,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z352 4),Z4290,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u120 Z1215 120),Z5256,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2198,Z6350,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7179,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4641 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1502 32),(R Z5472 u91 91),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2421,Z6719,Z2421,Z2421⟩,⟨Z3443,Z7395,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),(R Z4839 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5750 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2696,(R Z6828 u64 64),Z2696,Z2696⟩,⟨Z3735,(R Z7686 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R Z7796 u64 64),(R u1 Z13 1)⟩,⟨Z913,(R (R Z4865 u78 78) u124 124),Z913,Z913⟩,⟨Z1763,Z5816,Z1763,Z1763⟩,⟨(R u117 Z2744 117),Z6885,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4085 u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1120,(R (R Z5026 u79 79) u124 124),Z1120,Z1120⟩,⟨Z2021,Z6194,Z2021,Z2021⟩,⟨(R u121 Z2934 121),(R Z7052 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4367 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1320,(R Z5316 u91 91),Z1320,Z1320⟩,⟨Z2236,Z6466,Z2236,Z2236⟩,⟨Z3255,Z7248,Z3255,Z3255⟩⟩,⟨⟨(R u46 Z656 46),(R (R (R Z4743 u78 78) u79 79) u109 109),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1535,Z5546,Z1535,Z1535⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6751,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3505,Z7456,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R Z4897 u78 78),Z970,Z970⟩,⟨Z1818,Z5974,Z1818,Z1818⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6914,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z270,Z4143,Z270,Z270⟩,⟨Z1156,(R Z5080 u109 109),Z1156,Z1156⟩,⟨(R u57 Z2089 57),Z6246,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2953 57),Z7079,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z493,(R Z4484 u109 109),Z493,Z493⟩,⟨(R u28 Z1396 28),Z5371,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u112 Z2281 112),Z6592,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3353,Z7294,Z3353,Z3353⟩⟩,⟨⟨(R u46 Z672 46),(R Z4773 u78 78),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R u32 Z1563 32),Z5670,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2607,(R Z6773 u104 104),Z2607,Z2607⟩,⟨Z3594,(R Z7511 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3987 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4942 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),Z6046,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6941,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z330,Z4236,Z330,Z330⟩,⟨Z1178,(R Z5190 u124 124),Z1178,Z1178⟩,⟨Z2176,Z6310,Z2176,Z2176⟩,⟨(R u57 Z3013 57),(R Z7144 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4586,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1478,(R (R Z5446 u91 91) u109 109),Z1478,Z1478⟩,⟨(R (R u46 Z2370 46) u48 48),(R Z6664 u104 104),(R (R u46 Z2370 46) u48 48),(R (R u46 Z2370 46) u48 48)⟩,⟨Z3413,(R Z7342 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z720,(R (R (R Z4805 u78 78) u91 91) u109 109),Z720,Z720⟩,⟨(R u32 (R u28 Z1607 28) 32),Z5715,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2661,Z6796,Z2661,Z2661⟩,⟨Z3690,(R Z7620 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4038 u78 78) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1093,(R Z4978 u79 79),Z1093,Z1093⟩,⟨Z1957,Z6110,Z1957,Z1957⟩,⟨(R u120 Z2907 120),(R Z7008 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u68 Z366 68),Z4306,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1229 u96 96),Z5266,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2216,(R Z6378 u104 104),Z2216,Z2216⟩,⟨(R Z3180 u64 64),(R Z7187 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z609,Z4676,Z609,Z609⟩,⟨Z1507,(R (R Z5482 u91 91) u109 109),Z1507,Z1507⟩,⟨(R u112 Z2435 112),Z6728,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3465,Z7408,Z3465,Z3465⟩⟩,⟨⟨(R u65 Z849 65),(R Z4844 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),Z5756,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2721 53),Z6845,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3749,(R Z7742 u104 104),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R Z7806 u104 104),(R u65 Z20 65)⟩,⟨Z917,(R (R Z4873 u78 78) u124 124),Z917,Z917⟩,⟨Z1787,(R (R Z5835 u109 109) u124 124),Z1787,Z1787⟩,⟨(R u117 Z2749 117),Z6892,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4091 u79 79) u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1125,(R (R (R Z5033 u79 79) u109 109) u124 124),Z1125,Z1125⟩,⟨(R Z2026 u104 104),Z6202,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2938 121),Z7059,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z461,Z4386,Z461,Z461⟩,⟨(R Z1336 u92 92),(R (R Z5324 u91 91) u124 124),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2240,(R Z6489 u64 64),Z2240,Z2240⟩,⟨Z3260,Z7258,Z3260,Z3260⟩⟩,⟨⟨Z660,(R (R Z4750 u78 78) u79 79),Z660,Z660⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5565 u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2575,Z6757,Z2575,Z2575⟩,⟨Z3538,(R Z7462 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3883,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R Z4912 u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),(R Z6006 u104 104),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2787 117),Z6922,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4178 u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1161,(R (R Z5094 u91 91) u109 109),Z1161,Z1161⟩,⟨(R u121 Z2119 121),Z6266,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2977 121),Z7110,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z515,Z4496,Z515,Z515⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5391 u109 109),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u46 Z2304 46),(R Z6606 u104 104),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3372,Z7300,Z3372,Z3372⟩⟩,⟨⟨Z708,(R (R Z4784 u78 78) u91 91),Z708,Z708⟩,⟨Z1569,Z5678,Z1569,Z1569⟩,⟨Z2613,Z6779,Z2613,Z2613⟩,⟨Z3615,(R Z7538 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z3992 u78 78) u91 91),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1053 117),(R (R Z4952 u79 79) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1903 117),Z6070,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2845 117),(R Z6958 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4254 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,(R Z5213 u91 91),Z1182,Z1182⟩,⟨(R Z2183 u110 110),Z6322,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z3039 121),(R (R Z7162 u64 64) u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u28 (R u4 Z563 4) 28),(R Z4610 u124 124),(R u28 (R u4 Z563 4) 28),(R u28 (R u4 Z563 4) 28)⟩,⟨Z1487,(R Z5455 u91 91),Z1487,Z1487⟩,⟨Z2413,Z6682,Z2413,Z2413⟩,⟨Z3420,Z7367,Z3420,Z3420⟩⟩,⟨⟨Z724,(R (R Z4812 u78 78) u91 91),Z724,Z724⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5722 u124 124),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2668,Z6809,Z2668,Z2668⟩,⟨Z3716,(R Z7654 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4048 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1103,(R Z5000 u79 79),Z1103,Z1103⟩,⟨(R Z1973 u104 104),Z6130,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R (R Z7026 u64 64) u104 104),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨Z387,(R Z4328 u91 91),Z387,Z387⟩,⟨(R u121 Z1268 121),Z5275,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2221,Z6402,Z2221,Z2221⟩,⟨(R Z3207 u110 110),Z7193,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z621,(R Z4722 u124 124),Z621,Z621⟩,⟨(R u32 Z1511 32),(R (R Z5487 u91 91) u109 109),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u112 Z2487 112),Z6733,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3471,(R Z7428 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z871,(R Z4849 u78 78),Z871,Z871⟩,⟨Z1734,(R Z5766 u109 109),Z1734,Z1734⟩,⟨(R u53 Z2728 53),Z6851,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3757,(R (R Z7758 u64 64) u104 104),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R Z7821 u104 104),(R u65 Z25 65)⟩,⟨Z941,(R (R Z4878 u78 78) u109 109),Z941,Z941⟩,⟨Z1803,(R Z5866 u124 124),Z1803,Z1803⟩,⟨(R u53 Z2758 53),Z6901,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z225,(R (R Z4110 u79 79) u124 124),Z225,Z225⟩,⟨Z1129,(R Z5049 u79 79),Z1129,Z1129⟩,⟨Z2031,Z6222,Z2031,Z2031⟩,⟨(R u121 Z2942 121),Z7065,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z470,(R Z4410 u124 124),Z470,Z470⟩,⟨(R Z1340 u92 92),Z5339,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2264 u48 48),Z6538,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u112 Z3293 112),Z7269,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z664,(R Z4756 u78 78),Z664,Z664⟩,⟨(R u32 Z1555 32),Z5654,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2582,(R Z6763 u64 64),Z2582,Z2582⟩,⟨Z3581,Z7471,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3950,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u28 (R u4 Z987 4) 28),(R Z4926 u79 79),(R u28 (R u4 Z987 4) 28),(R u28 (R u4 Z987 4) 28)⟩,⟨(R u4 Z1836 4),(R Z6028 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2817 53),Z6929,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z302,(R Z4194 u91 91),Z302,Z302⟩,⟨Z1165,Z5113,Z1165,Z1165⟩,⟨Z2136,Z6282,Z2136,Z2136⟩,⟨(R u121 Z2981 121),Z7128,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4520,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1450,(R Z5415 u124 124),Z1450,Z1450⟩,⟨(R u46 Z2355 46),(R Z6626 u64 64),(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨Z3378,(R Z7306 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z712,(R Z4794 u78 78),Z712,Z712⟩,⟨Z1573,(R Z5685 u109 109),Z1573,Z1573⟩,⟨Z2645,Z6784,Z2645,Z2645⟩,⟨Z3635,(R Z7577 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4008 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),(R (R Z4957 u79 79) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1919 u109 109),Z6090,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 Z2890 120),Z6979,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u4 Z345 4),Z4274,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1196 32),(R Z5221 u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2188 u110 110),Z6330,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7173,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4632 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1498,(R (R Z5465 u91 91) u109 109),Z1498,Z1498⟩,⟨Z2417,Z6714,Z2417,Z2417⟩,⟨Z3427,(R Z7385 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z758,(R (R Z4823 u78 78) u124 124),Z758,Z758⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5727 u109 109),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2680,(R Z6823 u104 104),Z2680,Z2680⟩,⟨Z3726,(R Z7672 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4062 u79 79) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1108,(R (R Z5004 u79 79) u109 109),Z1108,Z1108⟩,⟨Z1977,Z6150,Z1977,Z1977⟩,⟨(R u57 Z2921 57),(R Z7035 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4338 u91 91) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R (R Z5289 u109 109) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z6422,Z2225,Z2225⟩,⟨(R Z3232 u64 64),Z7199,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4729,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u32 Z1515 32),(R (R Z5500 u91 91) u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 (R (R Z2502 u104 104) u110 110) 112),Z6740,(R u112 (R (R Z2502 u104 104) u110 110) 112),(R u112 (R (R Z2502 u104 104) u110 110) 112)⟩,⟨Z3489,Z7445,Z3489,Z3489⟩⟩,⟨⟨Z885,(R Z4854 u78 78),Z885,Z885⟩,⟨Z1739,Z5788,Z1739,Z1739⟩,⟨(R u53 Z2735 53),(R Z6862 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3787,(R Z7768 u64 64),Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26950 ok26950)
