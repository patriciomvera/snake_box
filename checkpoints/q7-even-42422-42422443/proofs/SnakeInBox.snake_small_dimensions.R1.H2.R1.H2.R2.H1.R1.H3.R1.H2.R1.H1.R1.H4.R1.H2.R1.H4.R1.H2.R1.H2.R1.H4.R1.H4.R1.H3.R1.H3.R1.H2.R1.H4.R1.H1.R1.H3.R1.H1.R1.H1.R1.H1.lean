import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34138 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309887) (lf 120957285400612) (lf 90117)) (node (lf 11879653543) (lf 126452897726564) (lf 11879653543) (lf 11879653543)) (node (lf 1679437) (lf 1144013269855141940) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 91266109374502) (lf 1941675) (lf 1941675))) (node (node (lf 1646737) (lf 3457393) (lf 972891881070002232) (lf 1646737)) (node (lf 1450033) (lf 126455917625396) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 9372026965513663807564) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419117745) (lf 124809066872900) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10403094675) (lf 16912449541) (lf 10403094675) (lf 10403094675)) (node (lf 1107989973884518550) (lf 139653412798566) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122610245001371) (lf 138546787582052) (lf 122610245001371) (lf 122610245001371)) (node (lf 1693419988264484920) (lf 972886380558991372) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10805747853) (lf 1008918475777507404) (lf 10805747853) (lf 10805747853)) (node (lf 140749837828256) (lf 837765196256067630) (lf 140749837828256) (lf 140749837828256)) (node (lf 811075) (lf 1130491477466808342) (lf 811075) (lf 811075)) (node (lf 3211535) (lf 1153049057888632852) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3178833) (lf 1153018272770555942) (lf 1204359)) (node (lf 3959775243) (lf 1135033558995271782) (lf 3959775243) (lf 3959775243)) (node (lf 130305886822541) (lf 1080966172667183162) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501029) (lf 124809335144496) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403045515) (lf 3219847) (lf 14765719612) (lf 10403045515)) (node (lf 12550840499) (lf 13690896460) (lf 12550840499) (lf 12550840499)) (node (lf 1531287650685304852) (lf 8053882964) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 111830139851395718072385586) (lf 140752723771472) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12147925139) (lf 126452897726508) (lf 12147925139) (lf 12147925139)) (node (lf 33539064487963) (lf 1035926877187244076) (lf 33539064487963) (lf 33539064487963)) (node (lf 1135030266232520908) (lf 1022405085738827788) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 141304224719069) (lf 1153011674090078222) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319065) (lf 117656804573268) (lf 1319065) (lf 1319065)) (node (lf 97926681115941660810297348) (lf 9371927869829187059758) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777063) (lf 124804905009178) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326231) (lf 999920073622405142) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1351813) (lf 3391835) (lf 1153049059096592422) (lf 1351813)) (node (lf 1433647) (lf 12482723884) (lf 1433647) (lf 1433647)) (node (lf 14966907023) (lf 8855446063959214129210) (lf 14966907023) (lf 14966907023)) (node (lf 16175194343) (lf 107758783856700) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961448974183116652550) (lf 11677319173) (lf 140752253861950) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 983124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 8855446079352376918102) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056518695862450) (lf 140752723886174) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825410069) (lf 1135002772535476270) (lf 3825410069) (lf 3825410069)) (node (lf 33539064504365) (lf 1144026463994478636) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 1044959917515800588) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106302) (lf 8560172033800502018062) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88253503491431971867082756) (lf 1008923973335646294) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503909063) (lf 837768493448773684) (lf 15503909063) (lf 15503909063)) (node (lf 62129454227529) (lf 137999447195680) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162407) (lf 1153018272367902752) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335889) (lf 3457381) (lf 990906279042613296) (lf 335889)) (node (lf 105015240155303) (lf 117659421818926) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396716465226405969936) (lf 1135019264605585484) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510795824) (lf 127550328954940) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9731956877) (lf 15033171973) (lf 140751985573968) (lf 9731956877)) (node (lf 12819308711) (lf 138553095848026) (lf 12819308711) (lf 12819308711)) (node (lf 123159866687640) (lf 1035947769116541018) (lf 123159866687640) (lf 123159866687640)) (node (lf 8121147495) (lf 7674584201973245181964) (lf 8121147495) (lf 8121147495))) (node (node (lf 1270046982567772170) (lf 1135006070465789959) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 17114325167) (lf 131948912345132) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474265) (lf 1022405086275698708) (lf 141302345474265) (lf 141302345474265)) (node (lf 3416479) (lf 8560027921910960783380) (lf 3416479) (lf 3416479))) (node (node (lf 127005338427555) (lf 119855828107354) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 8043744285419708792884) (lf 14564335817) (lf 14564335817)) (node (lf 893027) (lf 140754333990944) (lf 893027) (lf 893027)) (node (lf 3424565) (lf 1153049058693939232) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286727) (lf 3195205) (lf 972885282657959972) (lf 286727)) (node (lf 12416524453) (lf 131950455947364) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386380) (lf 9371981916323250487348) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958059) (lf 124809066627110) (lf 1958059) (lf 1958059))) (node (node (lf 7379454317793767374980) (lf 3424627) (lf 1044953873154637880) (lf 7379454317793767374980)) (node (lf 11216124826914660876304) (lf 139650057355316) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107603027) (lf 1080981565829988436) (lf 6107603027) (lf 6107603027)) (node (lf 9445818464107209818288) (lf 140752723673156) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013723795) (lf 17046741118) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423310975000) (lf 16912449656) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9224362949183415074970) (lf 9372026979807314968678) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1007707) (lf 140752253452300) (lf 1007707) (lf 1007707))) (node (node (lf 87971266199692) (lf 1035940073541779532) (lf 87971266199692) (lf 87971266199692)) (node (lf 13356277955) (lf 918829989548884014) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 1022424877619511318) (lf 1859747) (lf 1859747)) (node (lf 3326223) (lf 1153011674626949142) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3342673) (lf 140748628918310) (lf 1335435)) (node (lf 12550758563) (lf 1144040758250029158) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 8265105217603160948794) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389500973) (lf 140754334122032) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624369291) (lf 3441021) (lf 122060555403324) (lf 13624369291)) (node (lf 1466531) (lf 13691027532) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 126451891093588) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007251) (lf 124809469689950) (lf 2007251) (lf 2007251))) (node (node (lf 1252013892092182534) (lf 138547391594540) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 32439015923739) (lf 1144013269854748716) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701911) (lf 1022413881831981068) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548161054703836) (lf 972874286065123342) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1843361) (lf 126452763508820) (lf 1843361) (lf 1843361)) (node (lf 112163609419908) (lf 1080959575597547566) (lf 112163609419908) (lf 112163609419908)) (node (lf 8781695141208057757862) (lf 124809066528794) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178785) (lf 1153022670011826202) (lf 3178785) (lf 3178785)))) (node (node (node (lf 188423) (lf 3539291) (lf 1153022671488221232) (lf 188423)) (node (lf 26941189316623) (lf 14630469676) (lf 26941189316623) (lf 26941189316623)) (node (lf 999913480043151502) (lf 102262635266106) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718439) (lf 114355853721660) (lf 17114718439) (lf 17114718439))) (node (node (lf 783705509597364358) (lf 12080021509) (lf 972891881875308612) (lf 783705509597364358)) (node (lf 101716973625493) (lf 123159664394326) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 1135024762163855446) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131093) (lf 6493893502061884063756) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416393367) (lf 837768495663366196) (lf 12416393367) (lf 12416393367)) (node (lf 1423171021246464044) (lf 981902372551442476) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1585320401457250336) (lf 1022407284896333838) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 17249067261) (lf 1153030365788028942) (lf 17249067261) (lf 17249067261))) (node (node (lf 92370051022980) (lf 1035945571099918422) (lf 92370051022980) (lf 92370051022980)) (node (lf 5436416071) (lf 9371783757939645825076) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642313) (lf 1022431475360464928) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309863) (lf 936836688792485920) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598057) (lf 3408231) (lf 140752253747248) (lf 598057)) (node (lf 131404458762415) (lf 126455514972206) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101206733) (lf 981896877006602316) (lf 15101206733) (lf 15101206733)) (node (lf 141303419363537) (lf 17181925436) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10805715085) (lf 1089636) (lf 17181671640) (lf 10805715085)) (node (lf 12819259559) (lf 131956428636256) (lf 12819259559) (lf 12819259559)) (node (lf 1794139) (lf 9372081016405773746266) (lf 1794139) (lf 1794139)) (node (lf 7986798679) (lf 1153012773467504652) (lf 7986798679) (lf 7986798679))) (node (node (lf 12550627475) (lf 963872583764852794) (lf 12550627475) (lf 12550627475)) (node (lf 12819243169) (lf 1144040757645852716) (lf 12819243169) (lf 12819243169)) (node (lf 141302345474209) (lf 81370504724500) (lf 141302345474209) (lf 141302345474209)) (node (lf 3211529) (lf 1153018271562596372) (lf 3211529) (lf 3211529))) (node (node (lf 1384489) (lf 123154228609120) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 9371909858729212428340) (lf 6107537483) (lf 6107537483)) (node (lf 1007727) (lf 90166597746724) (lf 1007727) (lf 1007727)) (node (lf 3211577) (lf 792723698397610020) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 972891879727824932) (lf 548875)) (node (lf 15637881001) (lf 139646433263621) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849485) (lf 1144013269855305780) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056363) (lf 140748629237798) (lf 2056363) (lf 2056363))) (node (node (lf 1812062219) (lf 3252619) (lf 1153049060304551992) (lf 1812062219)) (node (lf 16174686377) (lf 119859250413626) (lf 16174686377) (lf 16174686377)) (node (lf 14698602707) (lf 1035947767908483156) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 1044959921408114758) (lf 958547) (lf 958547))) (node (node (lf 7748434236364146507923) (lf 98964972404780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515689) (lf 1008901980485435436) (lf 1515689) (lf 1515689)) (node (lf 15101305051) (lf 9372081028500401651824) (lf 15101305051) (lf 15101305051)) (node (lf 2056411) (lf 675618013457858574) (lf 2056411) (lf 2056411))) (node (node (lf 120957017686156) (lf 1080976069815566412) (lf 120957017686156) (lf 120957017686156)) (node (lf 8338874188302428700867) (lf 95665565368366) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 124809066496022) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277077) (lf 1153022669743390742) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3473749) (lf 1153029267886997542) (lf 1597603)) (node (lf 33538393350181) (lf 138547525812344) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027415695) (lf 9371909862027747311674) (lf 14027415695) (lf 14027415695)) (node (lf 16980484301) (lf 1022431476971077688) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 140752387293244) (lf 9887797105876965343236)) (node (lf 1482805) (lf 138552156323916) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 138546787582036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023635) (lf 17181728984) (lf 2023635) (lf 2023635))) (node (node (lf 14429659287) (lf 918829990421299246) (lf 14429659287) (lf 14429659287)) (node (lf 94905178115550791936065562) (lf 102261292744748) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321435) (lf 1022421578413490188) (lf 15101321435) (lf 15101321435)) (node (lf 14093884496544902529118) (lf 1153022669206519822) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 87650737709102135901454371) (lf 8926462036) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217821732469624815622) (lf 8855473078959908634670) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 1022407286104293408) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293473) (lf 1153025968546758682) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1237127) (lf 3408225) (lf 140749300006960) (lf 1237127)) (node (lf 61026049777679) (lf 16107044908) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978770662473870) (lf 1135009369001230394) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718383) (lf 15235481660) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473615) (lf 13691297868) (lf 1153049061109858372) (lf 3288473615)) (node (lf 828761849185206420) (lf 14362280022) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061571222) (lf 1008926170010091610) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566517) (lf 1153002877862707212) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877013) (lf 1008905281503756340) (lf 14563877013) (lf 14563877013)) (node (lf 1564859) (lf 119853479051308) (lf 1564859) (lf 1564859)) (node (lf 141302345490653) (lf 124804099702798) (lf 141302345490653) (lf 141302345490653)) (node (lf 17249050849) (lf 140751985033230) (lf 17249050849) (lf 17249050849))) (node (node (lf 1368103) (lf 1144031962157006934) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 8486421107193269551156) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404841) (lf 138003206111264) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457325) (lf 1153025968949411872) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384583) (lf 3359083) (lf 118759604322360) (lf 1384583)) (node (lf 105015105904783) (lf 139649654702126) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948553) (lf 1035940071327170636) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 124809066823742) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14027071633) (lf 15435874311) (lf 14027071633) (lf 14027071633)) (node (lf 16577454247) (lf 15435874404) (lf 16577454247) (lf 16577454247)) (node (lf 12765696389844703002650) (lf 9371981940512506298464) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16577781975) (lf 1153018271025725452) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 1080966174076698682) (lf 14698373275) (lf 14698373275)) (node (lf 17248493745) (lf 1144052852273938476) (lf 17248493745) (lf 17248493745)) (node (lf 8302034753247350751392) (lf 1022431474555158548) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326217) (lf 936830091722719252) (lf 3326217) (lf 3326217))) (node (node (lf 7046766631) (lf 1035951066443415559) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 9371927873127721943092) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 1022431475628900388) (lf 811051) (lf 811051)) (node (lf 3326265) (lf 1153018272636338212) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1153049058962374692) (lf 1204357)) (node (lf 3959791659) (lf 1080990363332509798) (lf 3959791659) (lf 3959791659)) (node (lf 130306960662733) (lf 918836585276473402) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194661) (lf 124806381404208) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597722763) (lf 3449251) (lf 118761215098940) (lf 9597722763)) (node (lf 3959857203) (lf 131953878499386) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1035951066443415636) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 138003474939984) (lf 974899) (lf 974899))) (node (node (lf 10182836929063844724740) (lf 112159112134700) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 98961684070444) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 1022395190134030348) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347516) (lf 6493974567954688507918) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 158336117121048) (lf 1144026464464650316) (lf 158336117121048) (lf 158336117121048)) (node (lf 55530505183301) (lf 9371909855430677545006) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 1022405086678351898) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211543) (lf 8560172038198548529174) (lf 3211543) (lf 3211543)))) (node (node (node (lf 303109) (lf 3424599) (lf 120960775929894) (lf 303109)) (node (lf 90673421238059478307651620) (lf 1144052852273938439) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966988943) (lf 981886981401952314) (lf 14966988943) (lf 14966988943)) (node (lf 7584210991) (lf 1130525564609478712) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758505101) (lf 3473791) (lf 1153035866567475262) (lf 13758505101)) (node (lf 33538930286629) (lf 15033172052) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 981902373222563926) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056371) (lf 127558584336488) (lf 2056371) (lf 2056371))) (node (node (lf 1677910037) (lf 95666437914670) (lf 1677910037) (lf 1677910037)) (node (lf 1126004372998078618) (lf 112156897542188) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699612375) (lf 1130517865075179532) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457101795695841518534718) (lf 140747018305550) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013887651) (lf 139646903238740) (lf 12013887651) (lf 12013887651)) (node (lf 127008023060679) (lf 1135002771931463726) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243881) (lf 1022418281220735008) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195173) (lf 1153043560733065242) (lf 3195173) (lf 3195173)))) (node (node (node (lf 139271) (lf 3514795) (lf 8560172052492199690288) (lf 139271)) (node (lf 91277957943849737030778894) (lf 98967723868206) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750395921) (lf 1008918473160163404) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722499121) (lf 16846127164) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5435957261) (lf 14362386518) (lf 140751985492038) (lf 5435957261)) (node (lf 1098977826827436180) (lf 14630551642) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622509769) (lf 1035947767908565082) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549813) (lf 720652910220017676) (lf 16980549813) (lf 16980549813))) (node (node (lf 7969822190145161576596) (lf 1035926879268028468) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2089151) (lf 1080987063388209196) (lf 2089151) (lf 2089151)) (node (lf 123710025179297) (lf 124809066430478) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195139) (lf 1153009475469443092) (lf 3195139) (lf 3195139))) (node (node (lf 10847144907794660253702) (lf 1035947769988956250) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638012103) (lf 1035926877187506228) (lf 15638012103) (lf 15638012103)) (node (lf 128108541313192) (lf 1130525562998865952) (lf 128108541313192) (lf 128108541313192)) (node (lf 3211569) (lf 120960775880736) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384581) (lf 3285391) (lf 1153025970560024632) (lf 1384581)) (node (lf 8781442908838841073806) (lf 117659824472116) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178579145) (lf 8855473095452583051340) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 1044959920871243838) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812111379) (lf 16107044871) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974287270054) (lf 17046683748) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610379350219) (lf 126451891093604) (lf 122610379350219) (lf 122610379350219)) (node (lf 1693419988264583272) (lf 1044912086343712780) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14832378011) (lf 112159112200268) (lf 14832378011) (lf 14832378011)) (node (lf 140750240546992) (lf 9297969756748374245422) (lf 140750240546992) (lf 140750240546992)) (node (lf 9445746396616225063072) (lf 1130525562193559572) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3260685) (lf 1153025968144105492) (lf 3260685) (lf 3260685))) (node (node (lf 3825606697) (lf 1135030260326170720) (lf 3825606697) (lf 3825606697)) (node (lf 1794251) (lf 9371954894725486215220) (lf 1794251) (lf 1794251)) (node (lf 1958125) (lf 1044959919126413348) (lf 1958125) (lf 1958125)) (node (lf 3473723) (lf 1153022670682914852) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 999889283538452516) (lf 155653)) (node (lf 12416524455) (lf 131948912345093) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 8855473082258443518004) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958115) (lf 1022424878693253158) (lf 1958115) (lf 1958115))) (node (node (lf 1384601) (lf 3482023) (lf 1153035866164822072) (lf 1384601)) (node (lf 62125695688749) (lf 131953475846196) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609772716176) (lf 1135019264605880396) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9445818464107210014928) (lf 124809335308356) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013707411) (lf 16912523388) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 16107110512) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 139646433427556) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1693419988130267192) (lf 120960775716876) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 14832378005) (lf 112159112331340) (lf 14832378005) (lf 14832378005)) (node (lf 1597507) (lf 9371783754641110941742) (lf 1597507) (lf 1597507)) (node (lf 811043) (lf 1022418280549646358) (lf 811043) (lf 811043)) (node (lf 3244303) (lf 972865490508840982) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3211601) (lf 972878685722312742) (lf 1335431)) (node (lf 11745452195) (lf 1144040757645852677) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132676) (lf 102262635135034) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693645) (lf 1022439173015715888) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476787339) (lf 3375485) (lf 122060286967868) (lf 11476787339)) (node (lf 12148170915) (lf 117661435084876) (lf 12148170915) (lf 12148170915)) (node (lf 12544308434414017740820) (lf 138546787418196) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023669) (lf 140754334384208) (lf 2023669) (lf 2023669))) (node (node (lf 12147957909) (lf 131948911886343) (lf 12147957909) (lf 12147957909)) (node (lf 34638576115755) (lf 1080962874132037676) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826911) (lf 1130491476795719692) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975724) (lf 7305658328797149446158) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15100813465) (lf 119855827861588) (lf 15100813465) (lf 15100813465)) (node (lf 918844288368394372) (lf 1008901980754280494) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 1022424877887946778) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162395) (lf 140752253534230) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1613957) (lf 3440987) (lf 828759092486406192) (lf 1613957)) (node (lf 34637904994347) (lf 13690830892) (lf 34637904994347) (lf 34637904994347)) (node (lf 16040648847) (lf 9298167921729048674362) (lf 16040648847) (lf 16040648847)) (node (lf 17114734831) (lf 124807723647036) (lf 17114734831) (lf 17114734831))) (node (node (lf 1215997189231337478) (lf 11678031918) (lf 1153043563148984382) (lf 1215997189231337478)) (node (lf 93091568025196665124454420) (lf 16912449620) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 9298167937122211463254) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 140754334498910) (lf 2007157) (lf 2007157))) (node (node (lf 3825475609) (lf 1135002772669693998) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 131948912214060) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332689952801) (lf 140752723214348) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881521099197104318) (lf 1153029266276384782) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88255274378863047984037892) (lf 117656670470230) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 8855274923874838855732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227497) (lf 1022421579755667488) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211559) (lf 972878685319659552) (lf 3211559) (lf 3211559)))) (node (node (node (lf 598033) (lf 3506533) (lf 1153035865627951152) (lf 598033)) (node (lf 97318524477583) (lf 119858445107246) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716473473078722576) (lf 1144026463994544204) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488242360368) (lf 127558583386172) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805715087) (lf 15033475168) (lf 1153049061915164752) (lf 10805715087)) (node (lf 12819308695) (lf 139652607492186) (lf 12819308695) (lf 12819308695)) (node (lf 119311374549144) (lf 9371981937213971415130) (lf 119311374549144) (lf 119311374549144)) (node (lf 8121147479) (lf 972867688861040652) (lf 8121147479) (lf 8121147479))) (node (node (lf 1270064574753816586) (lf 1144013270325116980) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12819308721) (lf 139646433263660) (lf 12819308721) (lf 12819308721)) (node (lf 123709890961569) (lf 1130491477332590612) (lf 123709890961569) (lf 123709890961569)) (node (lf 3514795) (lf 1153011674492731412) (lf 3514795) (lf 3514795))) (node (node (lf 15503515811) (lf 1135026961925505114) (lf 15503515811) (lf 15503515811)) (node (lf 15638077641) (lf 8265105214304626065460) (lf 15638077641) (lf 15638077641)) (node (lf 893003) (lf 1022408385884373028) (lf 893003) (lf 893003)) (node (lf 3473717) (lf 972868789983297572) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548871) (lf 3293509) (lf 8560172045895129923620) (lf 548871)) (node (lf 15637749925) (lf 8926462052) (lf 15637749925) (lf 15637749925)) (node (lf 12249124496039062568972) (lf 1080962874669400116) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859787) (lf 124809335062566) (lf 1859787) (lf 1859787))) (node (node (lf 1006739467) (lf 3473779) (lf 140751985377336) (lf 1006739467)) (node (lf 11879702697) (lf 112162668904506) (lf 11879702697) (lf 11879702697)) (node (lf 5704933443) (lf 117655797940308) (lf 5704933443) (lf 5704933443)) (node (lf 9445818464106941382832) (lf 124809066889286) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14161207443) (lf 17046683655) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058262794264) (lf 17046683768) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9224371956382669815962) (lf 1135033558257041510) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007675) (lf 1153043559793541132) (lf 1007675) (lf 1007675))) (node (node (lf 120957017735316) (lf 1080976068271767557) (lf 120957017735316) (lf 120957017735316)) (node (lf 14161584323) (lf 9298077843139431333934) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 1022425977131155478) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178773) (lf 1153012774138593302) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3375445) (lf 990896382766727206) (lf 1597579)) (node (lf 12550758539) (lf 1135039056553410672) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 8855401027962940342330) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 101161714024504) (lf 7315497005) (lf 7315497005))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 127558113624124) (lf 7453250302387237781643)) (node (lf 1466515) (lf 126457528238156) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 1144040757645852756) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 138003609223262) (lf 2007219) (lf 2007219))) (node (node (lf 10256777027746147745798) (lf 138546786959367) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124558541550665770) (lf 918836583665713196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364451415) (lf 1022418279878557708) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089087) (lf 990888684574605326) (lf 2089087) (lf 2089087))) (node (node (lf 15100813465) (lf 126452897726548) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 95665565499438) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 138003206062106) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211553) (lf 855768595756974106) (lf 3211553) (lf 3211553)))) (node (node (node (lf 319495) (lf 3318163) (lf 118759067451440) (lf 319495)) (node (lf 34637904994319) (lf 15033172012) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071971074081079438) (lf 1135009369001066554) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1958119) (lf 124808529051708) (lf 1958119) (lf 1958119))) (node (node (lf 1187857) (lf 12080685108) (lf 120960776175684) (lf 1187857)) (node (lf 134702591025317) (lf 14362116182) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 9298194958719975735382) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131061) (lf 7674485122781442850828) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563877015) (lf 918833288956182580) (lf 14563877015) (lf 14563877015)) (node (lf 1564735) (lf 117654455762988) (lf 1564735) (lf 1564735)) (node (lf 193520556703776) (lf 1022408384407977998) (lf 193520556703776) (lf 193520556703776)) (node (lf 17249067249) (lf 1153035863346249742) (lf 17249067249) (lf 17249067249))) (node (node (lf 810740302977712260) (lf 1080981567373705302) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047028807) (lf 918833285667848244) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642281) (lf 1130517866417356832) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326247) (lf 118757993709600) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760605869320014184452) (lf 3424615) (lf 1153043562209460272) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 131953073193006) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948557) (lf 9371927886321861476428) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363505) (lf 1022424880303865918) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879456909) (lf 1106020) (lf 1044957173837004894) (lf 11879456909)) (node (lf 12819259543) (lf 15033368672) (lf 12819259543) (lf 12819259543)) (node (lf 52232909840411) (lf 1035951066443448416) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114783975) (lf 972874285930905612) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698111123) (lf 981886982274367546) (lf 14698111123) (lf 14698111123)) (node (lf 17248542897) (lf 1144046255204073516) (lf 17248542897) (lf 17248542897)) (node (lf 141302345441489) (lf 124804502355988) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227913) (lf 7674674278363839266836) (lf 3227913) (lf 3227913))) (node (node (lf 2751782949) (lf 123152013983751) (lf 2751782949) (lf 2751782949)) (node (lf 6107521091) (lf 8265123228703135580212) (lf 6107521091) (lf 6107521091)) (node (lf 909387) (lf 124805576097828) (lf 909387) (lf 909387)) (node (lf 3227961) (lf 972874287541518372) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 999917875538673700) (lf 286739)) (node (lf 8560118009301034123428) (lf 139646903238756) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121510062301381) (lf 9372080995515052818484) (lf 121510062301381) (lf 121510062301381)) (node (lf 1663147) (lf 140754334040102) (lf 1663147) (lf 1663147))) (node (node (lf 5033287691) (lf 3375481) (lf 1044942872669356092) (lf 5033287691)) (node (lf 16174686353) (lf 123157785346106) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 119854821228628) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 124809066971216) (lf 958515) (lf 958515))) (node (node (lf 1220629) (lf 98959536521223) (lf 1220629) (lf 1220629)) (node (lf 1515673) (lf 1135002771930857516) (lf 1515673) (lf 1515673)) (node (lf 139103053766861) (lf 1144052852273938552) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056379) (lf 7305586271203111387150) (lf 2056379) (lf 2056379))) (node (node (lf 1318945) (lf 112159112495180) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1135002771931168814) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 124809334931478) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293461) (lf 855766396733718550) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 972886382303821862) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 139646903238776) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966988999) (lf 8265123232001670463546) (lf 14966988999) (lf 14966988999)) (node (lf 1957999) (lf 1130517868027969592) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 140753058463804) (lf 9887797121270128132100)) (node (lf 33538930286643) (lf 139651667968076) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104419007622332438) (lf 139646433427540) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023603) (lf 17181925592) (lf 2023603) (lf 2023603))) (node (node (lf 14429642899) (lf 95666437783598) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124557991190806554) (lf 102262634922028) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101321431) (lf 1022424876948422668) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529086) (lf 855761998687207438) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11208532131) (lf 9060679764) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504384708614) (lf 1035923579860729902) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500755045) (lf 1022408385615937568) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326241) (lf 120960775831578) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1368199) (lf 3440993) (lf 990896383437815856) (lf 1368199)) (node (lf 91277957943850287122169894) (lf 983084) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 1144016568390189114) (lf 1712209) (lf 1712209)) (node (lf 1958063) (lf 16846094396) (lf 1958063) (lf 1958063))) (node (node (lf 5435957263) (lf 13691314252) (lf 972891882009526342) (lf 5435957263)) (node (lf 1098979476296319140) (lf 138552827412566) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076770979996205891734) (lf 8486511200076538052698) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564565) (lf 1153003977374351372) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416458905) (lf 1008905281637974068) (lf 12416458905) (lf 12416458905)) (node (lf 12819325103) (lf 1080983764853276716) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 1022424877082640398) (lf 123710025212065) (lf 123710025212065)) (node (lf 17248952545) (lf 140752253468686) (lf 17248952545) (lf 17248952545))) (node (node (lf 10846892702916925472774) (lf 1008926172358901850) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13490512069) (lf 9371864822732938641460) (lf 13490512069) (lf 13490512069)) (node (lf 131957033582792) (lf 124809335013408) (lf 131957033582792) (lf 131957033582792)) (node (lf 3522861) (lf 1153029267484344352) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646727) (lf 3391851) (lf 120958627577912) (lf 1646727)) (node (lf 131404458745999) (lf 102266661453876) (lf 131404458745999) (lf 131404458745999)) (node (lf 16175079633) (lf 1080976068271964236) (lf 16175079633) (lf 16175079633)) (node (lf 132507057856689) (lf 138003206357054) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14027202705) (lf 15436144742) (lf 14027202705) (lf 14027202705)) (node (lf 16577454231) (lf 16107044964) (lf 16577454231) (lf 16577454231)) (node (lf 12765696389844702937114) (lf 9298240000213807661152) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2023655) (lf 1153022669072302092) (lf 2023655) (lf 2023655))) (node (node (lf 981886983751221386) (lf 1080966172666970119) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 17248493729) (lf 8264952088618760306734) (lf 17248493729) (lf 17248493729)) (node (lf 9445746397716005191840) (lf 1130517865612050452) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178765) (lf 118757188403220) (lf 3178765) (lf 3178765))) (node (node (lf 3288670245) (lf 1080987063388209157) (lf 3288670245) (lf 3288670245)) (node (lf 14698520779) (lf 1008905279289163828) (lf 14698520779) (lf 14698520779)) (node (lf 1007659) (lf 124809066610724) (lf 1007659) (lf 1007659)) (node (lf 3359035) (lf 828752495416639524) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 6789194543922755797030) (lf 1335429)) (node (lf 3959808043) (lf 1080990363466727526) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301325) (lf 918836586618650682) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389533805) (lf 1022424879364341808) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403029131) (lf 3473785) (lf 120960238354492) (lf 10403029131)) (node (lf 3959840803) (lf 12483231802) (lf 3959840803) (lf 3959840803)) (node (lf 981902380672499858) (lf 1144037459110920276) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 811091) (lf 1022439175163199568) (lf 811091) (lf 811091))) (node (node (lf 10182981044251920580612) (lf 8926167084) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638710399027) (lf 981883680853491756) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101305037) (lf 1022398488668962828) (lf 15101305037) (lf 15101305037)) (node (lf 1711436586065756220) (lf 7674566188674247294990) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 158336117121040) (lf 1144026463994478599) (lf 158336117121040) (lf 158336117121040)) (node (lf 55531042054213) (lf 8265123225404600696878) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 1130491477735243802) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227927) (lf 1153030366324899862) (lf 3227927) (lf 3227927)))) (node (node (node (lf 565253) (lf 3473751) (lf 999917875672891430) (lf 565253)) (node (lf 90673421184014633310388236) (lf 1144052852877934716) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040730767) (lf 9298140900131284402234) (lf 16040730767) (lf 16040730767)) (node (lf 8523735143) (lf 1044959920468590648) (lf 8523735143) (lf 8523735143))) (node (node (lf 918813498284261508) (lf 3506559) (lf 120960776126526) (lf 918813498284261508)) (node (lf 33538930286613) (lf 819284) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881991) (lf 981902374564741206) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859795) (lf 17181728988) (lf 1859795) (lf 1859795))) (node (node (lf 2214797335) (lf 1080959577006932014) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998013082) (lf 1080976068271767596) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17114587355) (lf 124809066414092) (lf 17114587355) (lf 17114587355)) (node (lf 141304358887647) (lf 990896381156114446) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8338730055520019054755) (lf 139646433132551) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430036163) (lf 1144009971320422446) (lf 14430036163) (lf 14430036163)) (node (lf 66527500755017) (lf 1130504672277626912) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227941) (lf 1153011675298037792) (lf 3227941) (lf 3227941)))) (node (node (node (lf 204807) (lf 3375461) (lf 1153029268558086192) (lf 204807)) (node (lf 97318524510375) (lf 102266258800686) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192777) (lf 112156897607756) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 122052435230780) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288604689) (lf 14362402902) (lf 120960776274000) (lf 3288604689)) (node (lf 1098979476296204436) (lf 126458467762266) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709622509721) (lf 1080983764853358682) (lf 123709622509721) (lf 123709622509721)) (node (lf 16913440948) (lf 7674566187574735667212) (lf 16913440948) (lf 16913440948))) (node (node (lf 1269787) (lf 1035926877187244039) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 1135030259721961516) (lf 17114325167) (lf 17114325167)) (node (lf 141302345490641) (lf 124809334865934) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227907) (lf 6493992585651732906004) (lf 3227907) (lf 3227907))) (node (node (lf 11745435815) (lf 1035947770123173978) (lf 11745435815) (lf 11745435815)) (node (lf 14027399365) (lf 1080962874132299828) (lf 14027399365) (lf 14027399365)) (node (lf 1080992019110232232) (lf 1044959918857977888) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3244337) (lf 999917875270238240) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646725) (lf 3375473) (lf 972885284000137272) (lf 1646725)) (node (lf 8781505959783715651726) (lf 119858847760436) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353741) (lf 1035940072535146572) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419314385) (lf 140750239850558) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3422724115) (lf 16107233392) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974287270038) (lf 131956831289446) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610379350171) (lf 1135033558256894052) (lf 122610379350171) (lf 122610379350171)) (node (lf 13872496543863466164280) (lf 140746884087820) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10403094669) (lf 963882479503720524) (lf 10403094669) (lf 10403094669)) (node (lf 140750240546976) (lf 9371756733043346669614) (lf 140750240546976) (lf 140750240546976)) (node (lf 1859683) (lf 1044959918052671508) (lf 1859683) (lf 1859683)) (node (lf 3293453) (lf 999917874464931860) (lf 3293453) (lf 3293453))) (node (node (lf 7046832169) (lf 1144037459580928096) (lf 7046832169) (lf 7046832169)) (node (lf 1663115) (lf 1035926877187637300) (lf 1663115) (lf 1663115)) (node (lf 1941731) (lf 140752723410980) (lf 1941731) (lf 1941731)) (node (lf 3506491) (lf 882795691481989156) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 140748494700580) (lf 90119)) (node (lf 15637749927) (lf 131950321729636) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 1035926878395613236) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056431) (lf 1022425978204897318) (lf 2056431) (lf 2056431))) (node (node (lf 1646745) (lf 3359091) (lf 120960776077368) (lf 1646745)) (node (lf 11215841098488869093392) (lf 12080578612) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 1144026463994839116) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014896) (lf 1022439174357893188) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14161191059) (lf 16912449543) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119913) (lf 138554572243056) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029675162) (lf 1144052852273938532) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1024123) (lf 1044953870201847820) (lf 1024123) (lf 1024123))) (node (node (lf 14832377997) (lf 112159246549068) (lf 14832377997) (lf 14832377997)) (node (lf 4765294659) (lf 8265060175009817395246) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 82470016352278) (lf 1892579) (lf 1892579)) (node (lf 3260687) (lf 990879889018322966) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3244369) (lf 8560118003799113007142) (lf 1597575)) (node (lf 12550791339) (lf 1144040758115811430) (lf 12550791339) (lf 12550791339)) (node (lf 8117504253868195217548) (lf 1135009369000935482) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693613) (lf 1044959919931719728) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624270987) (lf 3391869) (lf 127557845188668) (lf 13624270987)) (node (lf 12148170899) (lf 119860458373196) (lf 12148170899) (lf 12148170899)) (node (lf 1531287650685190164) (lf 139646433263700) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2056437) (lf 15235514584) (lf 2056437) (lf 2056437))) (node (node (lf 810731505810817156) (lf 8926461996) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638576115739) (lf 98964099989548) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690034775) (lf 1022407284762116108) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153060609606975708) (lf 990883187016384526) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319057) (lf 8926298196) (lf 1319057) (lf 1319057)) (node (lf 109964384813188) (lf 9298167915131978907694) (lf 109964384813188) (lf 109964384813188)) (node (lf 9076870068535266394310) (lf 1022431474957811738) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195163) (lf 1153009475872096282) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3473755) (lf 972878686393401392) (lf 1105927)) (node (lf 26941189349391) (lf 688172) (lf 26941189349391) (lf 26941189349391)) (node (lf 16040845455) (lf 1035930175722520634) (lf 16040845455) (lf 16040845455)) (node (lf 1974511) (lf 108858295500860) (lf 1974511) (lf 1974511))) (node (node (lf 11745239183) (lf 11677319175) (lf 1153049060707205182) (lf 11745239183)) (node (lf 101716973740197) (lf 17046683732) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631447) (lf 1035945568885309526) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389599349) (lf 140753059471464) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893333) (lf 1144009971790233646) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860077) (lf 8053751852) (lf 68723570860077) (lf 68723570860077)) (node (lf 193520556818512) (lf 1022405085873045518) (lf 193520556818512) (lf 193520556818512)) (node (lf 9408965512754617893054) (lf 972886380693209102) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414891845003001860) (lf 117656804687958) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 837768494790950964) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 1022424878290599968) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227943) (lf 1153022670414479392) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335897) (lf 3539301) (lf 120960776011824) (lf 335897)) (node (lf 131403519221927) (lf 123156980039726) (lf 131403519221927) (lf 131403519221927)) (node (lf 101553901350691461164236816) (lf 981896875664425036) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312604388730732592) (lf 17180680252) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879456911) (lf 15033171975) (lf 122060556402782) (lf 11879456911)) (node (lf 12416508055) (lf 15033204832) (lf 12416508055) (lf 12416508055)) (node (lf 1008925627905540248) (lf 9372026973210245202010) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523800679) (lf 8191093036038052151308) (lf 8523800679) (lf 8523800679))) (node (node (lf 1270064576834265106) (lf 918836587491065914) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12819308705) (lf 1080990361923141676) (lf 12819308705) (lf 12819308705)) (node (lf 141302345474257) (lf 1022407285298987028) (lf 141302345474257) (lf 141302345474257)) (node (lf 3383707) (lf 6789194534027151147028) (lf 3383707) (lf 3383707))) (node (node (lf 15503581351) (lf 1144034161046044762) (lf 15503581351) (lf 15503581351)) (node (lf 15638143177) (lf 8486466143189543338036) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 1022413883442593828) (lf 892971) (lf 892971)) (node (lf 3522869) (lf 1153012775078117412) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 1153029267752779812) (lf 155659)) (node (lf 12416589993) (lf 9060679780) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082829) (lf 9372026952319524274228) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859755) (lf 1022439172344627238) (lf 1859755) (lf 1859755))) (node (node (lf 1812045835) (lf 3506547) (lf 140752253812792) (lf 1812045835)) (node (lf 11879702673) (lf 12482936890) (lf 11879702673) (lf 11879702673)) (node (lf 5704933395) (lf 1135024762163740756) (lf 5704933395) (lf 5704933395)) (node (lf 9445818463007429755056) (lf 124809335324742) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12013756563) (lf 17046757502) (lf 12013756563) (lf 12013756563)) (node (lf 1515701) (lf 139654889193596) (lf 1515701) (lf 1515701)) (node (lf 123709890977997) (lf 1144040757646000230) (lf 123709890977997) (lf 123709890977997)) (node (lf 2072827) (lf 1153049057351761932) (lf 2072827) (lf 2072827))) (node (node (lf 120957017735308) (lf 1080976069681348684) (lf 120957017735308) (lf 120957017735308)) (node (lf 14161600707) (lf 9371864819434403758126) (lf 14161600707) (lf 14161600707)) (node (lf 64328208785445) (lf 1022431474689376278) (lf 64328208785445) (lf 64328208785445)) (node (lf 3195157) (lf 1153018271696814102) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3391829) (lf 1153025969352065062) (lf 1335443)) (node (lf 837765199679471754) (lf 1144046255673950320) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854109071898083468) (lf 963872582892437562) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980517101) (lf 124806918275128) (lf 16980517101) (lf 16980517101))) (node (node (lf 1155085) (lf 3506557) (lf 17181671484) (lf 1155085)) (node (lf 12550824099) (lf 131955086458956) (lf 12550824099) (lf 12550824099)) (node (lf 12618104422856248672326) (lf 131949449314388) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056439) (lf 127558584303720) (lf 2056439) (lf 2056439))) (node (node (lf 1252047977019793414) (lf 139646903238700) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 94905178124558541550665754) (lf 102260219002924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1576312652513886294) (lf 76972458213388) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 69826975096895) (lf 1153018271159943182) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1335331) (lf 131950321729620) (lf 1335331) (lf 1335331)) (node (lf 12027664485213765386246) (lf 1135002771931299886) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870067985174806694) (lf 138003474497562) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244321) (lf 120956614311962) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3342687) (lf 120958090706992) (lf 581639)) (node (lf 25841409253391) (lf 819244) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978771065159822) (lf 1144016568390025274) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040911023) (lf 138002668585020) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973581) (lf 12483338298) (lf 1044953873959944260) (lf 1140973581)) (node (lf 134702591025301) (lf 126458199326806) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 9372026971011221946454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566565) (lf 1152999579327774732) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780629) (lf 98964972666932) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705583) (lf 1144031961552699436) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025212121) (lf 1022413881966198798) (lf 123710025212121) (lf 123710025212121)) (node (lf 17249067233) (lf 120960775733262) (lf 17249067233) (lf 17249067233))) (node (node (lf 98967120789636) (lf 117656804851798) (lf 98967120789636) (lf 98967120789636)) (node (lf 5436416069) (lf 8265060178308352278580) (lf 5436416069) (lf 5436416069)) (node (lf 108807456308923179341512744) (lf 118757994029088) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375405) (lf 120957016965152) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1187975) (lf 3457383) (lf 1153049059767681072) (lf 1187975)) (node (lf 105015105904807) (lf 11677925422) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027432081) (lf 8486511192379956658252) (lf 14027432081) (lf 14027432081)) (node (lf 132507191877809) (lf 1022431477373730878) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940557) (lf 15435874309) (lf 140752388292702) (lf 14026940557)) (node (lf 12013854871) (lf 138553498501216) (lf 12013854871) (lf 12013854871)) (node (lf 50033349713947) (lf 1080987063388242016) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114783959) (lf 8191147079233580695564) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627467) (lf 102263507681338) (lf 12550627467) (lf 12550627467)) (node (lf 17248542881) (lf 138546787581996) (lf 17248542881) (lf 17248542881)) (node (lf 123709622460577) (lf 1130507970007253012) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260681) (lf 972878684514353172) (lf 3260681) (lf 3260681))) (node (node (lf 3288670247) (lf 123154362826848) (lf 3288670247) (lf 3288670247)) (node (lf 6107521035) (lf 8855419039062914973748) (lf 6107521035) (lf 6107521035)) (node (lf 909355) (lf 1022424878559035428) (lf 909355) (lf 909355)) (node (lf 3277113) (lf 8191147092427720228900) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 140751985213476) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 139646433263623) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 918836584202731578) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023323630321834) (lf 1022418282294476848) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2885902347) (lf 3408249) (lf 140750642249788) (lf 2885902347)) (node (lf 1080961229026295952) (lf 12483067962) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134419) (lf 1144034160575987796) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 138003206504528) (lf 974947) (lf 974947))) (node (node (lf 46732801122323) (lf 102263507337260) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416622761) (lf 1144009971319816236) (lf 12416622761) (lf 12416622761)) (node (lf 14832853197) (lf 16845135932) (lf 14832853197) (lf 14832853197)) (node (lf 2072701) (lf 1153003977508569102) (lf 2072701) (lf 2072701))) (node (node (lf 158331889188880) (lf 112159246712908) (lf 158331889188880) (lf 158331889188880)) (node (lf 55531042021443) (lf 1144009971320127534) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 1130525562327777302) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 140747555176470) (lf 3326229) (lf 3326229)))) (node (node (node (lf 106501) (lf 3359063) (lf 1153030367398641702) (lf 106501)) (node (lf 33538393350157) (lf 139647037456504) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027382927) (lf 981886980059775034) (lf 14027382927) (lf 14027382927)) (node (lf 7584211047) (lf 124809066774584) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887797121270329483268) (lf 3408255) (lf 1153029269497610302) (lf 9887797121270329483268)) (node (lf 31339638579221) (lf 14362001492) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110882003) (lf 1144052852273938516) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056419) (lf 124809469722718) (lf 2056419) (lf 2056419))) (node (node (lf 963853893275631750) (lf 95666572001326) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911211163) (lf 1144016568389681196) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114603743) (lf 1022425976460066828) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902398014) (lf 118756785750030) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11476967587) (lf 138547391594580) (lf 11476967587) (lf 11476967587)) (node (lf 14430052551) (lf 9371981913024715604014) (lf 14430052551) (lf 14430052551)) (node (lf 66528037642343) (lf 1022413883174158368) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359011) (lf 1044953871141371930) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1630343) (lf 3473761) (lf 1153025970023153712) (lf 1630343)) (node (lf 91277957880799342247591950) (lf 16912449580) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 53331750395977) (lf 9372080998813587701818) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 14764761148) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 1089620) (lf 999917877820375110) (lf 2214731789)) (node (lf 1098979476296319124) (lf 139652339056726) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061472918) (lf 8855446081551400173658) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564533) (lf 1153006176397639692) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563942553) (lf 98964972798004) (lf 14563942553) (lf 14563942553)) (node (lf 17114325179) (lf 119854821228588) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179345) (lf 1022425976594284558) (lf 123710025179345) (lf 123710025179345)) (node (lf 1157564759124345056) (lf 1153049057485979662) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 88859811084653856798556166) (lf 119855693725786) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 1008905279020630068) (lf 14027399367) (lf 14027399367)) (node (lf 131957033582760) (lf 138003474546720) (lf 131957033582760) (lf 131957033582760)) (node (lf 3457327) (lf 1153030366995988512) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187973) (lf 3457387) (lf 999900278654730296) (lf 1187973)) (node (lf 7010555477762724118670) (lf 112162266251316) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206673) (lf 112158239916108) (lf 15101206673) (lf 15101206673)) (node (lf 141303419347153) (lf 138003474792510) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1204243) (lf 16107044869) (lf 1204243) (lf 1204243)) (node (lf 16577257623) (lf 983140) (lf 16577257623) (lf 16577257623)) (node (lf 12765696388194831515674) (lf 9372026976508780085344) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2023639) (lf 855760899175579660) (lf 2023639) (lf 2023639))) (node (node (lf 10805797013) (lf 102263507845178) (lf 10805797013) (lf 10805797013)) (node (lf 17248428193) (lf 810743597149618222) (lf 17248428193) (lf 17248428193)) (node (lf 9445746397716005126304) (lf 124809066479636) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195149) (lf 999880487445430292) (lf 3195149) (lf 3195149))) (node (node (lf 3825541157) (lf 1080987064797626464) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 8855446060660679245876) (lf 13758980235) (lf 13758980235)) (node (lf 614443) (lf 124809335046180) (lf 614443) (lf 614443)) (node (lf 3391803) (lf 7674674287159932289060) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 990888686185218086) (lf 1597573)) (node (lf 3154468875) (lf 126452763656294) (lf 3154468875) (lf 3154468875)) (node (lf 130306155323533) (lf 9371864826031473524794) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 1022431476434206768) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476770955) (lf 3506553) (lf 1044949469739221052) (lf 11476770955)) (node (lf 3959840787) (lf 138550948364346) (lf 3959840787) (lf 3959840787)) (node (lf 46734814781461) (lf 126450683117652) (lf 46734814781461) (lf 46734814781461)) (node (lf 811059) (lf 1130525566220091472) (lf 811059) (lf 811059))) (node (node (lf 10182981059645284720644) (lf 119855693643820) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638710399003) (lf 1008905279020367916) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980386013) (lf 1022399588180606988) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065690684) (lf 972865489971970062) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1297089471455625232) (lf 1144026464598868044) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 55531042086981) (lf 981880384332185646) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 1022408385213284378) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277079) (lf 1153035863883120662) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155205) (lf 3490135) (lf 1044953871946678310) (lf 1155205)) (node (lf 90673421238059478307651596) (lf 11677319212) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13624729743) (lf 9371927876426256826426) (lf 13624729743) (lf 13624729743)) (node (lf 7449927727) (lf 140752723574840) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 1089580) (lf 1044953873557291070) (lf 1171471)) (node (lf 31339638464533) (lf 15435874388) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653084887) (lf 9371927891819419615318) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859763) (lf 17181925596) (lf 1859763) (lf 1859763))) (node (node (lf 3825410071) (lf 95666438078510) (lf 3825410071) (lf 3825410071)) (node (lf 1126002723126591642) (lf 112158239719468) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17114587351) (lf 124809334849548) (lf 17114587351) (lf 17114587351)) (node (lf 141304358756543) (lf 1153025967741452302) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1351717) (lf 139647037456468) (lf 1351717) (lf 1351717)) (node (lf 15503777987) (lf 9372080992216517935150) (lf 15503777987) (lf 15503777987)) (node (lf 66527500754985) (lf 87967574491168) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260709) (lf 1153012774809681952) (lf 3260709) (lf 3260709)))) (node (node (node (lf 204805) (lf 3391845) (lf 8560181059691454447664) (lf 204805)) (node (lf 105015240155307) (lf 112161863598126) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192721) (lf 1080976068271833164) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992464) (lf 124809468690492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436088337) (lf 14630821978) (lf 999917878491463760) (lf 5436088337)) (node (lf 12416606375) (lf 131956025983066) (lf 12416606375) (lf 12416606375)) (node (lf 123159866687688) (lf 119854821310554) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023543) (lf 1153009474932572172) (lf 2023543) (lf 2023543))) (node (node (lf 50031738707987) (lf 1080962875541815348) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325103) (lf 1144037459110920236) (lf 12819325103) (lf 12819325103)) (node (lf 123710025113761) (lf 1044959917650018318) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260675) (lf 7231862348601457147924) (lf 3260675) (lf 3260675))) (node (node (lf 15503532199) (lf 1080983766396960858) (lf 15503532199) (lf 15503532199)) (node (lf 14564270277) (lf 98964100251700) (lf 14564270277) (lf 14564270277)) (node (lf 131957033337000) (lf 1130531060557086752) (lf 131957033337000) (lf 131957033337000)) (node (lf 3309873) (lf 140751985180704) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253521) (lf 3408241) (lf 1153029269094957112) (lf 1253521)) (node (lf 8781505959783715618958) (lf 123157382692916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579089) (lf 9371981929517390020684) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419314353) (lf 1022425980218163268) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812127763) (lf 1089656) (lf 1812127763) (lf 1812127763)) (node (lf 1107986675349635222) (lf 15436021862) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 121510733373595) (lf 1144040757645852772) (lf 121510733373595) (lf 121510733373595)) (node (lf 1693419988264583224) (lf 1153025967607234572) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14832328853) (lf 981896878013235276) (lf 14832328853) (lf 14832328853)) (node (lf 140750240481440) (lf 7896044228741662457902) (lf 140750240481440) (lf 140750240481440)) (node (lf 827491) (lf 140752723279892) (lf 827491) (lf 827491)) (node (lf 3326221) (lf 1044953870738718740) (lf 3326221) (lf 3326221))) (node (node (lf 7046897705) (lf 126452763508836) (lf 7046897705) (lf 7046897705)) (node (lf 14698504387) (lf 1080962874132430900) (lf 14698504387) (lf 14698504387)) (node (lf 2056429) (lf 1022413883576811558) (lf 2056429) (lf 2056429)) (node (lf 3522875) (lf 936838887815741476) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 1153025969217847332) (lf 155655)) (node (lf 11879653541) (lf 131948912345095) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531386436) (lf 9298194940028278063156) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958091) (lf 1022431475763118118) (lf 1958091) (lf 1958091))) (node (node (lf 1646761) (lf 3391859) (lf 999917876880851000) (lf 1646761)) (node (lf 11216124826914795094032) (lf 138550545711156) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839167571) (lf 9372081008709192351820) (lf 5839167571) (lf 5839167571)) (node (lf 8892402629997261095088) (lf 1044959921273897028) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403111059) (lf 16912539772) (lf 10403111059) (lf 10403111059)) (node (lf 66524279119897) (lf 139654083887216) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029609626) (lf 1080990362460094566) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1040507) (lf 140751985016844) (lf 1040507) (lf 1040507))) (node (node (lf 14832279693) (lf 1035940073407561804) (lf 14832279693) (lf 14832279693)) (node (lf 5033746499) (lf 8855355985369596788782) (lf 5033746499) (lf 5033746499)) (node (lf 1859779) (lf 1130507970141470742) (lf 1859779) (lf 1859779)) (node (lf 3293455) (lf 1153009475603660822) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3260753) (lf 1153022670817132582) (lf 1204363)) (node (lf 11745452171) (lf 1144040757645852679) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 1144016568389894202) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 140752723509296) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476885643) (lf 3416479) (lf 17181638716) (lf 11476885643)) (node (lf 1532083) (lf 123158993305676) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 1080990361923141716) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 16846127320) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 8053424135) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 1135006070465789996) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 1022408384273760268) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153060609606910172) (lf 1153012773601722382) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 15100813457) (lf 9060515924) (lf 15100813457) (lf 15100813457)) (node (lf 112163408068740) (lf 1035923578652753966) (lf 112163408068740) (lf 112163408068740)) (node (lf 9076870068535266394278) (lf 1130517866014703642) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277083) (lf 1153018271965249562) (lf 3277083) (lf 3277083)))) (node (node (node (lf 122887) (lf 3490139) (lf 8560118009296671146032) (lf 122887)) (node (lf 34637904994343) (lf 14362001452) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071978771065159878) (lf 1080966172667314234) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175194287) (lf 124807857881148) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222795) (lf 11678048302) (lf 8560181070686570725444) (lf 11745222795)) (node (lf 101716973740181) (lf 119861129461846) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 1080981565830103126) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131109) (lf 5903597691702104670220) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780631) (lf 1144009971924451374) (lf 10805780631) (lf 10805780631)) (node (lf 68723570810925) (lf 139646433132588) (lf 68723570810925) (lf 68723570810925)) (node (lf 193520556818464) (lf 1130491476929937422) (lf 193520556818464) (lf 193520556818464)) (node (lf 141304359002353) (lf 8560181040999756775438) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 99517145063587) (lf 1035945570965700694) (lf 99517145063587) (lf 99517145063587)) (node (lf 4899528773) (lf 9297996781644673400884) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738601) (lf 1022425977802244128) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260711) (lf 882793492458733600) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598041) (lf 3359079) (lf 140751985311792) (lf 598041)) (node (lf 105015240155279) (lf 11677761582) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432137) (lf 8855419052257054507084) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074417) (lf 17181728828) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940559) (lf 15033491552) (lf 127558114541672) (lf 14026940559)) (node (lf 16577405079) (lf 126458870415456) (lf 16577405079) (lf 16577405079)) (node (lf 123159866572952) (lf 1144034160576233562) (lf 123159866572952) (lf 123159866572952)) (node (lf 8523800663) (lf 1153011673955860492) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270064576834265098) (lf 102263507550266) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 17248542905) (lf 126451891093548) (lf 17248542905) (lf 17248542905)) (node (lf 123709890896033) (lf 1022418280415428628) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178761) (lf 792714902304587796) (lf 3178761) (lf 3178761))) (node (node (lf 8486285992611741450374) (lf 1144034161180262490) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 9298122882434240004148) (lf 1663051) (lf 1663051)) (node (lf 909411) (lf 1022418281489170468) (lf 909411) (lf 909411)) (node (lf 3178809) (lf 6789194542823244169252) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 1153030367264423972) (lf 286731)) (node (lf 15637815465) (lf 138547391594596) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 1135006070466347060) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056395) (lf 1044959919260631078) (lf 2056395) (lf 2056395))) (node (node (lf 2885787659) (lf 3539315) (lf 1153043562746331192) (lf 2885787659)) (node (lf 16174686383) (lf 117660227125306) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 1144031961552699476) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 1022439174492110918) (lf 974965) (lf 974965))) (node (node (lf 14161240211) (lf 95666437472300) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 810743593928343596) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218715) (lf 9372081023002843512934) (lf 139103322218715) (lf 139103322218715)) (node (lf 2089211) (lf 1153002877996924942) (lf 2089211) (lf 2089211))) (node (node (lf 120956615032972) (lf 1080976068271767559) (lf 120956615032972) (lf 120956615032972)) (node (lf 14161633475) (lf 1080959575597416494) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 1130517865746268182) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227925) (lf 990893083158052886) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3424597) (lf 972885282792177702) (lf 1597587)) (node (lf 26941055131661) (lf 1144046255808168048) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989003) (lf 9298122885732774887482) (lf 14966989003) (lf 14966989003)) (node (lf 16175177933) (lf 1022424879901212728) (lf 16175177933) (lf 16175177933))) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 1044957166320730172) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 13691191372) (lf 12550824083) (lf 12550824083)) (node (lf 12617996332616565440534) (lf 1144046255204073556) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023651) (lf 17181638755) (lf 2023651) (lf 2023651))) (node (node (lf 1252047976952643590) (lf 810743599364210734) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 94905178124558541550600218) (lf 1008908577555300396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123710025195735) (lf 124803965485068) (lf 123710025195735) (lf 123710025195735)) (node (lf 69826438225983) (lf 972878684111699982) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2617548835) (lf 131950455947348) (lf 2617548835) (lf 2617548835)) (node (lf 12027736542807803314182) (lf 1144009971320258606) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 1044959918455324698) (lf 1908841) (lf 1908841)) (node (lf 3277089) (lf 140747823611930) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1171591) (lf 3375457) (lf 1044931877553012784) (lf 1171591)) (node (lf 34637770711055) (lf 15435874348) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978771065127054) (lf 9372026955618059157562) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2089199) (lf 14496325692) (lf 2089199) (lf 2089199))) (node (node (lf 2214731791) (lf 12483354682) (lf 140751985475652) (lf 2214731791)) (node (lf 134702322458773) (lf 131955757547606) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 1135024762164019286) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566549) (lf 6051198665889813790732) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393365) (lf 981883683739484212) (lf 12416393365) (lf 12416393365)) (node (lf 174830805049390) (lf 1008926169741606956) (lf 174830805049390) (lf 174830805049390)) (node (lf 123710025212113) (lf 78071969841166) (lf 123710025212113) (lf 123710025212113)) (node (lf 17249050865) (lf 1044953870336065550) (lf 17249050865) (lf 17249050865))) (node (node (lf 98967322140804) (lf 1135024762902249558) (lf 98967322140804) (lf 98967322140804)) (node (lf 7047028805) (lf 918833286741590068) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404873) (lf 124809066577952) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440941) (lf 140748226265120) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253511) (lf 3342697) (lf 936849882932019256) (lf 1253511)) (node (lf 96218744414351) (lf 138550143057966) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206729) (lf 8855446073854818779212) (lf 15101206729) (lf 15101206729)) (node (lf 141303419347177) (lf 1130517868430622782) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11879587985) (lf 15436128358) (lf 140753059381352) (lf 11879587985)) (node (lf 12819161239) (lf 139653010145376) (lf 12819161239) (lf 12819161239)) (node (lf 12765696389844703002698) (lf 8855473106447699329120) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2089207) (lf 8560081960708442816524) (lf 2089207) (lf 2089207))) (node (node (lf 14698111115) (lf 1080966172666970117) (lf 14698111115) (lf 14698111115)) (node (lf 12416589985) (lf 139646433427500) (lf 12416589985) (lf 12416589985)) (node (lf 141302345441441) (lf 1022424877485293588) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293449) (lf 1153022669609173012) (lf 3293449) (lf 3293449))) (node (node (lf 3825541159) (lf 1035951068523839584) (lf 3825541159) (lf 3825541159)) (node (lf 1679563) (lf 981883682867068980) (lf 1679563) (lf 1679563)) (node (lf 811083) (lf 1022425978070679588) (lf 811083) (lf 811083)) (node (lf 3309881) (lf 8560081973902582349860) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1153043561404153892) (lf 1138821)) (node (lf 3154485291) (lf 139647037456484) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 8265060181606887161914) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 96763667513392) (lf 1941613) (lf 1941613))) (node (node (lf 5033385995) (lf 3424633) (lf 140750776483900) (lf 5033385995)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 123152013983828) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 124809335406672) (lf 974931) (lf 974931))) (node (node (lf 46732801155093) (lf 102258474057735) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 918833285130780716) (lf 12416622745) (lf 12416622745)) (node (lf 16980353243) (lf 127558583541864) (lf 16980353243) (lf 16980353243)) (node (lf 1711436586065756268) (lf 1153006176531857422) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1297089471455625232) (lf 1144026463994478597) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 46734412161093) (lf 963865985822670894) (lf 46734412161093) (lf 46734412161093)) (node (lf 65427989127207) (lf 1044959918186889238) (lf 65427989127207) (lf 65427989127207)) (node (lf 3162391) (lf 1153025968278323222) (lf 3162391) (lf 3162391)))) (node (node (node (lf 172037) (lf 3408215) (lf 1153035864956862502) (lf 172037)) (node (lf 33538124849165) (lf 1144052852743716988) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040845521) (lf 8855419042361449857082) (lf 16040845521) (lf 16040845521)) (node (lf 8523751535) (lf 124809335210040) (lf 8523751535) (lf 8523751535))) (node (node (lf 13758472331) (lf 3441023) (lf 1153030369009254462) (lf 13758472331)) (node (lf 29140480991253) (lf 14630469716) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748167) (lf 8265123247394833252438) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056403) (lf 138003609256030) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 981880385338818606) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078634) (lf 112155823800364) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14967070935) (lf 1022431474018287628) (lf 14967070935) (lf 14967070935)) (node (lf 14093884496544365527102) (lf 120955809005582) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11476983971) (lf 138547525812308) (lf 11476983971) (lf 11476983971)) (node (lf 15503794375) (lf 1080959576134516782) (lf 15503794375) (lf 15503794375)) (node (lf 62129454243913) (lf 1130500274231050272) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178789) (lf 140751985131546) (lf 3178789) (lf 3178789)))) (node (node (node (lf 57349) (lf 3490145) (lf 7305793455477668479024) (lf 57349)) (node (lf 91277957943850287122169870) (lf 17046683692) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192781) (lf 981896874993287244) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 15235514428) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288473613) (lf 1106004) (lf 1044953874094161990) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 123159932829786) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 9371954915616207143002) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852433461) (lf 6493974566855176880140) (lf 7852433461) (lf 7852433461))) (node (node (lf 14564139161) (lf 98962757812231) (lf 14564139161) (lf 14564139161)) (node (lf 1564847) (lf 1144034160575987756) (lf 1564847) (lf 1564847)) (node (lf 141302345490649) (lf 1022431474152505358) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162371) (lf 972865490374623252) (lf 3162371) (lf 3162371))) (node (node (lf 10847144904496058220550) (lf 119855827943514) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270279) (lf 98962758074420) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110232232) (lf 1022439171941974048) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3178801) (lf 1153035864554209312) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1253509) (lf 3506539) (lf 140749836877880) (lf 1253509)) (node (lf 8781505959783715651750) (lf 12080283700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948497) (lf 1144026463994675276) (lf 16174948497) (lf 16174948497)) (node (lf 141303419347121) (lf 1130525565012131902) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1543675923) (lf 16107217008) (lf 1543675923) (lf 1543675923)) (node (lf 855785096216887446) (lf 16912449636) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610379350227) (lf 1080990361923141732) (lf 122610379350227) (lf 122610379350227)) (node (lf 66528440295481) (lf 118756651532300) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10805797005) (lf 1144016568860000314) (lf 10805797005) (lf 10805797005)) (node (lf 104465954111648) (lf 810743598491795502) (lf 104465954111648) (lf 104465954111648)) (node (lf 9445746397715736690848) (lf 124809334915092) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3244301) (lf 140747420958740) (lf 3244301) (lf 3244301))) (node (node (lf 7046766629) (lf 1080987063388209159) (lf 7046766629) (lf 7046766629)) (node (lf 1663171) (lf 9298167918430513791028) (lf 1663171) (lf 1663171)) (node (lf 109412288176133264657432618) (lf 1022439172210409508) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440955) (lf 8560118002699601379364) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 8560081975002093977638) (lf 1138823)) (node (lf 3959775267) (lf 126452897874022) (lf 3959775267) (lf 3959775267)) (node (lf 121509793800333) (lf 102261292957754) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194605) (lf 124809066709040) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624254603) (lf 3187075) (lf 140751447654460) (lf 13624254603)) (node (lf 1482931) (lf 139650460008506) (lf 1482931) (lf 1482931)) (node (lf 1531287650685304900) (lf 131948912345172) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 679987) (lf 1044959922079203408) (lf 679987) (lf 679987))) (node (node (lf 10268876947) (lf 126450682658823) (lf 10268876947) (lf 10268876947)) (node (lf 33539064487979) (lf 98962757812268) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353229) (lf 1022401787203895308) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347516) (lf 1153009475066789902) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1297089471455625232) (lf 117656670355540) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97926681079912863791333380) (lf 9298140893534214635566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 84669039607834) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293463) (lf 120960775798806) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1220741) (lf 3359067) (lf 140751985229862) (lf 1220741)) (node (lf 90673421238057828838834188) (lf 12080021548) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966939791) (lf 1008908577824047162) (lf 14966939791) (lf 14966939791)) (node (lf 8523735087) (lf 140754334187576) (lf 8523735087) (lf 8523735087))) (node (node (lf 1215980696489771014) (lf 1105964) (lf 140751985426494) (lf 1215980696489771014)) (node (lf 33538661720085) (lf 16107044948) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881943) (lf 8486511197877514797142) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 1044959923018727518) (lf 1728691) (lf 1728691))) (node (node (lf 2214797333) (lf 95666572296238) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 1135019264605519916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144037465621479638) (lf 1022439170599796748) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445881521099734106334) (lf 7305793436785970806798) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528894341157) (lf 981902375571374166) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 8264979113515059462196) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642341) (lf 124805307662368) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 972874287273082912) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204817) (lf 3424613) (lf 1153030368069730352) (lf 204817)) (node (lf 97318524510351) (lf 11677630510) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396644407632368042000) (lf 112158239785036) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13577312605488510992432) (lf 138003608223804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5436219409) (lf 14630838362) (lf 1044953874765250640) (lf 5436219409)) (node (lf 12416606359) (lf 14630715482) (lf 12416606359) (lf 12416606359)) (node (lf 1008925627905540248) (lf 1144034160576069722) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523817079) (lf 7231862344203410636812) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738707979) (lf 98964972961844) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325179) (lf 126450683117612) (lf 17114325179) (lf 17114325179)) (node (lf 123709890961617) (lf 1022399588717477908) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326211) (lf 7674584206371291693076) (lf 3326211) (lf 3326211))) (node (node (lf 11745419427) (lf 119855693889626) (lf 11745419427) (lf 11745419427)) (node (lf 15638012101) (lf 1144013269855010868) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 140752723378208) (lf 909421) (lf 909421)) (node (lf 3375413) (lf 140752253616160) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384593) (lf 3441009) (lf 972886383511781432) (lf 1384593)) (node (lf 8781505959233624260750) (lf 12080414772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353737) (lf 1080976068808933452) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 1022431477776384068) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10134659219) (lf 1106040) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974287171734) (lf 138553901154406) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610245066907) (lf 1144046255204073572) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496543863466164280) (lf 972885281047347212) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14832328845) (lf 1008918475643289676) (lf 14832328845) (lf 14832328845)) (node (lf 1153025970560958624) (lf 8043618181331607306286) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 843875) (lf 1022405086409916438) (lf 843875) (lf 843875)) (node (lf 3162383) (lf 1153043560330412052) (lf 3162383) (lf 3162383))) (node (node (lf 11342766245) (lf 126450683117575) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 98964100382772) (lf 14698504331) (lf 14698504331)) (node (lf 1941707) (lf 1022418281623388198) (lf 1941707) (lf 1941707)) (node (lf 3309885) (lf 118758262145060) (lf 3309885) (lf 3309885)))))))
set_option maxRecDepth 524288 in
private def p34138 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a223b2c7050ec948f687c885aa4771b3491cc21b246f0d3431f88b18e0a22c291ac14122a9468636686210e0a4682919c6cd0c421c663828718a4631f8c3e8c8830fa148be8028f77057a41da916c7a302c11c6e382871aa20f086c883522b8c8a11cc34452298c821a128adc48f0a5613c2458c71922b622c23f9c52b0e611d963b287f2a44f12dc3605225807e010415082d8a4470b04430c86111061f8a910c85f11321f3a90fc6090d1148762998576a43706fc6f5521983d6383a8fbd1f700d5485e03591f7016948561ce900ca42719142358682a423190c3a0520f8c8a11cc341520d8c82169a40dc81b080d482e323828f0d09482615382f8a40f220c430477f808e227c3bf80bea40b1ebc0ce52038c76166a3b5c8910ed601aa3d9c829032e200c3d9520188c647668ec806aa3ff217c44c88a8a3fb0524044426184c2079a3cbc89f0f2d221e45388870d411db63b6806aa3cb065c89bd1e50f351e36450878c8eeb1dd489b8288965f0d0c59751fb965247e61a18b34a3ef47843b451f58f5a067a8f9c0f7025547c615e8b28a3df06540b3c1670ee912062408088a3db01440298300a3d71b54444c89911121a828f4c7a923cf227c3bf51e591221eb28f1c6e50c761134225852307561ce48bd859aa3c322843ba51df82aa03bc04451dd868a0d0c48851db81e202224ebc9d713aa02223b6c76d023621e43c851d98ed6224441251d78f061eee44887baa3ab039c04451d382ae02228e8c293052202228e7c219068a0cba8e6c64704f546a687d86cf0bc61c5a88ec30105f2041c0a4813490930abc156917e8ffb1ff44028848907f447441f516fa3521d0241cc899107121c62fb865d22de21c28e5c0f30111472640287fc90db220c43648b191621fcc399c7070e661a6419551c790a2151a8e2d1231145470e32f828104ed4706247852509dd46fe372863b0e6146f630586bb0a1145e61fc861489c313848bc51bb8c5a1d3c39151b988d6112a8dbc3ef0845460e1ef8088a1ef1c4c87a833d21ee0ab41579182a2331c4c39287270d5644623d1c89f0f4546d63d79153a2a601aa87ac7130c2608a411590f4a3671eb43f5c8910fd5457e153915e8fdf212c3f751b1891e12c28d7c5a30bb146b63178682a35718dc8cc51a98d660cda8d3c6370e614696323868890eb21d42fb51a38c861cfa8c0c50f0e4a1aa428148a58e261afc15682af2302142a3b0c761114945b638483e90c4e45b23b2c7652343228c38c519f8e2608941a9833aa33b089430a51998e1213848cc9178a33711a42b85199907e1cc43b2868f11461c5a8cbc8b3107d45e638484f309e217ac8bc47378e0e1cda8cac3c121e1215e321874290831b3c5ee44e18e0a22c445a87650ec2228c42084e08ec71d8c42b44e189e613c42f186910e2d1376181828106ed135626e808509c1133e26a86b1099d464e1fd83f700654646383871722ce463e38386e50c761cca2cfc57f0b3d46362c2864b07821bc42d6518b8b0a16240f341ab83560c4c1bd51898eca21c42fb51878bee228c4598870908f1d8c4235185914e21028c1c3ff23030ff4019517f87ea0fc4019517d8e62446e88d8840871f02a41c7810f006545ee43588b6a2f31a5c39851778b0e1624019481d9106207228cc5190c621c9a8bac65f22e72294453887ca2e343e443d516f916621ea8b6c8b50ec22104458876511461c5c34884eea2d718dc8b4c7070e65459e8ad88b090d7226443551658436094a8b1c6090c0a0cda439c8730bed456639c915904a545862fb8845110621d28afc6090c0a0d4419b47318e0e1cc240dc83f1166206a8aec83f22b722cc45147d591061f528acc7d5110622e28abc0ff02494556185806b0fda454e43c876c8b430aac360810b05f5099602985a104ca079a16dc04103fe06cc0e542d185a21aac16d416791421eaa0b2c167001a05928a8c0d50329040e08281030d81453e1508336a29b1bd409a514b853e0bea878c6f321e1452625a84bd0d81451e01f814f011145160d981c884db09b419a9143836e08b28a0c64b07de185289fc0530406022289ec1f9061144ee2808614a2730fcc30a513791421f6289ac05507b20222899c36706c63f02898c3e30cf6176a897c36506de0dcc82a47b991421ee2896c00f0002070431281c4901f227c407512b8ca20d6c3a0512987c6022238fc6cf0e0e1b9c24391290e3e228c3b287f3110a0cac2f886a0a25317842f286a10656222444c87f6a2131c442989108a24f121c25651258ca61142891c8b30fe5448618984e6a23f44442a2511d9166213a88dc761116943ce879850aa20b15f436a8625220944663008336a22f1bd436051158e220fcc28451138e1a18c41f987290d521422888d0f9109d443e38884910a6e44261fc8502a2071c44248853707f2142a3fac6d10c520d1c38c432d8e0e44243b288a3065a1fd43b088b50e6a1cdc34785df0e310cb619686932205443645a910b914e1fd2884c7070fe622c419686990e69441e14c832aa20b06fc2c95103865e179438c51018e0e20fc42087650ec2228c45a87170bbe1cc287fc77f113e208287ec5f7116a21ce4538872a1f71c2424484eea1f322cc45850f78a121afc19e50f58a1243ce24b8499006543c62c2864d03ca16b22eac6ef0e89174e2e980870ba9) (ReplayFast.packedGroup 6 0x5c497852f784320a6419852f5890e127a979c6e70e6a44442a352f187e6145428452ef905e217c44484a1056a1bf2976c3d103fa47668ec8460a5d7211c45d8734a5d31b7c36292d8a5cf1d8438b52e58c421b3438b52e38a3e1ca2965c4892595480e1f99202a5c30f0422352dfa5a6151a96ec6eb0c921cfa96dc35325214b6688084ef0bc617ac96bc71722ce1cc296ac6d711114b2e3679281220213bc45a92ca900b201441252d390a2213c3b090f925a31c5c967c5df0e614b3687c84ef259717ac39852c98b5e0eac2d252c7908e13c2962d1670e3143de0b890f6a58720cc45652c181ce09ea95fc6230da6121c952c39d093e101c40e8830a52b1b14371929521f60eac42192a50b494af6363848f23514aee32486eb257316b42d292b7840a177295ac809073d4ace083914ca563461427752af8756111a956c1a90aed4aae363858ea553029422552a78df220d444952a590be4a8e2d786f8a54306a42bc529f910e22d294ec30305a546a61ce91a8a537028406452998ec2225294bc6c70b661bea8e3d281238d4a5624790fb095a20e4421529383e21daa948c225066d4a3e94484f28fbb1da43ee8286a51b16cc899c623226546a68d488b2a51722d48c288b2a513457438c52878c521c62942c51b0af14a0e28a8422a50346143b08896a4ff1d643c0527d82561e5c3af428d88d20fbc223428b851a0a2c044527b87d2219a93cc299066549de2c79275893e49ce4198862a4e3189c38b526f87f2478a936c6c524d7189c931915d0e2d49a61fc850f0a05499e28f86310e4d499625d84e4a4c7123c92ac3e909dd485e1d5859aa407143428151f38c9e14d439f51e38a22140a8e7c6ed0a7a441a8e0c207039d46a624f882f1085460636486f8a2df1da43ee8288a2b7189c8c851598a5e12442815133873a163a88ec21b0665436610785da8893181c224503fa07e166486c51078c9e1cfa126c24d10e943ce2d986f891670fa487d48a78e0e478a450c035242d227e3839158814b013c0524899a3da447244bc7052351224638890f2911f1c448c0488d8e1e45ba445c57f24a922163859106910701248f948818afe480a130c05304c121e6383915a90ef1c2c8e748678e12470242ec36522650cbe385832e8b1f15f42c74119806e04622cdc57f0b35070e01c81c2838b00e40e241c1807207021cfc03b073d0e8601d83a0816700d405940af806a02ba058c035016102d601a80b482570124095412f809204ba096c049025904a602481288183011c06040bf808e02fa061c0470185075602581d483af012c0eb41d38096074a08ec0370239076602581d8823700dc08d43af809a0eba1d8c04d07610eb602683ac876701341d947358e0e1cd22cec57f0b3920b6453882c90b3229c42e476f91661dba0d8c8b3036120d64598866904f22cc41a475d90f21d723e3c8790f8d1ef643c87bc8ef321e43bc478590f21e1240ac879104d204e43c88148eb722443ad47c591221f123cdc8910f351e3e448878e900b224440947e5900a1f923e9c8050fa520f642c883c90672164419481f90b2207a43ac88310e921be441888090bf226444b47e191321f82417c899105d213644c885e9007200c426480d90062032425c80310dd20a640188289033200c40c4801909620023ffc84b0ffd1f7642587dc8f93212c3e447bf90961efa3acc8a10eb1202645088088f4b22843d24757913e1d5a3e0c89f0f811a8644786a08f6b2234350477191161a823b7c8850d4117de43b85f683631ed40d8406b8ee201aa3b4c76f00d51d9e3b4806a8ebf1d9c03540158ebe00523aec75d00291d6e3ad80148eb31d6400a432b8e160caa199c70b06650cc638583308e2f1c1438b471d8e0a1c7239cc7070e7113ce38484f289df1c2427744f18e1213c227ac70909e916462be85908b2715f42c952458b0e4912908c70f242148362c2920ca48711ac921523f8c5e48fa42bc70f10ad46ee38691baa3471c3c8d1514d80a24532132c20104c9455e01f91568a331c3428c514f8e26453a8a2c1ff228909b6053826ca2630844898512b8e1e44aa0f3c05303cd0f0e02a83c28e831c3c3a047438e1e1d0a39fc70f0e7d1d1638787448bab1c3c2ea41c980820722283c7110a0d14163888504867f1c4c19f450b8e22142a281c7110a0514263888508a227144c88947258e1a1c920ddc58903750e462c383908b5b16142d6413580a204d2064c04f019102ee01e80ba824b00fc09245ab8b0a16aa2d4c5850b51169e2c285a68b4b16142d241cf8082073a0e5c0410395073602081cc8747010c1d143a780860e9a1d2c04307490ea602183a8866f1c4c19b43398e260ce219dc71306750cf6389833c8feb1c143fa47298e1a1ca2393c70d0e4d1c8e3868722a4a31c14928524b8e0a492a920c041248146f638891bca317014c8c55261846a08c477347578eae0052052c0c90146029430a525f80d604643c68768871b0f0c2c3838d0d814976306822b04521b0492dc493092a00ca92cc60d0c1602ac8bb52578322062c04d80baa4ab18ec2ce5253809e014c13c52518e121c2c61d524f8c4a06fc11c524d95da149c570524b8e121c1c674524980aa133a665c6e50dce332a923cf3d049240b2922c3d707ba0e42921c64507de1132920c0710046072a91fc64508d6)) (q (ReplayFast.packedGroup 6 0x1762a4fc589293b082c0e552778c460e7493b549b8a4a123c27854998b0e0e924fac5850b0e12ec1e1441388260f6c1d149f19bf235ec15e8e3a93df0f6c0768417090527a62c2807b00f2175c2c289ef13d227d42d88eb893d716144f589f10b6227da9f5c0ed27d5525e10481caa3471d1c8d1549582de05ac01954938c6e1b7c8b4410d815204340b951af87b246baa45c04929163c52a48c80508bd523e2fc860104f546be10291aea91b0e241d2548b809a3d247a894898296130c1eb84e289970fe422644c7898e132c360419d833a1eac3c68118a2af05148ab50a3891e428aa43c2a70de60bea156c2ad04520cdaa0ec6c7283952161bd868106ed444636f91110a8d520e071929aa90319e43368614a8fb1d2ca3e48a58d7e2292a3fc613045208ac448547d86aa215aa3dc3ef08d64b82a3cc3f30a0551de10481cea8eb1e143d3547391261bf2994c6e7091e4b62931d32924c551c696287308d1b4744345c68d0bf21a2aa37c62f08f61a0aa36c147026943d635f84f709fe43d419f5217a42e111aa35c6e328d31c5c94c86f8a88f511c32e54678756114c2235465906a228aa31c8ab10de1972452c50b07fe2292a30c4910999517e1e086f109991fce37387f2a3eb1dac8fa545d8b7e1be28a0c58522814d6e389935aa8b722dc42f86f8a8b3079c17c5457a8361642a2ac52f2405514e14f86f505f5514606b8285015e47843ec544fa8361be2a26d1690bda0caaa25c85f0df9512637d944790be21faa22c2a7066d510e2f88329110d510620384530d0550fe0df8771240e1642a1ed1890f9950ee43a8770a8734e3c8b45437a40e2112a1ac58f080e207c4315433856a1dbaa18c20b039d50be1ef83a8a85b0a7c360542b8c6e187422b865ca853086419554278de61b02a07c6370dbe16fca079168a84b11a48db529d917222dc903885f0b221bec0de929ca8471acc1695415a82a22e2a10c85910f94eae9d588b6a83f16fc2c8941b0df550762df858ea837216444a5419a1f245a2a0bc2a502420b52a0ac86f0cbd504e36883430e3144468888730a2e345c4398541189224bc2a07d1710cb950363678716a817093c0e9540982160424360478990321e22a03c64d04ed50169fd875ea807052c2618134885b10b42ff84248f6703743d9845ea8030ab4114833ca7ff04649fec3090fde1e4a9fdc79702514fe612080c8a7ef00d406c875ea7eb18043098428a7e715842af8688889f20643d044498892113a9f8c6490e894fbe0798482a7db40fc87753eb8836120a9f4c1290026074a9f3c5f90c0e10a29f2c15509c94f8e048877ea2eb186c8ba53e1a0d6150c83153df87961daa9eec6f30c9a07942d3440d8db21ca217fc40d083a185217bc2ff0d660bda9edc3ef08514eb607093aca7b3043436042cf8abe137a081c20b005a040c16781caa7af019c031806903821efc3c9877b27ab046400680aea6d3019c031800f00264da29e9c2e705be1b029e8c7bf0ef54f3e3bb80aea6d302bc9b4811aa79b03e408d53cb83ae1f043db53c98f7e1e4a9e3c1af03ad4efe04593bea78b47843c0537b82324dec09553c3855600ca9e0c08b01814efe05f878123c202c29dec7a30ee51cce87c91230e654eee35e86af05f94ee638593b710ea1fe445c8732a76f1a5434e93b5a2d24ece886832aa763081c0e55175a2ea1c5a9d7c2090391351e06e80d31a8d460e0219182a75b026405d53ab90be1bea9d4c52b25d12f7636986d50d8e2f72851c6e30a4a12b284cd0a32132150c7e553a78bbe45a29d2c7090e0e339a9d1c6fd27431dbc449539f8d320caa9cec0fd02514e6e04880bea7331e6c0944f5d806e00ec01c8f5ca72f18fc10d88b09c133a2c70485991d594e569ca8c110dae32ca9cac6c90d962f7a9c9c6e5231e45ec44053918436095a9c7c85f116d4e360d781c0a71735ec15f8df8a7131c841d28422a70f1b348c84b4b8c4218a45a553858bc222229c1d1670e394e0624384a0a6ff192c0f185aca6fb04649bdc78d0f314de63258614a6ef18fc39c5375854e0bea9b9c7630a8d4dc6153835106714dbe3679286a6db0a9c1af8338a6d7188c99b53698ef21e42205c3e908154d9e36f8734a6cb497419b5363854e4b6a9b0c6e70e694d7e0f28300a6bb041c09a535b854e1b029acc6df2665227e31f889ea6af0a9c1a88336a6ab192c37883c10b494d4e0df86d50b214d461a18884a69f0d449a6c30d06f54d2e367871a911b1d241aa9311111a1c8a895c6ef22554d263708888a68f1b6439153458552079a9a1c6ef06b24c5a9a0c35f267f1bbc98b533d837e0b0259dc62716754cee310862916c14ce624484f0a66f0e742c947438c9e1d0a99ad1930c294cce38b91670e694cc623483ef25c3192c970532f8bde13ba996c09900654c063289300a65718a438b4bb18c7e2ec2990c35326414ca63139288a64f1b44880d10109c12cee3148b3aa64b0a8419c532384560cea990c225229d4c7e368871aa63b1dbc451531b87a203748dad1b503294c66043808309cd4c5e3278740a62b121c25853138d8a49c2446c5f90c022232988c6a30d56458c3a0530f8bce1cc2986c76311394c2e3278744a61301f4241530785420b52982c3f90a054c0e1b58744a6030d6c3a252ff8f1a1d9a97ec07d09cd4bee2f18716a5f3) (ReplayFast.packedGroup 6 0x18dc30c94930b7e50528e1c217249d193632693dd03ca16bc8e155b5914617b4ada545589225152947c3e9251d572e31c863f195d223e39385ff111d5726383863f04360d3443a87f9108a0ccc34f84f4a87b0a0c10b943d04795126a24865ea6a30d1c10b82830fea493c457c7d3115d4b169629168890311fc24051c5a82647149a8542985320d04a1447a78eba1e9c0b14c9d8b7e32729b2c71326c9229e2bf88a6a1fb1c1c87e40a98c1e02a2ab9c3e12a41046e09f811a858f053c16353ff82824ffa9c4c63127114bce29492f2a4bb1c4c92e438d80aa0e3297ac6cf25e9479607e91e4aab707c4aad5427a316509aa21c6df2ae517ce2f99442a76f179c9db55c78ea21462ae2c525238d46a636991a88ce7083c339559f87ca567a8edc05123b5561e1869586aa1f0504a8755c381a64e6aae0c0d3017d545e1e79516a71b07ac9c652978dc24a5a0d8c583036156fe1ee84e2aa3b0514a9645558aaa5472adec3df074554961ee9524a83b1864a0e537f8de64dfa9e0c0cd2781538610381c89677186c59d533b8c364cea934c53124d1222e372888a910704e444148818dca2202130c20104c152ce068828729661f5a070c0e129c1522e023948aa91b0f4ca4653f187ba52629ecc6eb27e145160209144a1fb15fc87e918e81534f640548172ab770d7ca22559b854a566a424d17f109205a419e55b983a20be2adbd1c9115e1c6aadad123065556ce1f985150a0d1ff63fe8330ab63177c2f293b4ab5f1bcc2d655ad87ca139a8e9c20d23a556ae32685a8ab530f8c33f95a7841e1772ad2c3e109c519ce3398294ab47194c22555a181ca4a6a87fc0cd0116150c05f90ff08bd4f5e304861308a14da69b493d6ab3f19ec2ee556d81da55b2a7cc20f29f1029e05480a70c295676079820f0cfe0a52acdc2a30065566601881c88eff1dfc0cb55978c8a0fbc3178614ab2b189c1f48406a3b7051c8ed46ed8dda4842ac9c51f081956460b6816922ed563e31783ef24865636135958b81ca0292ac4c6fd0d2e127a8b9d1730cc1561e14f82d284fb479c3cb80bf001a04a213ac27d0c1209d2ac2c57f0c6a4622ac1c7250db22a12ac0d14f0db21804394557f828e55fc09a84990a051096a468424a5230a9c948557f828e13149ae8508aafb0a3c8e6557b8d620beaabcc30d229555de35582faaaeb186ca0955738d8a51c2ab8c4c9026955be3a59210aadb105c05d556baa460f0a9ecc10f27b155a60459568aab7093caad5569819a02c2ab3c3852a75559601d83cd22a54f8e9f187a882cf059c058556387ae0222ab0c03501ba549e09d9526aabf1df4414845eaabb2064035555b8b320762aacc08d2a81555e1eb81550976156426f555387c2554a338c6710bb955562b1839782aa139a08dc08b00c647843c680b1072e046aaa9c15501e254a2aa8c44f0761553e3ce88130759544e0aa9512a84f00b40f382ab284d55361c283acaa97055caa4c3e509c552bea578194aa6754cc08c5547805e0e0c09a84a7075955161c483d30745550e1ee84deaa83036420280b0aa7f0234058553d8dda14f4985553b87920eb28f2c13b23ca04aaa9cc21101114efe06693beaa6f022ca9ac0cd017d5026a048134aa671e343d58194aa630bac17986c0aa5f12ac1d6552d81fe04d2a95c20b22691dfe3bf87a8921324344848088a7bf01349ef55298032008404442cb802e007c04442c585960b1436053d5a3c24f52a93c0492369549620f83a2859b08442ec42c7824a0b1c16686c0aa47192c2d35521882e0ea204ec09d013e1852a8fc4bf2a2954761f0814b097e137aa8dc3df074954663d681948edb00dc3b65517870a16641d7551582964d72a89c03d01d20222a88c3e10ad6120aa70c65329c1110e1c583a6887b10f4221861484d7097c1358614aa1f03e415e8118aa1b00c41de81e6aa17052c25f8134aa131da4a83c7ef061154163e481d6aa0704ec07e91e502511316262810b026954061fc8508a9ff079ca7ec029019153ee0f581af038953e60799128a9ef024406054f5814245daa79c05100a64eeaa6bd4d71bce38b415f8d669aaf033c6ab54f1878a5354a6854ef8cb6372264ec5b5193953b620280d9016953ae15d8141023153a609c80f7025152de1f084e698ff1614a7494b7073a31fc63dc5b118f553a62df85b318f20e7465354d38b0a2fee5fd8bff0b6a2ff23f4c7b90fd20c22a68d4d11d0e0f3474f5219a9a648646fc538d857e4e32a73c67d0ba5539609f8d74a9c70384a70c0990191537e06a94dd811a02baa6dc589276153660a884e69817302c60254d7a9ae35ac15c8d64a9af0aec15e8deaa9ab15949f554d383ee07c46f154d187a20f3c73f54cf81aa037469b54cd8ed61d9c3bb93d58f1a4f52a65c41f074d5326301860b088d531e16494aca98b012c0238d4aa987530c71281ed1c1d530e0fd81f11bf927ae02589eb1c1d27d61eb89f4a983373c74985431d5152fe0ab94bd87ae139aa5dc79d025552e61248d5ca81f1864a0754b78b0a32b4a5acca10b6232a2605c5b1181552ce8f380c0a963035404680af02cf059c0cb54afa7f61ea2a56c589292d33aea568ceb0b7e33baa56c5b30b6a33b2a55d1230fbd52a67188e2f080a34aaa53c58b1b89529609d812a9b1701340248d8aa947036c8b754a187ca))) (q (q (ReplayFast.packedGroup 6 0x52fc26b483786b220dc37796baab6f1b8c243883910be12b4964963c89bb16d4b2884dd0cbd49461a2936e99df0d0cadb4cd385324c74a094cbf8c3221d241bd6cb2db60d64a9e883727b2148c9288aed0d922ba430d8ad709124a0438b88951152228c417919709de4ce42f78ac90dc658f4b1a84a125de172c07c93fe906f0d64b6586ef106e2d3e291930a906f49443648aed2d36074441b830319a6186c65f88950ec24a0438c8c33068a2d3a65fc6c92c6a594465f4cd398822fd414c8cee906f1b2417c82f7052e049c677861b19a612249408717106e22a49a49611197d334e6198b4f196e334c1a2936f2cde22a2677ccd5091233bab4dc6c92d9a4a0441b8869112a5a6c09396df052e1a6417d83032c6a1bec66085b5197d5b7e2448cef2cb22b9a677c6c916b23104677834526de4d24454569badbe5964b4d8cbeadbf33bc66086e123615b760b98188ad9b2d3cb668beb28ca1fd2b6dd6cf2da95b6607796d784020a52b6ac30d053e1bbc1ac82f92a5b5904091952d2af15b4e99d8716ada31a9c8a282d2ad9f0d64a9e56cd99aa596466956cb8dde0d64ab753c385524f0ab64d42f07520f6c34356c78c464cda4f4c71123da1b042c38589237a27a4a4a4539892214e428556c58c261422b61c17122055b06020803f05b15afe28b910ead7b1b64a1656bb8a764c2a99bc303073a1b24426882f266e06f41688113094943f631d90fcab934a2c39a5441915a49c29dcc15b2c0545f68be88b2a4e71c1c10d863f2b924ee4190943a97e70e745f951a3873a188c93993368c87188c1ce83e90c8618b48d1852311662114903881d288244cab5cd42f07520f6c34154418b5e5102b5bc5130e514cbe4449185265d5ad6322846b0d0d17c638385f0ad670eac87856b18a564b2ab57c63f22d14836379920cad5b07fc0f354198c6e186c9624ba3a832228a588cb11174606fc3128592ac3b455c17d45f18be21a8444491c9116e51329dbd18f2c3a22d22f8c5f1276d56deadb8884a33b191c8ce56ab87ba139ab54d58f247d5a9e09895acad4b18bc021803d2d2d5a8e0b89112ad4305c4992569f8a761942b4ec53b220d5a6e37191b0ad33584c921564b87e6145497891bd092e1264b258614ad2f11ac1f78426ad23049cb48569587b60ea2b49c1d12cb15a46181914aa6fb03dc09c937ca61b4c342a5568f96c216cc5b2430f853e048c18782d4ad1b1b8c9d0963cad17461499c568987ba0ea2b42c6c92c6616fcb4292070d2e226c37c568783260622b42c6c9073a49d4b19483f907e22ca8d4d51107c24bf27e4c5af26a93f1e24491a89db33b647e484051f8d5a0e243961090070fcc214401590060052b40c133092a0442b3fc6f305f14d262bf9348acfb20bc367967b873a127a92ec6f524b959e630586c08a0f144428356779742079467156758c961692b39d59b0d8159c6091952cacdf1b3c3829621890e5882b36c1bd266d59ae2c5839eacd304d417d42a185420cf2b33c3d10ed5117e1e8845eac930e74b2456658b5e4f72b31c05300aa16b23e3c1d30f8e1e72a3fc63528fd5986a448446acbf1e643d28160acbb0fa4204565b8366079ab2cc6350b6a1b842ce5657a3d2065a0b3c08d01aa059a9bed37d0251595607c8118833b03e409f819caca700dc01d84a2aca316d437086faac4315fcb10564f87260f9c056842a83770aa40dd450787f214c4283564d864e580ab25c227044600cab24c4a30816044c32bc0ad0311101e1ce86d30afa0fa430e9207103a21d48998657080d591e08984a0ac8b18942c756438a5e5742b20d14505a158fe24886c0ac7b1b24b15563b90fe197ab1cc6f30b5558de8c2910b09ea17d419756358d9257dab0ec6c92c3945e63299178ac670e74a0e563183ca0be2b17c6f303ca0bf2b13c5bf2c4d577e9ee95df21e1564e3189592ac5b436c2028f02ac571b8c37c5629810a020c2ee56278c3e1644432884d0fa621fc11c85ed0cbd589630f81bf0b7e507c2c88699244549ce93984a2ac47508432e47fd8ffa580ab10c6e91111587e0e8830305f158762bf86e12bc1586e0808124a8971b24a25561987ba0e8ab03c3e92c0d585e29a930a884b0e4c21643d3885a0f4c21255e3abc605cab0ac17302020642328c65106c21752b09c0b9016e0322b08c6e30961583e23493daac1b00bc0b951398c5e44e2b05c6f12419582607580baac0f4584b01547f8b6a197a452d47f114a0cf2b02c5bf1a151086358850a881f103c2108614ac031b4c1ce96012c071224b01541f8c32507ab01c3e909e95806a1b8592abff181c21155fd8da618642df8489073a0fa42c7943709e957ee31c865eabf306440759256abef1b8c37e55f582a20492af9c055077e00caaf8c20303cd57be8b084f4abdb50849a94835906a21ea954c6090c1a184c95452178b6a485aaf5c14b0269501e0f29406a6bf1bcc9af55e98b6a33f2af3c48909e95796a2286090ba9578e015849aabc31c242448886867f51fc452833ea5631fcc247852b256222d2aefc21107b21772aeed007046e3bf2a11c6a32845576e903886f0b2208c432f55d9829204d2aebc1e50de64f7417c85af06061bea0ddc22303be06eaaeac6210d9a1642ae9c5112ba3573ca4a85050a0e12641ff8032ab9f125c1fe8502ab9b1914298844ca82b) (ReplayFast.packedGroup 6 0x446c3f94b598c6e1fca588c7090e6222dc99788b4954f1b24243968c952716142e98ec494fb451417e4a65a442493a525c6f32ce927de140830306fd27ce0df935310c20b0a4f4d48d084525fe31896b692a70a6410c81bf066252ac16147e58c821bccadb4323851e4692159c2990dbe08861a6863f04364ed200ac01504420c8c3f28ae50566147c55395fd02b64dc454942b386462b9430c87e509120054a2286df0d92254c1a882a725b656045258a6514fa06fc9398283283e0accb13495384422a4a3f2c015288a088419187e512fe30cc28b895292ff5b3456b49538b7e30cc4a98c172c66481c887889b2c7a30a24a9c6370dbe18c439486a91592148cb7187308fcb3344b668c3e86470054a22822106462b944a987e50a3e15f438386c9154e0e743118a9326ae4dc415392db042a056cb019607108a18fc9038b108fcb147c2be87070fca1aac36c8bbf179a4d5c9b892db0c4608540ad8b730c7e581a4a9c9e900291f968dd8c4117ea4dc4153830d02fa0b52191c221002a2b5cb6685172d363102110d4450dbe1b243f28ad704422b942be85bf06460a644a94323a88a1f9456b822115ca16fc2be86df0d920c8c4a9d5e10d43225437c4323a88a1f9456b822115ca1a8430c86370e0e00541918a7d2b262a9a350d6e3292508863f28ad7091251143648c6f15ca08844fb89f30d4108863648015288a1b7c3f28ad716b2147c572857d091246ec3a7862d0d461aac4a982992bc2225445a8b850e0e12242be888910860c641a591ed04420fa4311960311660c9c397943a844308844bf8cec970b15f436f86c90e0e0a643b7882b10b622243fb918f289a45a431f8b85073a50fc9b54b85970a0d5c6364953802a18b43f2874f0d92511436f8ad716b2147c6378ae50afa12244a88953179a0fa43118ced23922dca676c357051e191c90583790d120df4576821101e244a2637c01516b2147c3f28ad709121b2414f86d9061a46ec16a82d318de044c0de91a319d92d663f28ad709120054a2286c92d3633b44fb89f32cd21a865fa8b5906821a82b34d69b19da122414f95930db20c34b368c6f05aa218c1ce81131066128a3f2d4450fca0d2cb3496e7292559b6b4d8ced053e564c36c840d061a31bc30b966d05a51f9600a8517288a1b7cb3486370fca29f414c96e915ca5b8c39885232dd6121498256eb8afa1b7c38386c90ede216cb198aa6add3145c31b86df0c621ca43548ac90a461cc4b73d6e315c959a600a851713d35a6c57447e58a2e5a6c4f4966886471a7419187e4adcb222442184eeadc716fc36f96e18d92516aa1fc2bf094549ce36f87070afa16fca1f51c9869a49ca3f2c3252c0d1a8614c82190dbe1c1c2be8625037e1dc435092070fa21f948e49353249e08fc160832b0b8e171406b8307069a1f72a22d44515dd5a6e316874f0e4d59c614195ed8c7216fcaf6865eacd30a7c18686d905aa0b4cb38964ba28a0bdab1dc3312bcb448c42d49e989221bd428b829f0db227a2addc29f061a0be2a22c015262f1bbc1ac8749262d4e9e45a910b2851335e32387110c5e592a576c31303420dfa00ac01515d9330e1478274825b44dc0964b9b81ba07f48da4837a21e05e48814015802a0d4441b4ae78a2a443a41bc015069620dc57786df06ae2994549863f22d222d43b0925114952b2628a9478802b2e6cb66801491cb18fca2148e183be0be2110cc17069a2e1200acb9b002a13543648ac9044214545539271115220bc97a839d15c9088611090a08a5b4e9c38b422195260d14525401597365b345cd86f5094e335c36f84e90e0a1b2454988e111ca330c53e834305321c6c45488a321f2448ca26834d14ca440c8ca815b15ce0cc48df9349043e0884296848b091a00529c2c16f07fe142a661c6df053e0c3417c8ae503a24b9445588a9114621b442f90f925f62b9caeb8cc2a5f716cc44552a3a5464d52636cc6d2bae2e12922c1fd27fd2e6e5cd8351106e491497d536d8b664d4a97dcad709124bec5775245973620dc92253658c76167a922c2a70dea47b456b848926ca4ba42919445055a0ce4309822b02d2238c92d924500654d9615386f523da1b244fd8b5d0c525114156833926ca1c5c309822b02b605a435488a30066465c99c8523248b0eec26b84cd026249142735237868a0864314923697372e6c56b848919ae4bee9748ba58a562b225cdcba506960d5c5498705106e1b245cd848919ae1b7c532863f22d222dc45a876119e61c5c38d83212709335e41b8aee9737335c5cd86df0c7e45a445a876125ca3342679d1850ec24becaf34ba58e0a20dc3648a93174a2b5c2448a7d15de0d0c14c86df0e3617c4454834d269229948ca8ae6974b1bd414f830d05f22e9456b4cc394ca32de1a696ae974b122436496411496044c92888a913f320bc2504837996e20dc1af86ef2ade33cc5ad861f13f20a9c8f695bb26c64db415695e522be08ac5d281690066148c31c82832d36330c44c96692a1a5b7c2d295b70b5e58ea65bc8372d9a32dab6fd363055a079ab66c17126e1330618882fa996f20dc1af86ef2ade5b3415386c926c64db415695e522be056c0b488990a4659a40f38cc10c361c5c45488a32b6e465c99c8cb69983335466093392b6e210ab34c083062259a2b66c8372d370d7ca9e561189a2)) (q (ReplayFast.packedGroup 6 0x2bc48c8862914990c6e18d8af08f6b14c4937431b8a960054533831b0f6a14c456c47b594ce152c00a831b0f6a1aa48f18ad88f6b0fe456c431ba6422a5436f979b2596148c244863b0afe1c14361831b115622a445192b510da4d248cb83252c06579c1f38aa90ca611a490b8af28637122438287170e36178c18d831d0f6a211caf352b589121c1445488a32692465c19296032dce2aa22a5ca672f3e2bc457c86c32f365e8457986c32f361a8c1ab95bb03a25e9c2d7830d264218ec37082b10c8e0a3c98692df256a148c2a59756a61b0a3cbce52b58c8e5e9c2d7863b0dc24b7c2918a95256a4d2c2a5c8ab115a21b43b1859f0a960eac22986870bfe111a95ad2df0a525e9c2d786e10e0a0d14bd48687256a114c98686fcaf5318bc59c57a78dc24a9c44552b58c761b842bf85af0b7616f434384530a962154429884f10da20bc87c859f231e0c6c3b7848b091a0eb49ff8811256a1292bd2c647051e1a1abcfd79b0d861a8cbcf8ba70ca2148c1b096cb2af233dc093861b0e2e22a441c96830a7a3312bd1c4bf09a95e86370861b0b6a51a2bcfd79b0d861aac351830d06b25b2c17c81d128ca2ea4b6586c32f361aac1ac86a3061a0be40e894651406281c37082b12602148cbcf8851112a151c2a291810dfa050c06e85bb0b7a5422bcfc6c30ec25b4aa32c61b2cb2519438b579d83260ddab48c6c30d4620e442f84b12d221bf2bcdc6d915ed5e660d4934caf2f29bc1418a54af2b1b64584552d8d4656ec186952caf275474b2057918d5252d62989202a7571b7c9d58b72995b0a04186978e994f327c65685b3194d327664e94b4af1f06a41bb578d8b6a16c4680578b837e5e1ab71d6e316e55e265b98457223d5e1e459943726d54b7e36786df25bd5e161eb83c2af07041c0508172af0314cca8e577f86b21d0aa9cc3e32a715df628b8726aef714a437391a6aef31d24933577788a646da883c74b220d5dd629392caaee7149c8be57718a4e1cdc94088b4aedf055404483d707c21122bb6c3b5089130fe364861b187e58f2bb5d63d271e1fca9f4c79b0f8a4fa2bb4c4012a895d9e0cb9137a26e53a2260c4c108915d96244849eaec70fbc2358422a35b11ac32291aca883211ca205761abaa5d7e8ff92e4a3ef47dca6f57498c5e5d22baec0f70ed95d6e1f48874aeb30d14856536d8c4a4db2b68c6bd2da14676389919cad7b1c34b5e566b879e59aa89cc7112271573623995cca653149c994536b8da64daa9b2c6e526c95d5e3679270ad2f18bcb4b51338da644ca9a9c62526a55cae316972aa53b1b1c94e52ef8d964bbabaac07f09055d4e2d785b30b4a3422ba8c07f0bb9488e3129353037e488aba7c5b319fd59be563966f15b55d361478378ae97098c2d443f188f610a421693e707e2546ca37574988f61a22ba3c631268d5d162358446ae870d045b85741add60dea982c53b26095cfe1ad96baae7b1d2c42b573b8b6a16cc5fe57398a3a5bf2b9bc51f2d355cd628997338c621032b98d18510cd5cbe42785448967013402484b2997b12242438cbcae435c84972572d960a30a457b541b8b66305ca0d9180ae571d3c9a357218b665c82b94c52f09220fe4887945f0abe4b8297ec08125f95c6e3a8971aa88f18d42da9446ae4f16bc90557258c6a1972b91c85f23015c8694c9180ae3f0d6ca9e571d95fe16d45825447a88e4602b8dc51d0e4d5c662298576ae2f20343ca8118a33714cc8cd53a18afa4e84a2e5715a4ce2f4a9bdc0f726f55c4e10d832aaddf1bc4b7757118c8a112ab87c4570c3a198259fc61d167d5c361f7842aae174b4c2a2452d912a224c3b090f90a594cde42f9336a66b191499a570982b65c1e1fc850aa2f31c448bc56e78ea65b9ab82c71107f245e4284816b22ed5c0e0d9949cae0306a444756ff8e1618fc10d8874adfb1b643925337a66e1bf2b7dc51d2d355be634d84ed2def1c2c10c861f10e95176363945cadeb1b1c97155ff8c5e11ec1f283dd2bfe51ba945d28b0e715bc62398577070248ac34585ff2de15bce10c8b12ade34b84b76c2112941223e23996ec8a1f143c44756e788f65b9a13cc61304f15bb628896eca4ab149c92a56ef8782135a905c62d0e9e482ab76c5310ae95baeb5b81570ae55ba60d4837aadcf18bc19156b78ae656942ba450782b6141ab4ed14703215a360d485332c6559b60d48380abeb0404afa56698c8216a21dcc5cf0de219041dc85a4ac67146cb13c47b0ae956ce18194ab85020e02a27d35514d14cc62999330a89b4d5454b43f5816e0fd42145445875612caa1fc1710a0d137631a84dca877144488753b58ec233cc190871aa74f18c42898726a65f56c496252e7891217828d2c11305a12fd68b392e4974700848d244218a760fe4210969c8bc32fd42f085e717461c5a614c6c9073a30a2971c5bf2bb54a3628b90f6a4e71b249c051c98c361c5a8d2c06f024945862bf863d22c1468e1069146a25318c4971511b80fa0a526e6c57d263a4b92676c3bb0721334627384d2867705c4b62833a98df4e9ca494c6d87e6144c4bf86a90a05310628b969a8ebb052cad6419b8b02160c6e6875d0f5e06660cc805f033530fe97388949867148cad94c298b7e513ca0e4c178d924a325fac705110e222445a88a90a592e162da859a96e71b7c8d3487990f2) (q (ReplayFast.packedGroup 6 0x2d2e244964896730c34a8a964105f90c6e18d8af4912f14f4980484b86b25aea3f8c8a910be22ac43686e10d861aac351859d2c3e1bea18dc31b1575191e323913886370c6c5a545cd83fa15141e887b08a9759948c0431b912e18fc2a580152f361b7c18d859505621b0c59c92df0e624b4c45b88b50a8a217c3b091810dfa50340fe83d10286186c2e6830910961fc259cc8972f36152c00a831b0a4614a459c88950ec25d5ca06861b16bd2ce62a58015112e14a436f8b390635152e44b86df0636152c45488a310be43e45a5863f0e6245a41a68b5115b25b3454a4b518dbe14ac59ccb3915952d2e9098a6696731b0c951454b8d521ed42a588970dbe5e6c18d86c316724a6461a454b8d865e6c44b97570dbe0c6c59c932b0a962d4259cd757259614ac38b932b2da6148c5a5947b1671484e622831aa2cb1d4cb744c45861a0d5c2de489786362be444b8015188a1d3496e515d87b2082c2ee4cb98d861a8c94a95b70bc622a438b4c45912e005429a8af8912f0c6c57c86492f361a8c44b8c450a4614ec29e8cb92b6e22a4b65940d0c36336a63bc61b2819311657c8b610635225e57c831b112e2d861ac93d896bf2b2c554947b15e5225ebcd82b10d86148c8e38b5f1146465c44b4b5faf362be4a06861b2d962bca44bc4892502225c99c88b309de214445483eb0a8a20bc24f84a1079a03e409f9717073d1a7e45488a3105e217c89183330d3e1a6414e84a12302491437e4a03ac0617868ae97568b7b1aac35196308b774d7ca4490f08a971aa463b431b8a960c6cbcd8cd90b7633f462286df0c7e0d348b488b50ec249445af45bb8636152c66c8a030bc22d843a9801515f218f437085bb22d20d3454a45bbaf361b8415886c3117222dc45a88bb10da20bc42f87610ec6460437e97570b7a16ec8eb8a1122ca1ec28ebc04d00964d928b2c6a90a462b245544cf78a462b225b0c54b19b20c6cbcd86c30d4633dc8b28b6123ae33fa5b0d79b0d861a8c5b0834d188e475eadd81d128c945962a5831b0c7a1b8466c979b0d861a8c44d8895112621b43b090f922ca45a41a687170c36311a8b2ccff2d2656ea67bc54b063618f43708cd92f360d2c67b889511261d8487c9169189a49445b14cf78696152c3708cd906361b0c5b08b3119fd2d8631e86e12f361b0c8b488b50ec22d3c623925116c12d3e3708b318b6a1be22f0cad90d865e6c18d854b140633642f097a1169e1d4c5988014969f33fc5a78c4699b31a8c186835126e256ecb6f9641040205d41bb4a11806e00ec2524a0394220d445014c77a5f22ce2508ca030d4656ec18696df04020de2501c54b06361a8c5088a0319fa311436f863f069a086c8b488b92b760c343ea81d104a60a041bc4a0394062a5250ac30d06fd280ebcd8a030a96284436182b106361a8cadd830d03a2086c31e86e104820de4140820103ce2d8c0d6862926560d1445588a90fa21f5442f823d0472095437e808b03ea071406691d7017d280e18d86e1142a2844bcd86c30d520d348c788b7116a22ec42f87610ec65d5c9289799002a4604a0697a10dfa185c5014a15942a00545089798969f0d3467b45e1891233f462286df0c7e0d342f08b4f22d12856508854b2f364c3450a8b31242633f2598c6e12eea2be250ac54b06361a8c66f8cd90c7e0d348c795bb061a22e40e883790faa0a048b24a118a960c6cbcd86c316620054508930d142a31da986cc4d186a484e36f977498ef2d8c36f977516a128561a58629068a4e5c57c4a1196620054bcd834b0a96484c67e8c4d14221454bac8b6294231b0cbcd86e11422285415886a918ee4c4c1fc88a9114622b442f91230ec6460437e81fd0b761ec4291850b02b621dc5b1521396620054bcd834b06361b0c35486df0c7e45a429688b51176460437e87610ec64c4ca06932b0c2e186c501cb390b5e0ac490981fd15f6281c50185bb1592148c3d84b319662453e35487b496630d2c2a5979b0d862cc48a78cdf19b2463c45a8761253349445a8514f86962bc457c8cf78dc24b9c8c78b4fa76a22d2598cc4d152e46443148b308a971a8c2a587eda56a00523d8c5470a8a050c06e95088a975e6c36186a30a960d64b6596d3115a1d8c3d8454b8636152c5a78cf70c7a1b8410d979b05621b0c35183592b765b2c0e88a0714064ceca0688ab11521f54436885f0b3e167437e83cb0b7a050c18487ed22a6033c06d825499ef5b2c67b4b4faf361b0cbd08af08f632d3c2a3454b8a965e6c54a86c30d460d548a7956f0c125b4c3a288ad0a464dca2a5d79b0d86152c3d8930d2f424a6429d8c34a5331a8c1aa956f26224a6466d530d952e33641aa96a08f635e6c36186a30f625e849868a968f631a8c3d8930d86aa453c30487448f63441c623454baf361b0c2a5852315e25e8454a947d15e5152ebcd82b10d864a04428854501ba12243d888a9105e128409f854a8f6312249a5932b112e210c41784a1027e06541a487ff0f614a66b50873d245b1aac3548171067a184c2855217a5325d5a2a5c4891152228c417919709424ce487d80f90232025c916878a8637152c00a831b242e2ebc35192b58e9a47ca90bc54b002a485c937c74d2255485e1ab831b0a960054bcd86c30d4633f4add81d1242e519467f52178ea65e628f1c50d22290c6e18d979b0d86) (ReplayFast.packedGroup 6 0xcbc361889f0e6a22dc42f86f90b6621aa44fc869065e0d2c43591bf10b222da435ccd9152d0a8628882a090d3311443496cd080e0c6c310832f0b9a43ec00a86df0d864b9499988a911460d2c98990f90e6218fcb948b7c90d343ec20386df25960cbc2e6801506364b9445190f916e61cc456e863f0ea6484c5bf42a182e25b14150485990be21ac203831b0d561a8c97d961f252d0cbe20385cd21f6005436f831b0db21a8c197889f14de0d5c62295bb15fe07442d9863b0b3a21a44358859116e305c5b98ab12dce2c1244fc40721f61b7c44f831b0c42510c919830d114643e439a834b0c6e0cbc2e680152dd22edc3a985d3188a29aa5dbc4070b9a43ec00a86df0636227c91988a321f21cd41a58621288618dc31d88a9065e5ba49898753118a311457d432f8636101c44f86df069a18fc39c88b50ec248cc36c832f176d478e0a1819f23660c22197c4070b9a43ec00a81a9069a227c10d86df0c7e1ce445a910b065e22e43ea875325be0a049c88fcf0332033c9f148bf87f2573244fc6d90636101c45f889f176f4a14582489f917e1b64203831b21f6173400a91e3176e29bc10d889f26222ac244fc4070dbe18fc39c88b9240e43ec18d86d90d46305c9b5913314aa2bfc11885af0c82227c2d34bb78ea62eda8f1c34b069a29bcb718b05061a1d4cba648bf880e173487d80150dbe4b2c1a291e306960d3435188bf117a292451e95bb0a22077cb21952ca3c7101c36f86c3063618849994b3983521d4c35586a90d4618bc8f1945507e2490c0bd8b38a627101c2439690a1f7291487d92d906361884361834524724c4a87dd0fb15194c4e20392d90636188436f86c30d460d149199471114618ec87c8735069656ec52f81e515794b7e186966ca1f743ec96cc6d9158543ee20386df06364b9445190f90e6218fc87d52958c6e18fc5c752858dbe2dcc9c7945ca45b22a4a0650fba642297a462d44f14c1230654e932114dd21de9728ac28b9b101c36f85cd116e22d445d87610ec60c6c972885f080e0c6c36c82b10d862b0c480890523021bf42e285c70f61173620386df0db246fc398863f0b9a2bfc6228a6e8b9b101c36f87310bbe1cd41a58b730b9a4c4ca068aa126762afa2e6c4070dbe1cc431f82b10d8622a4456885f0ec621dc62288c114be23142e64877915a1d8c454885f237e1b7c55e88ed11e217368c085cd0df9101e203928510ee14a487d922c90ef2b4443b922da45a090496c4877af2a0c6c2039285272e48cc451912321f6149c56f9103221e056c0be8a5310ee0d2c94a50fbaf2a0c6c94293972466228c89190f9237e43ea916d3972f2a0c6c94286210d862b04536922d24722a6a87dd0fb25bd4e5e9cb8a9b142a5e529cbcac1245b5e5418d8621281a228c8cb9397250a101c2918527245a2b7a9cbd6cd26ff4dc456f815b26714dce310940ca6bf05fc2115285a50a2c2a978c6a925e1101e942840716154c063a99700880f4c042038aeaa6771a8c31786a70d4a565c23583ef26760c3432295bb26be5234b4b8423030e59029afc30d0d4e1a9422592a92b1606941bb533b8c8a0a3c1ab86872b7646bc137844aa6630d3439b4407880e4c46b73875308f618bc35386a52b2e48fc14992a90a365234a12530195d62b0418d9795260222ac9725301955e4c042038753240e0c6c89985af2f2a1aa43da9311231e2b7c57e90ab26aa2b42988c34b2f314c3611b9094a60322d43b0979525ca0c6a97cd6ef07824b849bf8133232532ee65d935519c14b7e39b87350bda4e7a96ec1710a154a16b658406a4a30d54ab7524388f64a128a7c46b07de191492184472c265234b4b44a389120e74251489f83a2227a5dbc30d06ae5ba2203cac1080e2b7c5db85230d522b245819795063618848a7940d1156481c9288bb70a520c6c5688aaf084a44cc95cc5b115f9453e8a78aea976f5e5418d92e524a22c0c31b88a321f21cdc5db91bf21f65b3454d50fb869a2bf46228a6c976f101c56f4a15868a294a212c64b07f21aa4351853707824b84a2f83e12571101e5819251176e101c2938aea880f4944bca831b0e0e2b0497288ab114610948cb90fb0bea101c5574425976e2bac437842514294b6654d936314d91096bca9251176e18dc94088b50e6e0d2c39586d90eaa114c18d92e5115220bc24486a3061a56ec9a686c32c82044c0c18181084a128a50ad251176e5e5431b9281116a1cdc1a588510636188439586d90eaa19842a482810326285240dc619073a0fa445984571035484e351934f061a0d449b88175242542ae37396b0976f2edcbca4d07861a1a8c1a88cd92af256ec9519792976f2edc85592511a0e4a8c66c8a9a9a0f1b0c68392d38dce123c29592d8a547192c35486a30a66517c1e084d92571341e18686a3185a0d44abc97932b752ede928863b0c6e18fc6838c45176d42ae560831b24a21b0c97288a321f21fcc8558c35155d42ae18d851b16062b445299331068a174c57e85b121554a6631b8736a52b1a8c1869212a4a35e5458586a316064ad4575925110962b7a928c35906361884560940d115a1d8c4519197115220bc24482b10d861a8c985953d0a462b4499c95c50a8a128422e8b50a48b14549825213ac8256ea89cc6a323e530d6454882f091259ea5afc5b12e492d4607c813f2a65))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc2964a2785421b645134b39912e0a8418d86d911524dcc513d53d15a5225e44b8abf2d960a8244bca2725b2101c18d85bf0c420a8436186a328d6225c55a4a278d860c6c20392d914be10945224a23a5ca06f445592072ba9227e219839088531d4c2bb42a1854210a4562459b8c7a166a42cc6e12e411fc689992071136460434b92768d3f06d411645c7aebe163a214c429080e0c6c36188590c42503445588a9240e20bc42f95d523021c0c0de86970606469425044a589125d5cb3e88a88853129418d88590c42101c2d982a10d8610a463e8cab073a5034454882f10be171a214c42905422b12214c859094a10a4203831b0c42503445486c310be0e7441785c7ad8e5622252c4a50636216420385b30b7e16bc15086a30b8e1a7c57d8caf19ca33d49b988a91072192cba993550756428c666469f8c5e16bc32291ad08d61a1c1b5933a8b8f16bc2e3889f0b8e0a84203831b0b7e16bc65788590d3e4d5466645c78636101c2d982a10b7e4c4468444a5880e0c6c2d985bf05421fc468484a50a1a2ce2252c6a915920c6c42c8621080e16cc15087f1195633c4a0688ad0ec622a442f882f16c216fc684862f1446289c1f985c70b8a0ac436185230a8a114c06e92f109f6108c1c99589093e12940a1848d24bd2d86203831b054216cc3f88cab10b21884354979119e25034456876319ee151a3f8c6a30b5e59d4203831b0b7e0a843f88b0694231b8c89347f1a91a1fc242cc2a10db22c323f8c3f90c5e11ac94147b18a22456234fc705090e101c371831b05621b0c9728dcd115220bc42f92732c7a58d407d85c727fd10a621482a1156510a655084290d3e101c5b086490a4632e429e8aa28d3f0d649ec853b154914b69b988a9105e2844456876310be22ac90386212302163caea87030d2e0e6c0fa84a10f62001c9ff44298db22ac2212c5bf0c720a0c8ba42a186363364150852d0d3e165421487f1080e1b64b668c4522ca0d342128a8b2eae22ac90391330b5e513442c8a8e884b10a43f882a10a46101c3549203002a14a4547914f0849459666c82a10d3e10a43f88523080e0c6c36c86a922ca297490180150a52453c2128a60a2cb1654bab88ab240e44cc2d7885911893366296869f08521b64b668c4510ef2a741a68a6e8a5b14b434f84290542148c354972926aa5bbcb53945e8a5b10a415085230d5214b443b8ac9154521de36c852d15a61a7c2ca87f1080e1b7c18d97571156228c90390f9226645a42d7863f188a2312296c4290fe20a8429184070dbe0c6c36c86c30d5214a400a920310b22ac4972852d114658f4a2e90f90b5e2ab48b4875308e618fc345828f14b9216629480150dbe4bd4980972c8d3f10a43f882a1080e0c6c36c86a90d3e216436f88770b665b848c748778a4621dc57f485986962164354831b080e0a8429187f108521a7c1a586a32b7607449668877959a14a497a801524062aaa34fc7f1080e1b7c18d86c30d3e0d2c42c862125ca5c84454885f28ba2bec99d933715552166203831b0db21b0c3518aff262656ea34fc4070852440c0ad831b0db2216420387f10dbe0c6c15886c30c424b948c888a321f233648b48a970bda1a7a42ccaff0b661b7c3619242885347b420387f1054210a429380150a56148c36f831b0db21b0c42c8903120e29bc569921319b22bfc54e85b3069a490a42cd1ed080e1fc415084290a4e0054295852306364b9445190f910b20d2c43b918f0c7e230c4638a61242629a242cc31b0fe210a497288a910b2101c150852710be4a5c18680150a56459457d92a3159d47b620387f1054210a429380150a56148c18d86d90d561a8c1ab8c452b7647b4abc81df272e2bfc4778acd02664b948c988a92722217c94b8afaa72f1a8c1ab95bb03a24b3618d84070d864b32214c40706361b0c351842914c60d5c62295bb26262b6a909c6a924264a8a9c8c6530ea611ccb3092aca42711cc97c44298db22b849c8830d0542148c35486a311be23749cb8a9124264d5c8af835126e21804309822b0452521cadd8107006659040ee951d02fa05ecaf985a5099a0e44acf8429285d4e5e18d863f0fe2101c36f834d22d222d43b09372a7230c6c3618cd9271e18845488adb069a46429c7c6d915c14c4e0e892cca5eb0e74bab92c325e94b362d997a6a52f1b7ca2e4d07824e511243bc6df252d1fc615087f10a4e2adc683831b0db24b3452f887706ae3114454885915794b3620386df06361b6431f834d22d222d43b08876a52f2fd48b44d07ad9a2a323f8c7f114be101c36f863f15724a5c8b4834d151a484c3a98d06a52f4b645fa831a8fe31b64561932106ae3114203831b157a2a342d9863b0fe248cc1a28a44a487516c8c750fb956e14ac55a4bb78c8a111a4f4c9e92b452dfe11f80d704712306460854901b6035411e48c181be036411e486982521736a83879e865f465c96642a190d2101c2e690fb002a1b64150924316fe0cbc45a918511662ac428d8bb6865f21a419784070dbe1b64398863f1181490e434840706364a1436c8b04976f11ec31786a70d4a565cb0783ef284a0894b09948d2e212dfe434832f0db22a72150c869065e1b6454e88690db22b8420385cd21f6005435482a096fb1b7c2d9945b237d227e320875328dd21ae1dd844690d321a420386df0636) (ReplayFast.packedGroup 6 0x51f435786bd05220a3ca96918b2a563ac2a96d443029653cc35786030d7a17ec148828f23a2462c1f082f906d61a0aa3ec585144a340ca79947d0b5e27c435786030d761af42fd85890b0e1a9c343868508a61d4c97288ad0ec654b42d98aeb0a8a148c9789495234954b62c28b00944b28942d98a32a4374eeca9682da9a0751f468185850b120c4418681cb27c6579c1a3921aabcf2dbc2d98b68a8971fd4a098b349a0751f42c28cfd1a061b84181830d27c62d8c3fa88a928963292ac8ccab0b6632caa53d591067951f668285851a1e16cc68954438d5e1af42c2858905f609849dd4d0da94e36c24f8cb071a1a51f42c489f10562510c71d81cd1bf20ae473155dba2ae535aaead2e316e257361a08dea93e316142e989f0ab631af42c486a704a20b4a4f8c9f12b62304c353947d0d7a0b4c4f88b070d5e16245b896d103920be410383571c4a0a0c5de55b19cc651f458386bd0bf6162435387230ea256c416a82d30392021ca6c8eacab6316146008c091652304430c86350d8e1b84aed889b23022f7aa3ec9f1160e17ec2c286a7061a52b42e98d0d1bf251f46098b291cc61c8c11883711c4951f62c285d3160e343418694ad1bf227c430685fb0d4e4d5c731938b25c61c8c394836706e205f473c8e251b5e08c418e8b34a5c734140df8b7093e32c1c306858513e20c342e98d0d25c64d5c7318343068e2cd2971cd0d0b0a174c181861b1802302460886cd0c6a594444d8e6325c62ca24f8d47d2b12510cad895b513e22a22adac589039956c66868b06ab3f0af49ff55898d7a1a9c16a552b86d60be2a3ed47d160e1834686952b26ae55be626834516c5541e01c81f523e951f6ab78715160e1abc35e85850b12455c17d93bb28fa0d5c13081e700fe020c09280270202032468695071b2e38946d78d5d0a8206a406895031bb555be58386bd0d4e0b4c0de8d0d2ec146f62c485872379558e15e8df2aa5b0c34b6893baaa5716142e98e62a8fb1abc35e82fb27760d5ca3e55078eaa2a4aa7ac2bb110953be14c8343058152e60c284229c4f37ec71382331a8538f66fd8e3d057a35f2a3ec205231551e6040807f0bad51ce22b8b5c9a1b161468651bda92a46f2686d4730b7e16c468654738b0a57a4681546f8cb6389aa31c6af0d7a099c13182f8a8ab376ca778db4a89f06fc5b551f79b8a34cc6d180d5027e47daa22cdef1d22162c73e52a7820e53d22cec6e10d8e16cc953859ca88716142e9542fa972383a1bfc35706fd326e64d8aeaa8370f8c67b53e3982230042d98c08a7b332bc65985bf19494ed62da8b00a76703549d4c13f0329326e00a8c9aa6cb0eac8bd51d587c247528bdd1bf22f64d929cfc01515d54e5e9df8254a7231b7c29386c9065e51ca88bd3c3222d4e3e24793a8a70f189c36285b528c649c29b9c6c52f414d1e2489478a67701cc03784dea373191402a804f07de46e2879c06f00e6139a375c6e121e5192632486eb2cc54cde037807309c54cbe32285ff085e1a0a991c3d707c2111a989c0412a554b76370941a8a1b2a64b61850c914b014402a84d68a1b4b7454c850d114a2ba6567852915d12296a1f8a988a1b148c5178a2d114910b62868469085949fe93f80bea5bb2a641aa8a990a464c2c1fc86b125b94c4613580a48eff022c3bf530180aa558a20bc3ef082e0e2422552f195be149c58548a582e22292975c14926b94b66379831aa5ab22dc3f088b90fa2481c312821905320d0436a81bf26a608e41608b7f0586164c1e781fb24694b360ad9370a54718a48cc529786aa1d0e29a8742a5070d1410c834d24bf18fc458524381924a6c99147438e9a1d0a909d18f240745ec44551ed87aa0f0a8e3c0fb0e22182c1ff9672a34b1c44b3c850a8be3121c37385f0a30f0d04ac147398dca1ce28b2c6b109fe1cfa8aec1e32b5d456624492d4997f15f465f51398afa18848c392328ecb1d941984cf78b0a176267ac6272cb922c64588cf50d264eca67ad1690d1e22c2678c61b0e313366316934684a3082c0e4424d84a2093263ec09b00652d8697584f2944f18849c348978e2258fa3f6c35704ee0a2c098831305ed1b6609983008a5b56c499795b50e31127e87881e5088209d2203c0fb008200fc16b431ba28a16b48ae85a685430fa443940fb8d461b0c18d82a1080e14b444b86e3090e336438486d90c424b946e688ab1152481c417883910be2d8424f84a10dfa1be41ca80fb028216cc51385250fd9289e25691b1075e113c09446d9880e14b437186c3112e1b6437c8cd905420ac46788c7c8db3101c150831b0db216fc5134cf18a4a121c3718895112620b441384a126fa46c266cccd905421a8c4254cd999b2101c44b852d054219243518cf1115256dc29183590e8933c618d938f0c42503444b4c7d802a1d3463e4cd995b6101c44b831b0db221645704cb986b255e263ed13905411e3e3c7875b00b60462622c3ef2e891eee0f982850fb61eec3b58b3980120702296c2a106b21a8c1508407112e14b4b0b80148a5b2ce429682a10d465aeca9e8ac696c30e6c2e2858e8a5b0a84351852d0a464c2c59cc359054114b615083590a59289eb658b048a5b2ce444b840706360ac43618a27091220bc24f839b09423f1c97291c72502228c09f8851232e151499c80dd01f204643c8881508c2)) (q (ReplayFast.packedGroup 6 0x354cb3c803d009e10e495394d71d0a3624b61937a9cd7030c71781411cd60652743c58503d207f40fc8e871c3619fc1f185d69cd7030c7178e6b1bda56d415880c31c5e044c7358ded2cf2386c0fc87ad0fd605041844e6b8f5a1fac412c14103ea0af418440c38b0a030c7358e1b104a371409f96610f5a476c74391311d1147de3119434a3b739ac70d81fb104a371406d813f2d4200dc3cd876b2c2659f2412d6b1104939ae4128e6b0f1a16248ed8d33007a026ca708ded1c860afc0bb8dc5027e046407a80f722ee01446c451dba3b647dc73596c51bda0dbc6e2813f27aa4ebe11b8e42a3b70354b534e0384ce4a6a412ce031b8a39ac8f08da3104a34cc8ed836f1c35476e06b93af29b9380e6d1813f23b520966d193f9104a386c70191db9c8603e4735878d02320ac415f94ad1bd9380e0a980c301da00f473587b902723a046c483e1227e476c70182091bda390c118938c904b030c01e80f91cd61e341068825023204e47408d8907c2476a412c58929c220929fccda301f239ac3c68dc5027e04648fbc2b1295a20966f682bf1c85030e01b80c31c06012ca5c96731c3607b4b738dc5027e5ba412082491aa6538c41296e70186380cb398e1b03da012ca0d80371a664ebc8fb4825ace6386c0618e03006e012ca5c81ed2dce371409f8e7f28365ba41248d5304824fe43b588252536020403e84631d02150427356e99cfe4fe4a0d87dcadcf59cc70d8e6b29724784b738d33030a3a0ab73d3af29ba368cb58c1791d054ebe2c48233275d59ce73587b90186380cb398d332a565ac46f656738b1253846f68e6b0f1a390c15f96730136368c07c8119027e5a9ab39c60b0bf65824211817f030a368c6e280f92ce55b4e15f8118ad8b08342c481c8ad63390c11b938ca97339fc06980d901ba354c69994b91b89030ea0d8e7f0406462c06180df01a6386c1318d52a8370f14a0d40c381860b946c481392d4200dc8a9879d29d1030e101918b04825ac43ce87852d8a386c13180c31aa55b16101858903e607246f64e6b8f325ac473556a786de3712b3ecd890b0a161c1e2941b2b623a1c1e58e7d0786556e2538882a837161416694d0a7f3161432a865b0ba63a1a735ce030f865a9c17193f928363a1c0f88e6b03a606bc6f69557861a52b2735ce6b1d12091c1b88e1aa837180c744860b0b0a44c4166940b87b2111a9fcc2e31cd61f0c2c2940b00ca04fc6e28e812aae542c73e802727f25bb474353f9aab616646a981d901c64fe2a05c2e31cd61f0c01b85892da6506c743940b035e4ebe9d78deca817502c0eb8d530b32110473e541bad8a0b8c735814900a2012c3e18211283637b40d7940b03a6354c12082470192386c00b8099059634cc1e2967d0ecd506e108858900820224a0d83c51cfe1d9c06f94e11c355b16b6296d383d607b4b63cded2a56386ab62c0cb0102012c2c287672c260b3474356a78f325a9ab61c4a70b0a161c2558e812f0a39f2b58c2e52d4f53a46c456a18096012470182e51b115a461ba8e88acfb03640668e7f1aa6013ca7c5613878a584c1e5967ba8fa39f2b3cc6bd0d4e0b54a6d5675878a4b8ca6854b98c1617eca5c93acaa6b022cb3a87a923ce54d2b3ac14322a159ce09f8118a85f033c06d8d4ca437180c2fd942f243559b62d985b11605598606d8194ac93180c306804f00a609fab21c5850ea6174a080c03f0b12161c0508101006559068f391fb8f520652609d1fb18aa5d0c60951b3a3660652b0fd61f1b8d58fe75683d11d25104e2c38412ac3f36cc2cc8ddaac270f3c7404def9cfa162c6f755f3846a08dc6f255e98b1637caaf2cec51d12162c6fd54a79a1a376aa27ccff289e3032511c60d0d7a529a4f8c9f114461a9c8dd55dba6a65794a1455d587ca4b8a3f8c6d30fe156c6108941aa5c7083c67b51f99be234942028dec944b36d41188dbe9447288c51282110c1a161418685d907ca4d5c8fc91fb1ca147e6511830d182652b430693572b6128965118a2523f24b8c18695d51cc54b8e5118a250c1a0c34731935723f547e65118a250c1a1af473195db295a37e48fc817b067a47ec9718c12a3f747ec1a38345179147e65128a23295a37e4731860d1a8208dc5b88b2926ae47e2aedc30d14455756a56938b182557366978e43080a392aab7c20503cd47161f28cf6981308048c54a2393e24714ab78c091446183435e86a705a64d5c60995b1abaa3152ab7c6af0d7a50bc1b482f89813471451186bd0b0a1a9c1698a571812535c1a381811bd638641198d2ea4371614344868507c6486aa96c1f503f23792a17c5850b120a4414781e6a43708142ec51c594461af435382d3238a510c90d95db1651486e35e86af13e24714147829123160be41b5834b0c1a4d5c511921b0d4e288c35e82d318262f241a28e66a38b18349ab86a714461af4169858506ee0d2c1ab91c52436304c604cc011822302442c8bdea437486c62a92e32b99486e3fa8347114637ac89181bf285231328e2cb6316e22ca458a8b350c424712511c589039a1624a7086bd0d4e0b5402094f3144a56c47128e63243603fc8bb952d1446289435786bd228a2dc417c823506ae35045de8099285d54b630693572ade3412a95c58929c151f62c2858709860f0a681cde30b16380a512caf91a0616bc4f88585144a) (ReplayFast.packedGroup 6 0xf4301860b08a21cbc2aa8165019e3562397c0cf1aaa1cbc1f08d588e5f033c9f890d91aba3564067801327e20184065857b1a96545c2cc88170f924f1a2bdc0530af51cb602f8063285d163606580cf27e205946a983d5086601542c6947d1ab1163601e86af0d7613442bdd1d3288505960b2817f009e31f401e809922ee03d47418d9289530afc9bd4165a8de013c01e809922ee03d49f8941b21b21624a70805900be018c03080cb002600ec35786030af610e421a8e0d1a063a446cb8e0f1b5e37e468b83851c5e3a3c0d78d7b0e8a39e44f8872d0e5e37bc08c878b0f22203c3d187570f7a0eb404b8095225a53ec254852b10ea16340b283250ee137be6bd858929c237e415f8e629a0716249f894e121b2026421c84351c1a1af435386af0d764694a0d80610196004c1c986031d1e1d144f880c9048252cc6818def2a2e166440b87c903b152ce56c852715ca526623493ac9d1f099c0644e0da7e2506c00985851c1a37dc7478ebf0b16166457850d987c64362a37c099009e00f48bb86bb0d7a049c08880f5030e3a0aa17d54f02551f1e3e381289d07049c02f8063002610e421a8e831d1a04ac1c2954ea7e3036c06e942f28de38747108e8988364eb2701c1e903f607dc7014ded8b0a37b2209c3c922a50e9e1e591528027004c9f880131d1216241d381e90392104a743c5892986538490c4e038b1207246f245c781ca380a209cead03ee37ca1d3c013291a0e9c18194cb296634ec2e380131d4a104c74980dd2c7e543c74384012932557c6d495612a7e36443bb876b29ca558e1869156aabf004c75284132c7e532c69d83a7060652cca878e870802171c74980dd0b12021c0be94e50ece478405a81c91be608dc72854b3806e00e401a94b31a35543e70282e51b15532e0098ea50b0e532aa69c0f90ed90e9e0098ea529a6161c1d3841f1a75534e2e393c500263a94209963f1d5a534c6ba8e352a1e5234745550f83fa171c06a8035002601349ef8777006a1d9c3c685890b0e52641d38087080202c400681190392558aa69c5c701aa00d49e280131d4a161c1d3948d080205f46d4808d01621ddca6993df1d15534e0fe8e34a97307ec0f981f91bf2531c71d51838422460a960c6030c1a16142c4820303ce44fc17080f3258152ce69294c71a5528062c285bf0b6a2802717c0511c5d52be36a89f2a95b07ac6fe546f81b60354694546382763642702c04d00963812743ce87002550d69cf8ab8a78b050c71a4d5783d2462c90c4c9981ba355a64bcc990b66325a605caeb002a2f522e3c0130b8e4fc47524b278c0617ec3438b1f98063ab22e3cb1f278a004c2098b270c0617ec2c4818503065264043837506e6562434381cb29ae50d46018e251a8238ec7318df9046a171c6bd4c038b0a534c605966d0b7e300aa1ac5870d4e44a41d34b279d12004a58fd4350025171e35e86a7037a0af416b8b270b8e2c7aa1ad3f11b9d4fe61089146a78b004c9f88eb09817161460594d2a75f180c2fd85850ba64b8c344532d8d5e180c1b483750e8148ee09c937aa3df18941a2923aa3db04e4bae47878f921e1a8edc3751a8544c6301860b089543662c2867f21b13a262c3951a9d0f161c1d34e859d8a51bc7504e839d6a3a342558d928b8f1b3431085c69d033aa474584ab1b2137160a3935c98fb01440838c7c9b47022ca9b93c5015d362630586030899004e0098e829adf0f5ca3e41c1aabe55a2009c0131d021584744401380263a02061c07100e633da009c1c1018612fc6c480131d0533ae6758aea838313547404013802635bc0be81831b4607046e24e43809e4cb2699c13b01fa52ba0e0c13b002635bc0c38e431a6603540e091ef29bd39fe34093ee9cfb092ca594e6b87c21392675c58519d538be07f91769c3703fca854ded8cf6174a061ce8301863a02080c04f0201354e2c2858723d9030e06180131ade1ee60a894b68187030c73f8e85002635bc2a187b88187004c6b780c30f73060c6e240c39cfe004c6b780dd0186368c3dc81431c5e531c6f681870332390c69987ab046e4784a6e47b98186368c0098d6f030e390c69994b1038308dc11a96c68187004c0be8d6e8027004c0618e2f022607e40fa8e1b2cf237b2009ce6b1cfe030c71781410026362407b91db0232070406f94431c35070607b80491cfe030c7178141006e16142c3878b0f221e5c8a983c5079239f41e184a70255004e7358e7f018638bc0a0803700a24fe47438791286a44c46a980470ece1ee4a318ded057a543c08c8da301ea004c0e08c7d275e34ca63ec5890b0e00f463e54638186044c35e86a705aa56d2898ce870f2201440618e2f0282518c6f68041254e368c07c91310231518e743879128c6386c7358e7f286a4fe402880c31c5e050401b82bd2a1e04646d1800700264a9c3b3803d0f7234cc11981c0a8c7030c71781132cf237b4a878da328c65682a1ac0df01ba386cb488dc49d0f39aca5c8e86a8370804131918a9d0f39ac73f93f9018638bc0a0803722a6013473e8e8707ae3a02743c0371cd639fc9fc80c31c5e05048a9804d1d0d4fe61e283c91d0f59ec7404e6b818639ac6d180f91c5e476c74393fea7ab023406b80aea3b7030c71791318576390a735ce6b2d623712735c0c31c5e05040898e6b01b603540678e1b1a66))) (q (q (ReplayFast.packedGroup 6 0x1d2c9b1842d00ee01ec37f897106c21d34273870b0d9200fc021807900f6177450293dd0afa286437085b323023df48668fb5217a225424e8325110d1bfe21686ff0e9a005237fc07900f6177421686ff115231dc429807700f6150427387b70b7e1dec7da47e9846e24423bdc03d1e0a023402190cd048201dc03a807900f60d8400590bd0a8a55041a7c77b10020d3a3dbc749141d1bfe216885f0dfe1dc637085b523011bfe03c807b0ca21b242eb962b0dfe17749ee46ff8a7a271a2ebc5af0b7e15ee9ee89fc885b26c43a4874b136a26b436291c91152217c328842d0b5e16d49ee89a8885b58ac29e899e880f1b14a3543c38da649da1c6c51d0ea21c9202bc96312a2149c4a7401da6a60d04532400b80ae022429186512a52002c48487070ca60fe446a838d0ee204d446c85290dce121c471842d11a223a41ce801d27ba1edc2d788cb22660a7c203920711fa0c0c44d86fe803b23a446c801d0086148c1e188ef088e11cc47b85d70af51ede2be838d0de64f740f285af2266216c3b7829705320c041ae88cc8f1f485cb1e4771ad7e240c881815b11aa4d8c4668ae711a2113cbab88cb11460a641a191230662086445e472f8dea03ec14f88968af716c486384ab1f3110b601e8043085912a61ce9104801715ec291865100ae02241ab88dd0016242429388e309524a4446644a991aa465447786e50afe240c3848489071a1cbc47b861b0e2e22a44448297053212a4465472f851e1d4c23985d90d151cb630d91908af7148c32880570112237400589090a4e238c02b808926c6237429191950e12194448488d511de23344748489071a15fc372844f11960a643b7885b2b8e234460b88fc89530c34203444f81f60a7cb60438d8d9223f202bc5230ca2015c484433d80a6014435f86b106010166029804f0c26181c13f405780aa014c02785230892194c89283f927ae494c13f82810696237c29388e708e623ec47f941511d5002e48488dd0a562362004c0e52dad001e02b800b0012001c0028059057e1e3c9e741c384020da417b41658dde47ca031ca4b1a0e0bea02fc09900c6017c6bf81851b25017e031805f013206040c38dd280bf018c04c805f02ee05fc6e9405f82ca018c01e809900be032c00983930d761af42c481110202070c6b08d4501ee034c0688dc91b6a0f84a7090d90af636c4a538db31b7e0afc08c93c929f5070e35d86bd02220594031805f0b1205540c281c301a6034474b856d07c2137c2538e2129c235dc72b84a91be9070e0c281011ab505960318165030a3a920b2c0991b9d040601e85890b0e390a031c06301ae040470f9443020202641b78dce8203018c06c81011d42036404c8dc901ae0dd470e4101867a018c06b80cd1a9a10d40b2815507c204040e1433d82ca0dbca2141c38d5e1aec21c84d709bd059603180d7019a02646a28db5087210d404c90d92836587c6ed8dc7009e35fc1f080cb00260e4c35786bb0b0a375c26b84ab198a271c68691d3040e59e40a891d48203018c04c810102ca15b42af8dd282cb036404c8dc90ade3a82080c0990202373c2b38ea48203018c06c8e9280c7018c04c8d211a7615bc6a1406380c634d40808d3f13ea34ea080c0631a6a026469086af0d76148c08084d102aa52f20a6c7970255040635786bd0d6a1614353838d07ae34ea031cd1d00c6346c07b81010956004c1c2872c8203018c68e81011a6e037c6948d1b01ee0264690806106de59e469594d727fd040669f810108723462080c0631a3a04040688d291a36017c697937b05620afca6d8d248203034c69b8d3f013234842ae84a71a76055473540639a3a0264690814d00c6129c2558d3f1a7615640808d1901a639ac69b4101894e0264690860b0d76040419e8d370306037c2848d29265a14fa031c0631a6e037c694809923b63482031c0991a4200fc00983851a3a017c03181651a32034469490d91a8205d468f80fd02561e7440983b10b32349c029820124b2554c69d416580260e1468e81011a3e03f4396409980c6004c06a80cf27e20264a678d1921b2506c6a08d27086a34d41c2859902ca34740e18d1f01fa0cf41d8844f29490cf621a8d35095610e469f41c3802610d469a8385020210e468d8d3f095606beaa8888282cb035404c93f1299e43646a080cf1a32506c69384351a6a16640d7804f254e05920d7c0130b0a01040e189fc82cb026406a93f1019e3464a0d8d27299e43646a084351a6a166402780130d5e1aec2c281af007e0514a8e8439099a475410381648387162c69241af81325a1a0b2cd250b162bc208fc8192a2d02669f880dd0196183435e85890d4e00f4a708165193237c404c8e4b035e369419e811f1c5e3a3c16c8d711cda0afc18e8a72835f004c1c9860b0bf64d7c05d411f81ba05949f880130b1253846f881af0b163a7c1078c99009e00f404c917701961aec35e8111023e061c04483e51d4906be06e858927e253840b28df11932506c703804f007a02648bb80f51c96017c30686bd0e5e0cdc0d787b70f7a1e440e18d8d1c5e5b4c6b841c380be4fea0d7c1af00c2032c35394fb03860d1c1a080bb2252312a397d3f106c6059406e93f11932506c7038e4b0b1253846f8805f00c238c415c87e929f516360d780612a09059606781650b1a4fc42c494e11a92) (ReplayFast.packedGroup 6 0x16fc4bb403d802e26641ce89b8802f23f415b8079002e01ec2ee86df089e237431f800b00ea0a5420188e9007a010436386190b7e3fbca248eef209e0ae43f44403802e23da15bc01711ee237401fc2831179005e2018017117a00f43a7803f056e08cc77d42b7917a005c3a7803f0082401201fc03d0082498200bc8bd0082010c15b8403121e0d043a78017007e25b415f896724ce247200bc8bd056e243c20188dd001601d401e801700821d3c48c891506a2577401f82bf1fe23b9c1b78fbb027e45443d4879729d23e241728fe5049e0324790403f807e00f40208f63046e3b4248cc03f00820ae415d8f62922b00fc0208ff9057e3dba487c4032e56232a201c40312050ade20182b71205127614c8220856f113c45e8077007e0104021807b0e9e46ec73290051eee425436182b7037e25341ce894b214e146427342b78e0e255450589a5057a0adc36f849d2745237622784030016250446e893b0e9e5a6c499800b127201dc021807b24ce147449884e7073a433a46ec00b1266002c497800b121e002c49c81bf001624e430c86550daa15f4383803f0082010c03c807b127a177436f85bf283e16447b0900b10b61274a1944038016230c46e8971080622f4465935111d1237646e84030c36246448d844f13062452468c34311a1246e005890f1233002c46188dd080648dc227894926a225b246ec6cf0d9a2692468c34d1231233637388d0880723340058933119a246c4bc88cd12be26944668403068e2532201c2170c7e23744668707246644e44559207129e100c882894c929f48cc45587d111ba085c31f870722720fa4313823f037e5b344a74983a3ba48e24afc8cd12bd25e6466897112bf002c499891b134a47bc4b349258dce14a4a3848dd919a237446689ac9233086c92f48b1868a22c246ec03d00865a5c4bc48d18a521cc2466c8f7089e234446686df12be5a944c9892512b2282a468c03d008622d43b097572d2e113c4a587f51231233601e8043119a5a5c46848cd80162334b5788c2919b002c46197571146465c1a688cd2d9a4dc49dc88dc92e303ec91245e18bc222ca4b5c6cf0c4e4a244594965a34e25768b391c892b30e74216491da42a25922c7c4c309bd15ee31b865e885b1fd48ff9104864b1b349314057809247b2005c0570af60c9403b807500f201ec005891d1156228c90390f9237e163c4d440578af622f41928057085a1b1436f807700ea00f4021807900f6002c48e8b7d259622ac451920721f22dcc4ae85af27ba28644ec9697130e0e7497a8013220a271c397895892bb0c9402b842d0dbe2474494c8a910be1b1437c457b864a01dc03a807900f6002c48e88a321f246fc216891d0af616bc454885f134a27f4b1e91951385247602b88bd0c5210b43629363089e27ea2ebc6370c3651c2216c92500ee01d403c807b0016015c31489b10d9e0c941ab842d0e3222ac451920721f246fc50e93dd03ca1bcc2d795bb12be4d4c505442d868e113c4af4057923a015c216891926c6175c01f803d0032005c28f8173031d2476494805780ae240a2ebc631007a010c1f985130855015e2168057089e25544c1936312da0d04ae38a0b00ee01e403d84e7214e1d3c2ee8a05214a16d42eb4057864a1cac4b8891d0a46113c4a58c6d2b8e015a48ec91d12e225743a88519089e252a4aec32500ee010403d84e7250a113c4b5895d0e9e40524b8c97111a9263628e8a0e92e306fc48e8625064a01dc03a804100f201ec005835726c65b8c4ea898d12e2571c1a084e71ffd275636383250dbe1d3c905828f0b5e0de42c88303240e226c37e496b837e0c9403b803d00f6139c942895d0e9e0a3c783823320cd24764c9959312be06fcac9895f123a0d044ba91290d564b6a48ec077008201ec7ff90010a3a139a216c903085a23522c7c35727ba079437985af2b76246c9a9894c885b01e403b807500f6002c216844f13be4d8c48e88e900f201dc03a807b001622cc421882f108a481c24486c9064a1b7c383857d073a188cbc38c170b1e128c44485af056e28da48ec0410086253c4ea891d12d629961ce81bf06823fea51bd3dd12b1277e505895f13be5e1c0df8924885b100403b807500f6145c51b84e7085a43a43a78482946f145c507c03f007a06a40c849fb8fea1c641a2894893cb14ac93149b587d24ac24cfc04924f925de01e80431e1a434420290e292a306fcbb04899a33e0a9c8ca81e50de62262488c697234d23be2938b7291d715f48f548e3846a3fb2400c6210c3628123bdc61b0e391bfe313928e864b1dec03c807700ea01ec9b18325001625dc4dc844f12c61bfc475892d1002499c28b8a1313325e2c4f248018432258c14c8a370fea228c45691230ec60cc40ad88e3032606a440048eb807e00f40c8807700f642a4850855909cd238e01f803d031120062a389fa8ef70c949b1844f12c61dec4bb803f007a010403d8a13125a06fc0c4818f068255547ff47b7827e050c7b6477b864a26e451986c926c625dc0ad877b0ea21bfc3a98a37145a33c445191230dfe113c4b192f712591dee192807700f6139c9b189770dfe00fc01e8041089e3ffc77b8f7312c624b415e823320e20dc482546ff889e258c1a0892c885b00f4021842c864b0c949b18019002e5a7c0b9442dac5a432a192d12b11fa)) (q (ReplayFast.packedGroup 6 0xd647184e8f8a4e395c5804e838c8a18b43a786829cff07fcb2d4e6d8c5a1d3c3444e5794e2090429389f10a4a148c3388ad48ba30a0c00e409d813a02ea0eec1dd0ba24832721c3e3090519c6379864b2cc646341e0935503c6081468386b7146e0fec970845107c6039c33880a49a0f4d548c6820503c60f04379864b2cc6341c26696ef0266052c50c8d1f08a129c62938525160229c48ca8ad49c63193c2ea4e2f8a3e02e49fa4e21850657ea70ec7092eb5383601a803b1dfd37be30d93832ef5373680c900f0b323f926e3c03500723b8a69ac6211a6a48ca6c6c0eb052909e613c95a29ae31b3c3964d5b8a3615d26a9c6d113c9353601c803b0daa164a6a5c2c3246208fa69ad1ff1a69352636784892ca620c440e80350076189c2054d35807200ec36685929a6303f40b04d2ba71a0afc3de87911271002e00592c09a3f002c8ea4d1d80164a9a511c00b1445346e00591bc9a33002c8e34d1780164c02686c00b222d0cfe005833e8fdb002c3f64d0780164be2346c00b0d19340e005976e99e7002cb824cef80164cd2676c00b2519338600593c299af002c92e4cd18016335a662c00b2ba532e600595f89933002cae8448180161202424c00b1091324e005959a98ff002c8e94c7d801643da63bc00b29292df600594f8946f002c92d428b80160a2a519c00b24ad28b60059258871f002c1c74a1d8016474250cc00b2325284e005917e941f002c8bb489180162242505c00b227d281600591348067002c0194089801602224fec23504623b824fdcefb046640124f9c30d05b5277e00583e12395276604395208e8f14cc3a349d58c4a5bd2321c6d30c8525b631c896c8827013420949c78e1245624e1d5e9002510963628424937318dcbb549678d9a259a4d8c625295d257e308895e803b086400e44a38da6128a4d6c6c528c926a63678cf292970d044a549a58c46580249cc1391271266607c94ea93270f1caa6400984c6002244cc35d1131001e11b8006931b033ca7b49878dde32e24c1c49319d90aae1559680861f03ec187497981f64c1a4bbc0fb2b0d25d607d941685a703ec16942d981f60b6216ac0fb05a91b6e07d86da8d4b1a9435386a90d460b1a4b8c0fb25391d1e3a996f08c871d1c321496d8c3e50f24b4c6e1288d0fc631783f092cf1c146e649638d9e4b9a4afc60125512556384960692a71b2cb12494f8c8a563a4a6c6d52445252e36a895292931b4467749458d8e507a054c60b0151250663f8012927b002c1f2820f23bd24eeae085432cad24e607b8118926703ec16d441381ba104a498c4050fd1004609c80f709560044a5d45e58ec2442c14c94130bca0caa48ec30105f2042caec490d801605c487a833e91cf18c48a046f1809e0154224890d0de214fc47388db00aa013c1fc844b0c8a23ec32588f32ef622dc42f88d70ee223fa378c90d009e015448c84490a46443c48e88ff11be234c36f86f1120e246c39446f1a2da46fc39888f30c661bc4b31492f96e648f4a0e491d80aa013c1f78919123924b68df88f2923b108c01280730749246e037805500a201cc35186a919a124662fc85ff08950cb61a1832c922b050c37e428d80a6013c028835705ee0dc413a40e188d20a3422480e127cd243e45994372265240e63b91672ef523de8d6923f041e11ac32283ef088e5aa41ec8cf6898b1c4c1f7846b0c5e19142c2947b0782467447b844a85d70bac36042d781f60b5a0a4c149098a4f4a47ec0131a62101473648f7888a562a474c5d12451237611a93d48f0b002ca9c43ad89564792135c0e525360fbc13540118f0a204c05f801107590b161c283c70741082610482c5293a1774166864122b923661e6803b01ba050c3b348d5a67e14fa465c2f7268a0bea461c6df0dca338245ec6c50d9e324a420c6c50da22102400c3e11cfd1fa606a953e8ef31b8ca2e476d84960924815444f9e563c941238f3a80f7115c93d8525232e5cba03ccca5037e1b5431282b113760a6410c834100f24d4c00e89f32446216c432814103f2448c3e9833116fe08fc07c93cd0eda1e441e287792a7e10041cc83a91ff650c4849407980f232943128cb5063226eca25834104320a640df86d50c4a22ac45488a3240e1f443f09123220a08e45bf94ef05860cc41e781f90282534a03cc5af068232940df82b127b2564431686410e9e1a1414881cf200901de09e908480eb05e40838dc5290602849b1910f02e5010e17d826105f900fe005805123f900f62e78682803700d406a95268017113c00540198c26109a00bc2832385002e00b80430016230c00d803f0031006e03a88f680330d64a9e803d0c9e232c03b807b0dde585c3a0801906e2139445e83472095006637785d50a46006403b8135119601d4005801b00f20bec17b82a703ce20043f49413115223f446c95b711a91fa64ba896712d256dc916403d807a240a201c6ef06be482203ad6cb002e010e03b807500f201ec484403d80864d0c01e42b7a0a23bc411b8ff080871d2401e40418daa4cf201ec017142600f4519874f145a16fc005894500f201ec2ee844f12c624b40058075008201e414181bf052a3fba01ec017007a499c4cc403d802e0adc4b18a130082010c200892d037e00f480642b7802e28cc4c68a1300ea01e403d972b2e8e17742418a2d1332) (q (ReplayFast.packedGroup 6 0x36ac26881551a2e18446c3918f1cea22d40c185e5247635b2308c7110e262a443088605069a298c0ed87ec9b57130c73980751b560c747294e6f86da0bea0a9c1531cde0db475141539d3a183c302844d01c6111c1a587110e1e1ae43568f6d076a446c17d830102a6282a88dce9d0e221c3c7b684c31d29445e3078605089943de7518de10a863b0a87ac5fb0c16109a812c6050c1e111a175d15701f60baa80dd01f203607ec0f69024a037407c80d81f1208d407e0f781fd03f2407a871d02703da4122868c2ff0175433e0a19506a197052c68b47ff83fa599a1a4d655063a1e4c3ff8348a18f04e42e694e899af0a9c66b50bd89124e42060c489018127de2df95da929b0a641a0801d13ee2532006c24900190bae25c82ea93f7060c39242b7856e49844fd50a597722c42842c7512231413e07d85850de650b2458c2191161412e31492829a3f013c68f502b87b64fba80ac3c92a5d403e0da81caa01b07f401b814127bd402e302860f0895400e01380c89fff00dca664ffbab3256f27f8c04904fa02fc000875e8efb20643be4cd38e0a334a7f6c08322353f96016802704593eee0df924f24424daa7dad77b0a52447a5a4cfb50a4e14a45a44fb596ae14945a64aef81ca022256bcf6d15ae2bba7ccc3ef0c96112a776c34d14bd3b96028805305ed2fe6427854697d7014c102808897c717fc2fc804f00aa11425f0cbe30a4e14a45f04be397d614ac5f14be997f22fc42928be8974b1b4c36b8c0095af2e9456b48e391c608c411b8eec91c7238c77248618da61642020c04110c244127c4c2371eeb162c5264f738102021c14a407997be2d1c03c8c269edb3db4571852515a93db62948527158d3d8e2a190e094e329c45774edf807600e401a8ede9ec316c4aed46918bc61a442774e578c8a132a68cc0fb071925261a68948997b0a8c0e442d7a28a0b5a608c1f923e90ff61fe8d1892f317e418d41dd83ba102e1a89371061a25e4ac041dd83ba22345ef8c0103ba2234594862526c62dec9b8815b2d9a2fc420587510e9e2fe46068c110b7e32f471086e110fa3a3cb45440b911a0774b8a81dd111a4d5c30096cd17e22ca4312937102b6457c2009603073a269472b8845181a2074b5c930d0815395eb66888d03ba2fc4afe8c10997b16fca2e8619113621bc7108b2892f305f44bc4b638d921bf237dc6c7109a217c2c886fb037a0c0c169483f907e1512538cab308ae2c1a4a2cf75057a400a390cb6b28e62d0211dc60126ad0776b66888d04762d8c0ee8cdf19ce06fc44696cd19be1b544f3851f192a31ac79d8697197a4d5c8af835126e20a9c66b86010c2608a4115816902f21c84019837b13060c0cb5c894519c9169e2448f3a83bb22340ee8489158907764468e57194a395c11d851f111a318c9b8815b26ae08ac114821526c6457c5b186250afa22341f48a7109ea211490393530b5e05a44de8b952b96564401981dd0de6169ca8685a49e770e7493a936a9caf2d8c446937102b62be40df89a51566147c11d4b63847622345b1851d16b92d8e4468b630afa5b345ab935726e24d8c10a815b162a3cec28f8b410c460fa4538863d16d2395c7e38b469e7712245a3423b8476223452b4a718e1257ba11dc23b111a2be211dd69b2d9a22340df937102b63cec3848a7116063d8c3a88aeb1ec21ca465986ab0912269496d8c851776085c31c82830476211497884f0847718940df92070fa232fc882964f04753d8644681bf02b63d8479d4f638e4e3d866598631134a3212538d37102b63cec538969b111a2c1a538c625111a16fc9a9885b109a481c8cb887f11360d449b191190ea2326c7108b950ee229c499c4f3b8c4a5a6cb66888d19ca339c2df9353109a21fcb66888d2d3633949b18e2117413cae31296708be31b5c14c85f0998b14c46624f25810a4c22786c61d08ae5c924aec95d2ef52ffeb318a1e91d70a644754bdd97ba2ffc36b8ca0976318ec31b8bb0820b142408281249e0b03546994eff81f2567a685ca4b04c132a636f85270e6117961a185e49917124429b8d06978b037437e86f9122a4bb25dcc5eb0bce5b925d9d53d0269058e07e8162867f05c419f47c780a606cc64c44c58dbe1b9457e40c1898a149c963400f853e0b4a006c1ed27d21e0c060800d001e1f1a5d5c34d26ed2e4610382d2970308941a9827a8e73089c67044c58a4e22ec94c84c526ce2c0a262c4c50a4e22ec9b388ad175513163a7862d0e4e2e04262852711764d9c39c8c8b19521cdc31f919517212eae39a86e70e721cd439b868f0bbe18fc38b8bb89703149c45d9360898b149c45d87370c7e1cd43738bc5115a2eac9b387390ff62ee4b9584c517663014a148b66898b2f1429388bb0e724d9c4568bab0e6a1b9c39b863f17721d3c36e92990ff6131477f8b812852294a5dccbb91a152f1645d852726ce4a645814babaee2177ca064b8998922f149a98b3297032e048ca8c2c898b18cc31f8f0526c61c4cb318b890c624504581846b172e0a9c66b84c50e421a225c4c52717123f1c5d54f058c7e2ee6667919517712ece2938bb30e7318ec39c4bb3952e4d8c5d94eff8c5a1c8c07d8b7721e207941478357064610d413a4eef81f65af42fd87289dcf1bbc95a4ed18dde148c1ac930a9d1f148c7688e8e9dc3044c18182d49da3) (ReplayFast.packedGroup 6 0x31c66388d889d8f1bbc7634d1d84163fea622c645188920062b588009307013c68e43f787ee260a5a5c62316951eee01c87baa0db1b1c9d041c181b207023bfc0d50efd418631a93869093184c424505d91be235c47986e52595416635c82faa0af036c06e90609b8311246c492269b7737046dd4f41800652920b1c09102c53cfe7a083cb1e7d3c267848f529d87194c7614c75ac461642381c26f2285103e3818c7484e70e4c009827304e2103a829c5f90c0209da7c7cce12cfd2b960a1813b1f1d29c632a8a7115ca115c9428aaea08f04ec71c5043840e3fd2812c0372469407607895109ffb45c43304ff78c32187c5264ff5997a073a63dc0e7253531d663d8c749d570d1c7554d399a72293277cd093080a3be25f0d095080a3bea0d3cbe1034d3fbe09f81431edd3b6e14a837c9d973b6c7654fe999260b627bac0cf01aa3b3224dc4ff2bc50e2e1c5849a9ecb2a1c51f834514e53d6e7ba906c9db73b6c7b282b91eb52f8606d8be09fcf04ec0a18f909eeb40842cc905e8f375ce43cd81249e134efc7844f71887e4c42789c1f923691db67899342889f0f84241424f8eda113c12790529ed7184c2234f6787f20fbc290400d827a003204dc09b0175006630080189ec713ec2904f5f9e46061c87a4f238bf6182c2114cbd997a0b5278dc2ed04fd32f665e82d0849f093c80e4a0f8d7a1aec5074f1999260b52789c74d09a93b6e76582bf05763f9a691c0491a452e9e0438ba69bbb020403e84e2974f020c27145b78b8216dc5d34dbb9b7637747f381f7208d1db63b6844e98e327d489846a18d96221c35047038b7e16d463847018e021a3c3814ed78c321b1ca2b945c859754a416581729d9f28642254ecb9fd2410c15e8f669a6f3a7c6f88f891a6d3b261a28b209d8f0d7c9ba4ec384f6184c2254ebd94820d0c52a4eab96da0d0c5994e9d950a2a6c1a08a5299f733ec74e8f71057a3ff267dce9d05760ae47af4b3f8c36187c59f4b77af1a581467d4b7596ea0a0c52685bf16492dd65ba85bf16ed3a8e3688cf09d3b3fd47b582bf20dd39ce026804b008e3c8a729c0291ca513961f084e485bb0b74360860d1ce5348e0268d2296cf16fc5b34dbb9bba36ea74cc6550b0a174ca2a4e95806e00e401a8ece9cef00acb064d29802634a470c8e251f12379272fce5f15ea16d45784e7587de112a739c27b231533e62e085c90b6e33e272fc5bf2571394e01681729c9b28cc03f81ce9c73024435b4a0f8222283a719c0dd009204ecab29204825b04ec09681949bbb07ec0f981f91b823fda6ecd15123d254da6e8cdd120b20f1c82e4dd1879e0f2c82b4dbb9b8236ea6e5c0a70065370616d901a9b7707d40fe8fee95cb2aa422b8ae486c30d8417b4db780a608040444dab9ec643b26d3c1412115366e02c95a29b2b07bca84466581ba19926c7c3cd074116e62e585c30b7233e2577c04f15dd361e16580ba91b307f446c4d81840e08341684d79943244920d3c1a71e32033476b4d739ae635e406c80d31d8d35e676d80cd1e3535ce06a80dd019e3b2a332c0cf1e950e9e1ed83a6834f03540678ec88347068c0d380888cc719942ef8662874f03b41d34d6dae1a120a302c38102aa18126b1c3c921ad34e62df85b116cd02d611980b49a47011c7894be984663dd25f0c0d101ae3b1a3cdc0270175139629e84e48d6f590405f43a7859655b2057c04d074d00168f08005015d184607684828b1f1bbc14f82f8823b05049fe811c82a718bcbb1414d8e221c342a09025029a054c2c785430d6e3a546b9818702fa0f5c0a8852109be34e46d38401094e130c3f48d8f0eee03f43cd94a48b1f054c81285411af23aac1eb94d882a70534812854102a6163ca5f8eaa8b1f15042a194bf1d29054e0a681531c72150c7194153829a15040a9858f0a86044c388870f0d72393416a82bb0c21163e0a9854109aa3aaa0a9c14d027e40940a98e9d01ba3aac2618d9501ee397c15d953282a7129c2a18e950986363c91d82bb1c990536812815321ee1c4438786b90a82372c6ec8dd11baa163c0a680d901be348c6db817f030e0dc46cd8d631b820b546dd899905761e2c3cb8611094e130c4418d808c232f845f4458f87ae04dc308858f1b01184609c94d91ac505361eb814d1ada36020a6c61107ae372c6c3814d07a256b46ee414d809236ac6b1818702fa137c6918d9b094e4fdc07e814c9b57012401b875f0f2e556c26f4d8782ae05446dd8d6326fa0aec6e0461187ae1c3c38684e702ae36ec0fc81fd1b6e18446ee4d6d898633060a584e48d6f150c74c46118cfa1d520a9c1530e221c3c2a08ad702a6150435b86111d551ade75b87110c1e17f43868521030a109a308c1552a8518160d280888bcb0aec86341538bca0d2c3078605088e0eac97081530bfa0d941b683690d1218443888ec31c52149c56d8add0cb64e4a308c70f0d721c4c3868ebd1cd2060c16a8c128bcb183c302844d01c6111c1da86b70d5a229435c85e50c2236ac268815519820222308c70f0e262a7a2f2c60f0c0a113422383ab076a4b8435b86ad114a179473b8611069a038c35c86ad1d860dcc6b681d122f629a417d81db028e02226b6c6b90d5a0be2308c6b90d5a1c4c54b8ec322f60dccadc45e581c61adc35688a5094e1c44389870d0a82149c9268adb1522)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x69a323c5030f8e1ac417e41a785d2069c14f80fb05620d2c388852309fe10cc82786c105e2390c80d86470cd25a5433a8e0d0cdd19d65dd8b95171a2ed496e8bae8cdf348c1fe849b2a12050c09e8f828cd30a9481e4647865a22ec3b184530a89126e6e882491e7d0ff6797824920890cce7928fb3024a18440c8432d97621cda174cf7327dd0a9672f8b0684eb311c58190a517f901de63e8076844b08941a9957c84e71a7c11681b905a506d636f970a80ef06d403b862f100602e41398cd107e61c4413a427380ee06d4317880301720fcc211871104ea0a3c323917f18ee0f7c1398bd906ed09d6acb862f0846080ea46895e836b11ac03bc077031a062c0da820284e318a48b3421385a6508c35f83fd0a11080e87483f90a1254743588203029e0d9cabc810484071c44874864504e20fe428484990d7e547423e852321425a6c1bb821306960b4c0928c13040601f4667809c84e30a4c7cf42138a121ac435f8a7c8407547487490a12d360494609807d013a19dc1bb834b1e9a4bcc56941b580ee0634076871107f219142848499013a19a433c8213070101de101830d036a11f4101850102d6126c0b787110cea1914874827101f6191487490a10caa0ddc187800f053e4d7434f86c105aa1854178817b0cde406c81c90db1fb23c0c83290e700ee012c1e88035046a528a138c6770c2a0a9434f82d2840706d423e852321d242840b5969b1f66304c138837106ce080c7558a73068e3af2101c3030c8a056c174820322f21a1c111821118ee0cb4761827507560ef40e8917b15fd0cb69d680c52d39080ea479053275a0314101969c85d321dc1994271836a4284b4d8c1308fa1914280816b0936148c0b7871105d22104196828f06ee0d2c667869922f21a1c13882230b5e112c63b83bd17a10cb6850969b08fa148c874832d1082304c1bb834b199e1854343822d0b5e0aa434c8bd10de61b6c3604699a2b646445f3862916550ba60da816b08fa14040b7871105d219d6147835706ed0ba6850969b182611f424d852321d2056cb4d88770d322f1c32282e9065b32e433b836b2a3a18548a182f685d316bc7d986452d360ddc36d83a9065a483437982e90d810cb66658aff065a044c5b685b315ed0cb645c886d23ae22dc41c81911c9a4eb47ae844b17ca0eac6519127199106d60b581b5042711c423b8a33038f053c8a38315024906d60e38477146611c432283f90cfe05ac3888123143a02241c0867523b6084c0da8c9918ee5b248f441c7838e0fe433f94850696114c0ad969b0e22371c602828f0702476c13682231932148c21995ab0659301623b847107f20d2c0ad8711253640fc22985230866292c1964b6d98a23404607894b16d9071ea42835708ee28cc23883f90cfe05bc0b587112536071c602903fab9e43a464c91cb0a06476c0db86b12ad519fe33d867f07013016a8e8477253610cc69185230136292c60241c7861e003c50e80890702071c11691da980b5a6c0928083180a371e60990a0980b52141a5815b2d362bfc5e38699180a0e04a40826d207d30168ed900f1b8e2bdc5f2c5b318a2303c96a8b6c97b30c4c188808897a32a5c1a18bd917a230143c78be4865b47ac1968841152e1b94b8551eba23e4d9c8df8c04a3d3126c44f4bc790ee2f1c34c51e590ee3aac539834714813aae1a18345147d333e30b8c4b1d562a12625c6c526b10cce34c88b70666217c6258c2f18a21b1c37386fc8d331cd49b386e7199d0cce45b88b510be442c19991e50d261a6437e8a84978f22dc45a885f22162f1a5f3c343068a2c5a5e3cbe70d260ccc5e386cb18a12f9e5f391e5185e58ac62851e585320cca5f3cbe72c56303a199d11d2de60cca109c37704da084a475c70b11d5415e1d58a10a08f115c7da4e43a8f2390a7d9c081010a3e160928a328c8f088c32342738c8a0fe4388846b0c5e108c4018273082d2b96194888880ef2b9403b8f8488fb3f64872854321b511e623e8479011119a633491e49e9b3d348744e39819e38e27a6d3ad23ca3d3406590571f3f19dc04e4f4d9f663d348238f9ea3cb19d48efc0ed0139476e33491daa3bb17fc30386889b8333ac5494233857a08cc58b44c189823702886c6030bf64ebc3414f478a4e3d1a852d429221a4d9a7a3c48921493cfe79f83cf078e3d1a8edc6750c29372e7298e77020e372a3b2c6290ec947561f283e10d0d1d9610c8764a3a731149d691caa3a33c541248f8aa39719142284e9180260f3c1e38e90a38f013c02a8448a387078c01951bd95b229ec4ac8a4886575c4c195821914790a9615182a5045a33ba8d5ca99069a29aa7e8d0c31fa2150c85c46918e3a1a4438d51938e0e1b9494f91bea31745b48df517f8c5e5ad28bbc32f109d45c68868baaa2cf188452651598a4e2b728a0cc0d19fe313caed8b6a9b2f004c1c994d11bb63a7c6a095611b2d09a630d91aa84bb097413486148ef7186c8b9877aa27f491c123824b1e4d06be1e481aea2732bac00a8c589277024449d51358a86065a896d1030a41446e40783b08f135c7458440bf8f1202fa87bc7ab2765435e07e94a4a127242c8eb88f0a0df0a0c59a4ffb99c20bea49dc0dd1275247635f891c83830f240e0477f827e1dfa05ac0d70169388630f8e2083870c440e1470383d64f1a051c0a30e05) (ReplayFast.packedGroup 6 0x4ec0ca4009801214fc7b690e481470d3488e40778d9e06d2004c009031601dc0a783f9061a041203bc00904ba444c0c6818b00ee0ddcb04802907fe538428482130d7e1ac4b0e4077801209740c6818b01ce31f403b80a282470204ba840a3a2265404a8e86a90d7e1ac439493ad12320eac05190e7235e0bf2051d0e906d6540435886bf090a110ca8e834b21420bf48a28213014605ac0918a4d046241920b5c47d0a4629c480841238b7e3a72051c0a300f2320467f944f073a4022051cb0308fa148c36f9367116e20e42568ace8013039c23e90e918fa01dc0b7850109fe0024975836702d61d544bf86310d461aac4018423291a048c67995a301460c02091d0bb039e538c7cc812282d701dc00481ad214231f418683112bbe174c873816b16062bec0e3d68f2cda5cec1a08c46835b43a41b390bb18fa073c186831102d705ac7d985dd21ce397c37981ac8013071c00480e708fa140403b871103c20974318826b13d1097603b815883c70d1452b41e1a1d20dac7f6935d04d9071e1bb835701ce002463e807706ee0d2c23e85010a4643a43aa97330c62200c21194e3072652347cc85d321ce048c58181c72d1e189424d411f868a2a7a004c0e721d2047c1b5847d09fe14042918c7d00ee1c440f18cb92a3a00240f0904f0ba6439c207845721b50786874836b08fa048c329850102d63eccad381e108825d2a0f0c6532b460ef463b822303c209fa12bc1e505ed002658382f703a200240f295a326ca2bea0f1d0bb08fa13fc0b58711039e078c7b995a721ce413c72f41e399723fb409241cfa3562c1a0ddc3cb21a5069e07d942c823f069c1bb80e700ee0d5c23e84ff02d61c4408f86f3209e3ecc09280830bba06b60f18a4a823f05ec874875506ee0d2c23e84ff0a0206b4206829f1dde1b7408f81238ba6397c873411f8c2e174c23e852321422c0c57d811f26ce048c5d888b9116e1f540dd80bd0882073c10b825704b208d487385991e01073e526968f0df506ee5819367116e20e42fc8919114e0eac2d98cc7224e327a0d6c5d302d605ec874875518fa0ddc1a5951d08fa140429190a1024a020c03e81cf253606ec0d68d3921cd06ee2e98b0303762bec08f93670bf222e4394886d0d461aac17e81d125f609d452641c796062bec0e3885b21f24d9cba79140838f2c0c0e3849b0d8e59b4b2241c7949a5a3c95541a7834e0b447fa807f1465069e073807706ee31f4519807d26ba0d5c519808108fa43a43aa807f0bba39340c893ad0696140429181c7160606ec2fc864b0e522bec08f86a30d5646fc17e88b903a221b444592fb034d06ee22581bb0de6078e1de952303c631da0ddc1bb023d071e873906516ea196c67d41bb95f62c0c45385b3034f09d4b474123970e2e3c96e8ba8823f2bec5818c8119fe4b7465740e780ee039c08f91150316063424c80b90246053c092831508ce0222091d1150932063405b84970066107405c818b07e61c440d3838106f609747b98fed024604920d3d1130ea9047e0738077023e10e40d3411f823e06ec1b890e88377047c07381c7032254740dd90e915920dac35f957a8377071c0c8811f01e6039c03b8467050a06ec091c2a302460b4c1038088837706440b581251fda47040dd428581ce071c08f80770cd210541f984370e2210cc291828108a656a4142926706f60d2c12e8d0b2b5e0a1c18582a521dd0c2e5d8832d117221bc33186610c362dda143d3ed15f50a160c8951d06d609b63aa897f03a71a8cabb41c7823e05bc0b580e718fa01dc38889ef02f619a40188f19034e114c21b843305fe088c0db959d1fda16a409a8523038e499c1bd834b214e304c88f832c838f0dac17b411f81ce01dc0d380e708da119c08f83f300ee071c21586310eaa0cca0e3c43701ce11b4233811f032205ac1f980770e22105430a81d3038e0e020e9c19102d6071c1bb826d032254743aa897f0d461aac17e41ad835a3bac11b8fea835b08d41188ee2823f039c03b811f034f31b40acc75521d1047e073807702f602e44f7816f07e610042298c7d0e22148c27f843708660e44233866905fe088c34f81b703723fa40d38bd9026e020c0d6837702b20bcc8ae86c10d86176c1bb834b20363d74185811f050a374479f843b0492074c3e087d7050e33e48734285a03639cc7ae87670ebe20243e085b703a60ff4a848ecb0b3a0a122dbd02f207a40cc7f183852cd516761418afb0c7a126c2ce966d04923d3a24dc27519fd0a163b587db149a0a148b786391fee34e4a078c75211247c47be430b8616036c0678f2886173efc0688f1c823f406c739811f1ba210ec24d81d30f821f9c3eb830b050e16dc844411fa2aa01ac83d908920fe047c811443ba05e0f3c81e41a781720ccc0b58135034d0cce5ec8380834f2f6417e86a312fe1d52073c07707f23c94073818b031a041430880ed010e069a174c0cf0d6d069e0c680bb00520c340e4821281cf43a40d380771e4a05ac09a83f905d210e421d80e71932140c94d86bf0d620ccc1b882fa8667088c0ef827685d3069c03b816b0cde40ac1b8866906660ba4151865304460b4c0d9827e8cdf069c03b816b06ee0c34199466987f2326463b84ff113d069e03b8357034d191e076809a834f05ac1998f25026a0fe414f830d001e0b540bd86470872)) (q (ReplayFast.packedGroup 6 0x1abc301858529ce174c971865505a20a3c90d83d91ae65314211952b038211946d983630e8223f48f289f09aab355474f4dc98d7a16246e482d5039a374619982329b9317ec3018dc70d0e1af4aab8cc105b20cca6e3c6030bf616142e996430d1136ce6678cd10b0a4ebc2e983d90caa486c59c8dcf1b63004c1c9809908ca47e486794a8994f1a0c5494c9d8b0a32746534dab8a363ac42a88d89a75a36226d2d55705a93686009803b013247d26a8c5850ba60ccc6d08af29a5f004c1c98dbf1c9634bcae68d5121fe3972660c43b00260e4c2c295cd1b42398c414c40f18e5119641482e1033e1ebc40a8465198120a6009803b00d647d441484651b91329e2c28ca699f73a0467d4d6b9a7e3972595c405063a2caa119c6bd05aa10ec00983931c3235ac6f58d2f2b9a08cc7164d3f80263afc69f8f891bed1da67488d9518861da46d84da1802637ac2c58e629b2b36540fe81f11bfd365671d81ef1c1d35f60098e4b1a5e24c46d04a0f816e05fc5074d67a98e061c5f9c0131cce3b146a18f891bf5289e1f0855f27dd25867338d7d057e37ea4adc9f10a4e29ea05acd411af637e470780b5046a4f449c649578b0a25844ab8a2712b527f635e82d3198e34a48ab8be913fa196c6cb4bd5802600ec6b34bcd80262f545f98bcc9b2308c411a8d249b0716242c3852118ee06226bfd55718a135d69d68c709abf04fc09d8d5e9acf46d46b1c13f0286359a628c013072631426aac4051a81084e10980128037004c1c9860b0bf6109c6d48df300360c7411b81f529522caa59cc0472836381200dccd10036455c6c847bd8132355208cccd1002600ec04c8d751b5237cc07c81190f221e343de8b3903ea38d259ccb390ecd35566ba8b511b5128966d894a7144a2932664ccc900252fa60098d2f1bd62fa473148a78c1616242c385211ec6229c63b4d398d5e1aec35e86a70a4214ec8d240d7813236d406b8d209a473d8c0bf843a9a17004ca6e94ed1b492ea635a86a7175214fa680c0991b92037c6da4cfb802625ec4d0839d13892f1e5e380128383004c1c995cd1c9634bc6a881c11c8d33e6009803b0ece47d48f08dc91b325564690416780260e4c6df95cd1a5e059c6d042e19b6207ac6d942dd85c20b72663ccc72a5a07cc6f34cf3a8c6373a669d3c51b9d011e02680471aa9334600983cd1d25333ea728dce99973ad474b85431ba533266d88dbf1a423e246ed4cc7aa5a3852660ce0703d637c2651c1f303da378a13cc65304f13266039806d0905325e5758015192d002626a800898eb452c00782f70de65ab2628d5e51c4e29325fbc6030bf62fda607c6030bf6303c34247699b66017c009803b1b161da43e4961f0e05310e6218db9027a35fa621c13b0286360a607d5b10d1110fe21f8645087256343444479852211e22c7c13d02863e1a16bc29f05ae163a602d01f1ba254225fbc4bf17ed2ff6388913a8933126487144d38882134a5fcc0ef05292fde8ea8cc08cdf19bc17d4be785ee521c0f3480587920ebc402846297cb2a2c1a68a5c97a31cf41bb4bc7878e3a2a018c03107452dd65ba9090977f0f446b14bb58b0a1c441fc9378821304d4016810928b12ea6264913102912e3e36f94390df92e1e0f880ae96ef07d40fe901896eb0af480c4b6d8dea3fea549ca931c7a300a5adcf75092e3b72597d06f17052ca6300921e963b07f40fb8ff29197168cab747dd8d7e134a157c6f51195092e12587dc82230abc0884b1b80921ea43d687971e821daa505ca0b21be0f3c8644a71809a011c7a247b78f6e29c253ec3e12aa929c67e1814102863d5a505c3cd07a24332338c5850ce127be02480471e2127a65948b1d0a4e2c6a4b8c1bf0c4a08fa4a6c32f17f1101eb158407112a178cb98494587924762474d2ef116d229e02780552395227e2d788858de6292ca9183bd238520d636291c8900727dc2df87db8696253211ec61f0506085c11e47d78b7e3b5a3e3c57f23251dd6373852b25151cde3a98322876f173c1db46fb8dbe1b9c61646b78d9e1b1461146ad8dbe5aba350c089143a23a234cc2990d411a3696192728ceb20d4a3f466fabe20c02336c5bf26a519a63628cf11152217c59846638da2334a1dbc3b71495184636292628c0f0ef467045b7869a45c444240d1928a41d2006c0d1001916a632291c70b3a4c8c346459d8bfe181c34145099df24272280d32f2e2113fe0fe90c6895b3b947fd449b806e4bfc4cc449983de07e481044979eea033478f444395c22a441a18a7a8877004c1c990f488471af4a9582d8883b0aec6ca44159b563f721f9c0d703f20fca1ffc08d01223b321fec0911cf90fce11a877511b90d26505956a86670a1c7b2432d8c5a1c9a185c29f05a906de0db825b04590bfe00f8023045a0bfa168c28f2b410ae630086090d0d0a96b048029276106b633681ac82c703340b1947527350a8e075809c850f3af41a0834715390026004828715ae14fc75442879a360022142c5bf12e109fe186964b001d09f61bb867706f509d613e8275068e2cba13ecbf7177e0d1458e427596b60d046214009801250d2136c2b9163109ae11b8348800709f47f8875f0f06000c9cc4001800246d212ec2bb16a1084e01d91b483c3037469941b58d5a41620d6c67923bd05ae2388477228d041613e91fa81cf) (ReplayFast.packedGroup 6 0x350211aca230bf61a9c39180d7002600ec1c986030b121a1c23284d3039245140e69319056204846698a2d1d5a394469d814f088208d47028c051c29134e2fd86030d0e1af46948cc105a6331c6c89157029e365a232c5fb0c061a1c00994c71a5233046c88367029e39e474f8d41165636ba16ec11905571a9c2c291bb0ba5084e6c8814e8233002c0c18118829f1614526966d16ce2d9208cc00b02ce004c1c986030c1617ec2c4818702fa04643dc84d529b23d7c04383e523aa14840e485390eaa314208cc00b030e035c0be8a2302ce162416e814f08662f1c1098cd30702046432a82ab039a048421c8a2c8557004c01d83931a52331c5f48d91149a45bc02694448427059c0058187144605f416e814f01ae531c05a8d29297210cca878bc70426558c679414f8c0617ec343814f02323ac20a7c5fb0c061a1ca63814f1a523304a5c8d911d621d5439e8465055633cc07f8bb288cb161402589231256247c4d6892685bb16142e982dd07fb56c433f42dd8bf6061c2c482510b0a174c2d7817d0c061af434482dd19a60b4c66382ab00960ddc3a5834b13e2484c4ab8a97123e576c4ff42dd9ca20c3419942ab99a2035c009803b0ece47847288d3b2be6342a05ac01307262892005c1670d5e1af42fd86a7016a002c15587232f460dcc73742ab801617ec35387230e9e059c05a800b2f46017c2c4931903924bf428f85fb0d4e1c8c4fa85850ba654447488d75031233246948cc11abe36445268c7112824a6c6fc938b04821eea005c0b502ce180c2fd800b14460aac8ea9554855706140aa81930a461af42c285d304f60b646948be904ea364462885470eaa0dcc42a84e529ae21bc21d8c0316462c5c7868b208017002c13dc6bd0b1236940e6400b816a059c1558bf70bf6180c13d868723aa288c009839300165a5c6c1400b93ea362c02f8e9102fe002c6218cc717aa36fc6b08d99093636e2005c6bd05b227d46c5805f1d22055c00594c3066636fc6af82128557059c05a82ab0eaa04640ab84e505ba0fce691818885bb02d40b382dd016a059cbd18a0f1ae90aae1c0827b016a059caab8bf30bf6180c34282ab1d0a0b761f093ea85572c0c35e82d90b0a2bec4b0973b1d8909ee0b380b5033f0f9498c8cf6816b148c0b386bd0b121a9c7588a23016a06140cf837305aa0734a6b810123762c7a0cfc1930d7a16142c4837305aa0734a6b8c0b033e34a45f48b2708a6152442790f9163e1d2c4f891bf152e3b24603419f8b121af416a81cd1bda374205ac6bd0b0a162435380b5033e0b540e694d72376174c58f419f816a333c75880130076180c30681012aae067c2198bc72a1e0d9c21c8dcf04f602646ab91b4833f02d475881010a2e147c0b386af0d7633443a483671b9e067c29f82ab1306134a155c6030d5e183435e85850b1209ec5d4866e833f555c301860d0b0a16240c493ad04f657c46ab94c504ed040630185851bda39b42e940b59d62059c0098393016a0464080817f2d2e229a080c5fb0c0604040b38eb1016a04643438433178e1af416a8dbb0312106c9d68a711b9e02645ea411997a21d5205ac1011d62059c00983930c06183435e85850b1204640bf8f631a46100421c955705b234a45f483672d2e09ecaf880b50f12300c4e18347149904660808eb102ce06241b381190866106c5e3950f033e555c32a860d275a47346ab82771b6a36646e183fd1a8909de6678013007602648da41199d62059c2fd860302021a1c3aa8d0119a206241b38ccf002600ec3068119141e0b94a61827729c65314125d1b51b9d046635796bb0a4104066678eb102ce1af46f68d2302020b54a4f94d71b9e04647288df30462387a080c30d031216142e98eb102ce1d2c1b382cd07b2543c10886551bda527c12593ad02021454155853e849734046688ccf002600ec35786030d761ad435382dd0e8239c46ac824b236a36d20e0c5850ba6303c30185fb0cfe1a220cfcd390ea9059e0b3855f0aca3ac20b3c19f0876180c0b38561002617ec2c281c12baa1a0c7628ea11a86250420288288383067c30181670ac2158c2fd858527e6174c6bf8380833f061c0b385610bf6180c35e8589033e5384aea82d90d062a4c0b385610bf61a9c391819f0b12538435e82d91cce18341b183370665067e0b385610bf61a9c39186030ac61af42c293f30ba63a141c08a232aae0b64aab8d5082cf06a428e8dab038205f451183f3033e0b8466985410d7a059ca9582d306650b86a63837117e5067e66885410b0a539c2e992e30aee195490d83d92a562ce40cf8cd32f0236c402f82e119f1067e97183d916721614a7385d32a56486c32a8cd10a82558c02f8cf319f20b8404c8013072633e4232819f23f21eac0f591e11a4e36744988e0687e70704511817d1b56146c28e85411b8e281c46e8d211b7e366474c8db507e636e246eccd31a0233440cf87ab23c235f447e96d1203633e40258d271bfa23746ce48fd99a617ec30186871a0233442c2858922ae07346dd8d9711fa33e43c48c0313fa0d0c48b4a079b8e1504a638d292972281c4bb9156940f17ec30186871a0216146cb8e5f11fb33446798d9719f225045034741994652b46f241c19b56147435e8a23031237240e0874105aa59e47588753066633023a0c3711d6107066678cd10a82))) (q (q (ReplayFast.packedGroup 6 0x3a044e689c5139216cc756400b800a015402886af0d76146c00588a5266e33ea005c51b000a030c03985510a9a153c88680071d5a28044a08a0c800f030c2c28a09143659b475640058d5e1aec35e85fb0b0a1a9c0b3800b000a001c0c3817d0306469400d87230a3e54aca738d6b1992021c08c87b905a61d248ab84d115ad021e6b585fb0d4e1c8c3a780131982021c2a18d36810f004c6758d552271006e00586af000a001c0b38603010e1ee400d8eb0810f00140c3810080371a0400d4007800a060c00380050016059c2fd86a7016a147c0c3817d14461c8c06b87b90e9e162409081c9010e5d5206bc0d700260e4c30185fb0b121a1ca68846509a607248a281e92632530466989eb19f104866948e5104263ab205ac2ab000f00140c18007000a002c0b386af0d7616240be81010f72053c05a94c7039a45140908a2d086a1334a8e93ba816b34a45f48d91016a29320a7c007020237b40e041018d7a1a9c35d800b0d5e00140be91a502ce10ec29040b5802657a47564007830e00162fd86a7000a02d400383750e45001e05a8005000e04041b78375029d040600380b5000a002c0b386af0d761af435390d9087605e413a40b5800a1af42c280b5030a040413d8d2905b22fa46c88a4d0a3e08cca6b8b2516422c5c96e8b18846717ec35383730e45040605a85fb0d4e040439140b58d7a001c05a827b1a520b6411a8be8816b001c00286bd0b12094416c80b51bda0dcc119823594460cca05ac6bd000e162412882d90b0a174c002800b02ce1abc35d86a7181e05e48d28234800f0614002c00b02ce17ec3538005016a001c391952b08460464a6b851f0a2e2f343a787491806256c75f4007800e059c0058005016a1abc30186bd0b12161c0c48c7704c209dcb3c82d529ae33246b193031992004c1c9875505a20a3c3408c091aae59d4a628da11a5e256c69f427780160014003837104c302d4a958bf2829f59e45f940b58c06182c86c940b25c5001e002800b02ce1abc35d86bd0bf61a9c0bf91a5016a001c340841b0e461482003c00502ce002c0bf80b50d4e46ec0b3800b000a1624a70817f016a001ca6b86bd0d4e1aec35791a505b2182c2908c0b141e53046b791d2800f1af435386bb00161abc0bf91a5000a059c003841b02321482003c167001600140bf80b50b12538400386030bf60dc434140b58b12538400386bd05b202d4a6b8c031bb635ec6d7809916a102d62c494e106e2139200dd3030ea9001e35e82d90b0a5754a7390d9298225846054005802600ec130801b01ae09ec05a8d2917d236445268007079e380c0a7858b0caa34946b28289027e1f6400294a2800f36440098df91af635049c581f3000e04fc7ff839b26d1006e13d801a84eb4694290401b84c21a9c13a86bd0036002c0b386af0c061aec2fd817f234a09dca6b86bd05aa004c1c994f1180638947318df9093608c448942758d7a1a9c35d800b0d5e05fc8d282610036059c30185fb04ea09de343841b0e9e148213ac01b0016180c305827529aa106c1ea93ad08a109d600d800b0d5e059c30183670e8a1d5428f8d8884c3006c00581670b0a16242c386a70ba637b45118277031231dc8dd86bd0b12094416c85850ba61954009803b0d5e098411994d7198e09d4883837712b627c41a58dd71c463a6c47189571ac60f34a5142778b1209442c285d30d4e46ec35e82d90016006c6f6826129ae1af435386bb00161abc0bf91a502ce14846058a0f0eba5302130c585059a0f64a64401b8016059c30185fb00360984342827b09c909862c283fd0ba508d630186af0e7e3b0471e8e2713d1006e30185fb0d1237047608ea10a86377a005c00b003608d40c1818506ea0dbcb3c90d917e508d6005952b001608d413086bd05a60b82130c2350016006c86c84331d222ce4ac4967904c21a04a6b8c031bb638ec6fc809903ea2f52130c235001659e400d90d917e643642c4858506f609846ca967908663a4459c841b0a925824013950b1d6108d6005801b21b20dc46b3800b06e2006c02390d908663a4459c90d90b125384272921b243209dc6ef41198bf61a9c08c401b8016180c35e85fb0036060c1b7967905aa535c1ba8369046a1a0c6018ec4846b1af435785850ba6486c17c401b8016059c35e85fb0b0a1a9c511801b0e4654aca73823505a646ec16e82e1a2ae510a16ec6bd05a6004c1c9967529ae0b746018cc919823a7c71d8df91af6350404c8d6303ea101411b8007114108d600d85fb0d4e1c8c1b8800a8037002ca9580130726059c0058a2305c20fcc7af817d030e08d45f9836b003644b426a401b99921af41698e511a76006c73843f3846a0fcc16ed6792b12535c16e836b00260e4cb3a817f0a7227d459c849b18060a3c6048d572f46152602f8bd50ed1126e7318ddb1c7637e46bd8daf0132358c0fa849a8a7359e4a6b8013072636a47288e71063a1ef4a538bc085c3002c11a8539030e0b8229cc3710c0617ec34196c509cb3b1400983930d7a1614af282d912c22fea16ec6030bf6329a11ac5852baa539c758411986e21c8a023c0f307c231fa005c167001604640c3817d0a3e060c16e82350f7210cc5e384e519a610e406b8013007616245168047024207346dd91b50169139635380d7298e34a45f48d91237610e40a78d5d1b46) (ReplayFast.packedGroup 6 0xd2c15684dd1556517c24a92e088572a8455f8ac1016a43ec9b984f3157909de28e8b0d08ea09a42b285510a3a146c2a08ac515661224215862724e2352450188a910be2a7c5838b0b02ba057c9b98b0109e62c2c485827715aa08ccb1a86e30336172c33193fe89e7192c970945f0782457424ac495143111d628e8b0d0a362acc562846fa59a280a134c51b0a3a09a4279846f156211bc5618b05161217ec57b446f8bee2ab431b861b15421b3c8558717115621bc5518533255a114c23784750cc22f64a5545f78bee1784291852b255a114c301975711562074aca839d15e5180e31383e90c6e280cbab88ab103a21bc67a865d0cc202342d7828103f6180c96f860711a2514475796f68c0f2a1453c906126aa2a02301ca8f289a418454d45f78c4e2afc31b80b50a464ab4229846f08ea2f6456086c5070249c4140917289e7146c5598ac5160e2c2c2fd8af884d31c4c288851d2496146c9b19357269e0d449b8915f042a1804114822b06fa0dec0ad81690a7200cc106829501e64ab429185f704d24ce442388ad117613cc3018b0516e6320a301c6cf16761c5a279c5232672211c45d88ad2eae18245824269a52a13cc630826918b913ce43c83e90c0e13cc66b88470d8622b445d92710e621b7c65845f78a464e545838b3f0c164ce442388ad0bee321c5e987f5168117de1f485e10c0617dc68783bd1d9d182e65a8c6317be2d1c1a386fe8c132dcc5844607a1f6323405a8c888c072ef45bd8b15068e25aa2fdc6c907d20e742df890f23ee148cb8c45f78afe18f42fb4005800a2ff2151c00505450bfe00282fe8bd30014a9841ad800a06b20d3c005034d17260028dca8b730014a0445a7800a3dc2175c00505d5168600290d0813b001404e4149800a0522104c0050411166e002872e8b170014ac64589800a34322c3c005112d16160028cee8a9300148ce40a7800a029a29cc0052b151406002959689cb00144a7443d800a10f2163c005058d131e00284c689a700149ad4103800a040a052c0050149134600285a0893700148a44497800a1852232c0050d81118e10d927888b31b2436f84890a5626e419790dd1fb6172c2e4889301ba24548fa443fa1e21934aeb83bf0e7110ee4498bc488672c0c9c78ace88571b143678cb288470a9c19b915f1ed50dfe00286450c02184c1bf43fd8c02182434143f3955e2a1456f8d5315a109de13b8b0c87372acc5868ae315aa1844585437f887e112a192c0052566502216cc2d915bd0b86569852b15c10b76147837e85b32bd4557832515a10b4e56d889914c5067e5598a5d14ea2a2c5508aa3069a067a166c6e10b6a19d42cd42ab8c9a43c4aeb82270c0d0a26534834d152d09ee31a8b8484ef2acc5858ad5158a1a34bab42758afe16d434c4261a7ba2a5a128c23304974ed458542358e5a524c57e423396162acc5868ad50f1e2b12109c6df0dce2b420e0c30d0615067e14c871e82cf3b945b6414f8a5243b2090c501089104660568496820303346d140d78d622472061c55f0f7102d68b691a70d1e0fa434b944109dd02663698b4a810f2c442f48bb880bf1b4c2d3401b9dca3e3a009c6291161002e3698f3a800f07d477f4005800a01cc037805f09ce002a002c00700be002c0028d1b0026006c0aa86030bf6139c1ba91d4802700140cf8eb90036004c1c9860b0bf6001c04c8181085634f480e8087080a3a5a04cc0051d7233ac00d815500260e4c301860b1aee4bf498c84e709aa327468b83e1094e3a347918e97010e250422b845901ae336c5818141217a4c8c29e89f080bf06a400dc0051ba6026400d800b00be129c99d405f81860154748805100be014c0228005002600ec6c98e0b1d1a3ae409d81f1070a166488d875e813300146e980990016006c2c284d525fa4c6425391c51d72325c05a80891a2e0f847468ccb2f46364c09d80d7809a004c0028eb9079e00ec4c9880f0ebe07f40fb8e871c6e27cc6fa40b5802600148e28eb9079e00ec09b815102ae052c6bb8e371b2603dc0fe899e8037002c00d856b000d021e2c2840f18e659b463c401b800a002c2a085850b0e374c74b809900363ae404394c92f0a35bc2538d930276065c09d8013079a02642c287af163620542dc8462810f00142ab8eba8037004c0028e97079a02642a0803b0b0a174c1f28655059a33dc71b81e9040a050c705804b2401002e0028ea4800f3aec002c00500e6001caaa8005000e030c02a805300e216142c48eb1030a0dd40e48d2917d236447048920800f001403780730016139c0028053018601c42c480070392486402a8e9100a2017c037806d008a01cc009803b19e6147c6c3801a800f0014005806f00e6139c00280c300aa3a44028805f00a60114009803b19e63ac400383711b2a092a003c00500a233cc06180551d22017c029804500e2004c01d85892986001c0c381c9003746d46644007800a002c758801b000e183435e80870e7a1d2c19b8021003e01cc64c94d50a2a5b72043c00b1d62001400d80070eaa021c8dc8f62810f0014037806d00e201cc0c4841b1b0d001e2fd8603000a030c00386871d620dc4a794007800a002c758801b00da01c43aa80070e7a592414a805119e6030c02a8e9100be014c02280130076530c8da8e988037030c02a80510d5e1aec2c288a52676)) (q (ReplayFast.packedGroup 6 0x17de06a80cf1de24eb4796416181f2065c3d487a30bee3bc49d690511e5a0d040b045f78226056c0c986568bd30e8c82d45cb827e24ea1d6d069075a418c2af9066875b172c83481871de2172c0d48fc101ba04ec8348541032e1eac8f085f72a8202c482d84012a8a417c2fd906b075a17a22fdd0690a9a419a2fbd069011a17a60be8fa68b9706a47e080dd02761504bb38f688b3b05fc7d3454f83523f0216fce29028604ec09f906720923e347b480ff2a3a0b9c16f86a509721192279c0cf273508461088a0489e3150c84044dd85764df2251c8b3108620bcbc382bf094512564ce89bd13ce243c50b4475863a34c20b0c09102c111be84f90b10a863f3a210c64f08424594982445986860d1458744438b6a16c4624443f87c215ac273443387921014a488992847318a494388af047110ae07d8cd726ad108e028924887e746fc4408523255d0ede9aa853e84ef54740e041f78dc64c5438486c9090e461441681f709de09dc14c85ef110d07de2439185105a13c42779273012e03f4b2f94e8802b2a8c37381f7002a147428b939f0a520fcc1db91a7116e22ec42f82ab18d21de463243f383ee2a8c00a851d273e14a428b872b0e9e135429f90ec876f14a424386e71606263c4c58c670d920eda00ad69b155a07dc5518aaf0dce005445b885f28ba2aa21dbc2ab064e0cbc44e8bc52e5d07de62f83b718b60fcc2df8c590a3a1d44b8d81a903ee18045e58b3726ae30543ed8c6e87e73164b7d8c5c876f2a8c1db85410e56317426a874f188214fc0a743b798be14a49428c5a802b524c5b9977b0696148c00a851d0ea206a4ba0439b94960154442438f8d8a1b7ca0c43298ea6223a193c4890a4e253216ed1bf15f50b6636f96e126cd0b4e2408a1d0d1109d63708274859b15f42df88708557211c3b1883d2936151c2a281e1236109de292848f262a4df42504271861a31d2128c787278108ce379952284071b8433440b988d2180428d960f284a02e410141f78ea25bf20f1c5e91e35067e239809f033e48740e5c4d909b628720cfc747013d04361f2859d2645027e04f96cb2efe15340cd409f813e066c6ee8ba7021a0d449b18eda821b027c0cd810d174e157c288851b0e2a1504119815b02fe54547298e772c32072c0cf844303c60e6c16c863710f2280c55141e39566280c562419fa13e2f840cf41cb8e2a21041ab81e306fa0e6c31b833303960a048ba877b1f9e3e5484a900503ee38ca119c09f033604342af85110a3608cc6ee85410e2a2e9c1998295213e3f3c7d7837d07020374a8182e31f2908ce38a833310822cec38c88a910be1c540f1821307360fcc9b986f90b5e4f745558acd13ca2b6a0f1cb0704665994128410d974e37749a692df06ae0a5204fc473013e15dc0f183b704e20b4c0864271a5be0c3c50e410d813e15dc0f1827704e2148c288810d059909de147832306ae0794829410d813e15dc291851b0e2a0aac13b409f8a221c542a6855f1bba027c21584231ca639dc22484332f0a183c086838f0de61b6c232409f8abe153428d832905ba0c9c0c49609013e10ce322844c85bb0b74a71818888470d449ab915f06f61804aa586828653054419442dd85ba0a3c211442ba5360b4416e8423aa961a2a1cdc43315b90ca627183e50b510c9e345954b07010c7e36285af28d10b6687d8aa1016a2ada134c6ab05f1078e29185110a36078c13482778a46146c13b934d06962a84562862718962b0213bc51b1082148c299827684d322f464a8c9118ae230c31d862725ad078e29985230a22146c28e8269269e4d341a58271063e122416c92e9064e078c1cd4327983a313495e8c3085b32a6c50a82d8863f2b7c6258ae284d3147428d819b0a9e148c13482ab05a70d4416942ab85560a3c1ab837c84d3146c288826885a71c4c9ab860106fe2ca40d5920f05220a4c50242cd859a2a4457182d314c50b361668c3885a70d3462542cd99ce2fbc4688b9c85570ccc4b5819e84ef2a8455a8a77148a0d1c9314269a37a2a9211ac4730a664ab20cdc19b0e9a05940cdc51d0a22066c570819b0a222b7411a819b0c3618dc288851b117a472445588a9114621bc42f90f9156e2a9456f86df29260d2c1348a91069a298c13b8ac726e610fc56d427794c61e3c9b985af27ba2b6a134c34b09ba2b6c9ab937105a608ac5248169113e388211ac19b0a222b8a0cdc5110a3a492c28d82690aa2159413b82cd03362ac456183e9160a18dc9588ad30c3a2a742448b0909e62bfc11a949321fa4edc45a8329063e58da11ac61d07d208d48cb964d2b0908d61a586c90c3a21ec44984dc833710ac855819b155a2a8c2798aab26e62aba0cdc42b24965d5c4558a030c4e1b3c2a0819b153210cc2798afb0afe18ec8c883271c39066ebab88a321f222a442f88ab10de189c85586cf033613cc31b8ad104262a3ca49834d06960aac530419b8c6e5d5c45190f9115621b45018d490c4e0fa43679093046a108c54b815d02be0c9c0cd918888475d5c451862726e656141938a9a859b146c28e846f15621474134827708de2b0c2b285510a3a1504582890512022c2430e845915a64d8c1a884f314de5e5c2118aff07560b32237c27704d215942a885110a3610ac36790ab08de2ab45578aa30c36472445588a9114621bc42f90f92926) (q (ReplayFast.packedGroup 6 0xd2c8dc804f00aa04842d7971107f217dc2fd460793c226548b691bf0e6a1b745ff45fb8bf628c44d989e10bc226522fdd3670dbe17eca2d45f7809e015409086451232014c03880730bb216b43518722846308c4094455780aa013c73a449591fe234c93688de84f323fc24a8279238e155c38a87550e761b142918055009e14ec29e844b07de17dc8e488ad0ec6181c4c089d324da2702303c6490c064dcc4c4460388ae15122fbc99113ba49b44e545dd80a6013c66145db928e138449b4557892a09e43a5871500aa013c3788f672e2112562ab89070e9e12522d5c05500a21acc3ee44958e9209e42ed91c70b56148c30185dd092a285c4f68985134e18dc36f9772892b16fc94284948bbb01bc036807100e6275c4d1968512f916ae29185db132216ac28b89dd135e3f1c50445ab80aa013c2d589190e5116ae504807100e6177402a80530d4616ac4d792dd1435176e01280730bb5155e2ab8a31160609e457591c704f21d2429186030bee27844d9881b1419180e28b86f08bef009403989950bb744a41f793888aaf1d3c51842798c1609e43a88753145509e630585f7238e14cc29880710c06165430380730caa176c3058523237e22e4437886d0c76155cb2c85b504f251fc2f18619138a4ac446f427980aa014c027828104f218341248751128518360278f4e8c17471c30186070a4646fc45b885f0dca182c298860d0c1f1b14598460da37e22d44f092811365182e8e386030c0e148c8df860b0a4614c429989cb137e46e48b6897a8c17471c30186070c76182c4da85310ea62772305c8fb0c1346e44694607a38e181c29a86088c0f1d348e386070a662742303c603146a1d4c51789bd0b6a30fa301d1c70c0e180a304c7511475181e02a80530c9656ba301c523143e14d42988a2913b61b7c3a88a21259626aa2fdc6c50d9226da2fbc751146117a60fe91e28b9b463429f45cb87f2140c0bc97068b3b2b8c28b8b0c8b170634afa81908ae31b7ca2d94928a9f5e5c58244dd842e458205dc0ed0175110e2218a9688eb214444a8bc50a89119607d8c9308c910c636b9620882724cc23243ff89120fa49524225864615242188224874f0fe445f86450b1648aa1b2c527108a22e448884ee85e7066c2b842eb85e60baca8e42ef8286036c60841c98ca62e020c0d1950ce1000e02480d3000504661eb854d24c9008e79c81191e620bbc78f81c902ee3c5c0c082ef1e3e0724011817702323cc446783652649060618e83651e79008e1778f1f0392060478780531e4e014478a80231a560e9a011c2ef1e3e04647988023292e3c84118841283930bbc78f81c903063d4a0e4cecd00a23c540298f271e1e0ffc790802300e20722209c36f02510ffe11b8d2a85df0ffc17783a7a4823c82177c3ff00a23c5409d80551e92014c793806f00e200e40f584751e860bbc5d18f0f04ba1e441d384131e950bbe0298f2707fe014478a8ecd046e34ac177447580a63c9c0f5803900a23c5409d80551e92522c1e384751d9a3dd411b87671a5647847878f5329be05f478b447588ea3c3c1ff8ba288eb014c79381eb0072014478a813b00aa3d24037806d00e201cc12e87911b0e104c7a5841b1ea50ffe08c830d1e6104660288f1509ba153c08c923b1e1d04662a784dd00a6014479381ef1e2a04f408c818102f63c7c78b85cd21ad0466766803500aa3d2401283ff023211d41e583c71eaa546c7a144758a9e014c0288f2703de3c5409e948b2a110ffe2a784dd00a23c5409e81751e723c5c1ff80fd02561e7c3cc87ef0f4a44f423a454f8a9e3c3c15d8f388a9f0ac45d1447588ea04a41b48f3c89bb3d44253933685df2e8c787425d857e24e20d2c2c905b5058602592928253419c83481291f82060c7b4905102c241240d284dd1f19058683481291f8205540d28f8d02c205e40c28fa720a23bc404696ab09ce416c1f09063225e55049de8474825304a42e58f8c825304a47d3906902fa3da412e8ef101aa0b7e89b93a884bb41a42ce8129a0ce0b7c0b0812902ae172c7c680fd09aa139cb5594bf094e0f8482d905f0256418c1c2879d102654ea094c12920d2061c7b490490a9e097482841299c52419c2f484991f1a03f477882df05de04a22f4cf6905be153c2e58f8d2a3203e49cc45cba0ce052c0b0943509ce5e8c1f093e08a9f037406a80cf20c63bc47968e8920d112660a8951d01fe455c8a684b9034d0bbe3cb87a922a10b8e09d939c834b06941718f6903262174824905109323e9c4cc87930fde0bba0d2c4991f4e414482a831d06f2051c9b882e5062206942a7816120ce432cad68f5b2899153e0b084d520cd12660bc906885df050418182bb06f20c24177849885c738a407f814705c651b48a682eb20cd0b8e1bc80ff028e0b8c172914d2b76455a0b0c16120d110ce1f18bea82c305842a743ad83fa02ba0b0c54102c23e9c0bf817d1de23da41d6877f1e590eb616f854102c23e9c0bf8ef101aa065c3d4880f0326144428d83ad1f1a0284bc185cb26ba129c9b18c7b253614cc83180810aee522482f83c90866551c2f445cb80fa4d8c064416185be1474288851b0a820584a588ef1030e3da47788a451492295452193ad2eae178479688ab0b96207467a4161875a3e340b08f6925be455a0b0c51b0bee0b7c2a081610339) (ReplayFast.packedGroup 6 0x1b14203400180021192179c00105e50cd6000842a833f00040cf41cb8002072a0cdc00103350b4e00082d2813f000404f40478002011a17fc00108f10ba60008ece8013000400442dd80021a82165c001234505ae000816a851b00045ec428b8002172213dc0011af1068e00081a284f30004302425580020cfa129c0011989093e0009182849b000448642458002277a10ec0012a250726000893c82ef00043c2416580024fe20acc0010b11053e00087ec827b0004681412d800233b2094c0010b0904160008ce0817f000466b40b580021202049c001109102260008c7e80ef000463e4073800231da038c00116f901be0008a3680db000414540598002287202ac0011431014e0008a1280a300044484033800200ca027c001011100862789086803f074412a40118c6a16d413d94670cb9000e31b8ffc8003007c0018021000211a4239804f002223ec05a88d2803f237c01081a9003e01bc02980510a2214c43da86bf0d620cf417e83672d6d000e483802103521d44001404f803e0044027852b11b5013e46f8523004200440008055009e11cca1f83f917c64f5c47d88cf11ae4494b8d8bb5118e241c479834d1ae10116294977b05b9009630c8b5e804300440008453286a008401286e70a5201144d1848f004501160089435003e008401285290dce0004229804513c25dd45188fb516065a6c28f80151f8e2832022c6c90002114c008852900ee121c373854500ae3ed4429884f0c7e217c19789370df2278cb9389dc804b007c008800108a626844e689bf09121b7c2938023a2ee1512010c01f286a004400084530042148c01189a1139a01dc4e78c4113964a144e2402380221b9c0108523286a00042298023004a32642a28057109e18fc87c8735069617744a1893f00ee24d2012c0110e56008c00f806f000239ac28a846b02b1008e0008021086e1c44036802500e6310428b8483074a18c4b5193a71ada0a3417f4021a86a0004008806d00e6008c2948021188231b42414023803e236a010c02100221cac00f943500de0004735845300aa014c876903b21aa1d5433d804521d616644d58077143d008600f943500de000473580110e56015402989cf0a52053c81d90d50eaa19ec02290eb0b32288200fc04f0002008402c80230352014400f8055099e157c2538fdf1f46033c096402180aa014400f90f3099d007e00f81a9004246e40494021817e007c0d4802100e201bc039800100da120c57382cb020902fe09e800100da01cc00f81a90906100405f804f02f205dc78440bf803e05e40ad8053000201b403981a9231a120c573802100221cac291804f06da0dd40e4892d116a093c8c285db12850086000806d00e604a200fc533017e007c48d9128803f007c299816500221cac3aa401f80e614cc03784e702ca00040368437085e02fc09e801f15ce00840b987130802013c03885ab25b60a541be8335092e168420c8f0882cb000423580bf8a66024e0008c99012602fc48340938e9e024a09ec00100da01cc29981050253246c8dd91290905041629180110e56014c48380bf2822173482e40bf8a46004402988d30a6e463446f918b11e5024e0009267123646ec64c40598ad6156c2114057a23e1cc2022c05500a619ecb3440118bf6004432487490e9623cc47d890726e623fa008c01102ca17ea01cc62307fd00462fd864900e201cc8e785d92676015402993ed11e50006008800111f5000e037806d00421474b9c92671f09000601c800106ae231a000c03904f2015c8e38523009e008c037806d00aa014c03880730002000c81a90371212034c1e48e110c720d2c3839299117222d43ea886d008a04a4122865b0cb2222c4398387012602fc1d7404586960a041b482531f7a087402c4003800209e4027802300aa0924094836906c601147ea8fd71f8a0f240f7813d0005011613c804f0046199409d8104800309e4027802300aa014c02280511f3a3e2c7cd91d101a60f24094836906c63e1c7c88fe703de000417440398072013c13c801100da014c038824d227e0a54094424d8072231a02cc13b05d1015e008827900aa013c22488fb00ae14f43b694350c9e155c469845721c1015e29a91c6807301540278d9a802309e42fb860b0022182420080390dda215c291853b092a236a01cc055009e5c443099357119e013c02a971100b201bc036807100e624241a688c6802309e42fb80110dde4842008c60b0e0a17dc13c805500a6013c00891b92e2226741f380590c4e251c51a86c524e2008c73d902d049a22aa008c5f70caa09e402a8025009e01cc01190b9216e0f240088f7900ae100430683a32169004601c82b10bee09e485c8055216e0f24027802301a6014c81680511f2e182c32a8045006e004409c893921861e2c3c891e7102a2e1c8a9939b08c243140f68fb10802189c09490c11896199c27d8606807317dc13c90b90c16195401c405781a61184410882323ce47849cd95691f6205ec77e4039804a01cc920900700720e9485a403980a640b40f5803900aa42dc027802300a23e5c022838500ae2e8c7bc460d880a43040c38efc80af0f24069813900ae01ac4a286cf1032456c1d7460b8bee241c029805123761a8c35583008bef015402785f70a4611222fbc5f706b217ee037806d00e201cc48445f784f2))))) (q (q (q (ReplayFast.packedGroup 6 0x5a5c019818702fe044209ac7130a021b6c05f401988d619141f7862f089a31140a6843d291a00648db81852131045e54481bf14ad02e660992331619005e09a86db022e2a2400b8ac5017206c462a8b8318a6109459a41b18362344c5b79351177506c62df9357017e06c47958b71187e2d320d8cbbd187e2e6205cc135022e2a2400b8ac5001613a46278d1116062dac4a887f50b5e59b44548d0910724d549ab8a4b199a02e42ad9056826b045c544801709d204d41128c4e826b18640ee8b8318a62cd459795ec822f13a408b8225022e2a2400b8b35037e313c3868c530fae1b841ab8a9727ba1bccaef8257232a58a42de84d10269045e544801726c631546278b3512a216bc2d88260802f2a245838319158a2e9400584010362304c52b80170f9e1f4442688ab0cda4dbc6894017822e448ca148219037e18644b8801716fe0d3c1cc4117843206fc30c829910b61f343ef91a11a9a4d4c5bf82c3147217042e18117066d06c6562800b053212245d2857d0e1206c4891876f0dba002c28f91290d5607340df8341285240041a582db28ee0be20e6c70d16de1b8c3708b4d16d2465411d88e68363216c3e6851f0c6212240d88341043244144b88393015a5c320d8c8931056216c30c8b6f0b7e218438082bd0941002e18d8a890daa15f438481cd00f21224005899b132e2d0460e8625037e0a641a0821905de0b049278b7f047e07ec19b82b50162045c3bb82c312961f143f187df02ba481c891876f0b2650a41ca875b0362091c0ec42c186820a640df84890daa1f3c3f088eb05821bdc642433784320d0414c81bf0c4a122436a876b0eee0cdc1cc823f0f9e1f8447582c10dee40920ecc59703b10e6615a80b0866f08641a08299037e189436a894b1a96057c05842ef8b8a321215ac341011a0fb415a400b839a01e42448a8905de06fc00542ef839a01e43118a890daa0bbc609833716e10bbe0e68a89063601e41778b6f0b5e16fc5b587510c5a483a177c5af07522d7417793552bcd0bbe2748b491f8d073654484e9156607741778521073206fc1d48cb5068e07321d4c1bf00bd0e665a384a516e10bbe52b8ab3035207745448099196a0d1c1774099837e12a44d2886302b6207c419809885df2a240df8ab30352150418d8d3512b210b44dd839905de32cc2df8caf0ea6067a177d0011f9a4704a3b904d05de41ca0e6d001039a50040ad84f0866f30d438c431b95662b1424483c285b315d42298038856b122410c829906621fec42384f4844b077411282b505b20c6c68c8ac10dbe29dc52281bf0fad0c6e0ee8225286a0b6430c857d056a2adc31b870706362a8422b83e906ca21d440e886f08125c3ca15822f0b7e2d1218dc1dd286a149c30c86370c62147c5608ca90b7e24bc45c839310de5ddc32e42d995760ad615a939f06a2147484242b5844a077420582b505b229ec36f8ad90fae06fc52442d98a821b2436f86370e0e12242b48ca91e8e4a1445b869d25de29fa15ac1dd044a18dc44692f1056a1cc445a918526fd0ad61128adf26c6077434a86370caa4dc49ab8ff702b608544aa8aaf098a084c11dd18d26aa0f0495b812308ce257a112c23b0a820c6c0ee888d056a5a6c8dd851f0d5210dc2d082250a462b5c2c28d07154a1fc42d98ada844b0c6c11d85a1056a0774112834b05b1089611d82b523761aac354874f2d36147c31682250a8222341568339066e458c0b4816d02f2184cb5c803306f60e441d494bf21d90b669b382d9117616bc3b1854508a63a0a2d0c31b04760ad456f8437ad36147c2a081dd0ad2008c5578fc715e9008e24486df065e008c4498453230216bc74142b58476150418d81dd0e0e2c0c2b586df0d922b742448f47217a0cbc14b83031056128408982b505aa2a0a11dc23b086d0c6e18d8ab92df62afa18dc31b157e2b0452281dd23761aac96d874f2e565a6c5508ab70a4e150444685a106960ab419c8337039a05a40b6817f00660ea478590b1046e405a1d4c3a90a7d16860ee86df07d2149c9668b608637077455b85270a822234ac9851f22525a6c35186ab193e2c0c5a18bdb25b61b7c0df92950e6222e4903935326da16bc57d864b26aa0c6c26a853f2025162636486cb0d8e2f5a2c2c56915b115ae2b4915919a915a629394348acb16cc2da8c468ac31bbc425443b8d8e1b7c24483271f8e0cbc21d802282ef03c40bb455b8a46060456b45358a264e9c29a910f05f7144c4bf911300121a8c35583731b8a0bea2abcad709aa43b229ac513274e443c1b6800887530fdc1dd83a92d2a02044af44f1958a2acc4d28af8892b3004b428bd28907147c28b8cdf2d0a31aa240d615031911fe4b484799d1e20fa232d10f00291186bbd910f156910deb8d943480871aac351962f008510be14f80fb2a3a16e417382d4885714fc2649710804300847e141f7904e07da211c6f5034d10662918fc680e70eec03942dd813e15e2169c30d2b760bdc37a951c807b00f432082dd00fe0b4a01ec64108fe00f211cc345043208e219fc6df12ee06f43eb43258ea60cfa138c0fb0e264d5c9b88351066a0c3c114832504e1056603690f106ae16eca0384b7077e1aac35c822702b1101e299818087ff052c12243a38c7e4cc21c3c3410b6d0d9e87895d7077a041219fc5510aca15a42b082f2867b) (ReplayFast.packedGroup 6 0x16e72480691b7a03740068e4100ba361402d858100d6396c2a181970f521ebc4078815202a034a035ce4f00d6153472a406b8122393c72a817d1ad213547278e4900ba361425384bb00d63912069ce4507125514200845f2a363982048cd9f00d236f402e8d8503c23922034c00d1c82393c1ee8e4900ba3614024805b0b0616040aa80d31b3e03f40488d2d006a036404687590eae1dcc0348d4f01c6013c0f48767079254fcbb48e4480d301746c280fd00d1034e0068e411c9e0f7402e8d8501b6129c9f285591cb612ac06940db80ba36140068e4102ea35a4724806b01a75234722406b8b0215fc0d7406981a601746c2804900cb160c2c0927e801b393c0348e4907c200346de8155026d00360348e49001a157c72a400d80d239241f0800d224238aa006ce550b0215f403280db1a5a01ac200839f078e39140348e49001a35a402e8d8501ee037a035c0d500d2392402e8d85001a35a407b803b00d60f1c72280df886a353c08d90f681b701a472483e10076016c0bf93eb0836367c06d806b078e391421a8e391a9d036e3228d1501b6385c33c82a280d701746c2804900b63c4c0358e1680d316042be8065079a0e7c2028d2d1caa01a40c28dbc80d316042be8065079a0e7c2028d2d001a35a472a80dd00ba36140bf8d9f27521ea43cb82e2801b01942c0857d02a2003473083cf073e019c034406b90023992006c00d1c92030c72a4067887e3992006c57d0b0201940068067073d01a67248067880a34b40c38e54801b01a41e683c71c92391408a815100e2385c1f2805d1b0a019c0b28beb1c56003470040678b0615fc0768d2d00ce3804124825103a9019e2d1847728f101960328dbd100e1e5c02e8d8500d635a406f806705c6367a06fc0651b7a20243d5805d01ce3612035c0651b7a393c40487ab275201946de880d0f2a202c3df805d1b0a018406d80d501ba385c6968e49008e24e471582b11caa03d420d82a51bd1019e06a817b1a590196727880b0f9203c44068807007601746c2804900b6160c2c08065019603bc07180e900d6385c6a78d2d00ce07e40f9808b1c0238ac6f48757034a03dc6b44065838a39240aa880b0f9203c4403880f007616042bf8065101a202c02e8d850092016c2bf83d71a2e07a403580df1c2e36dc1038e010b1a37a20e2c15507c204de2b684e681e315fc1e683cf078e393c7248e611c8a05540788433262638043818de8822b10d46a7405d80ba393a07ac5830afa0af40e24065875e391202ec14b00ba019470082e51c5603d40fe84b92a923982032c05d1a2a07bc0f581f100ca38ac6f48e610dea12e426183e5041101960f781f11c56552c730405d826e04542c1857f00ca38040eb87c10f86012c02e8d69006e1604a8a8d9f01f21d6404681d91a5907b606e913483b354546de8d69006e052c02d95eb005e062ca928e41039a392406e83cd0ebd07361f082ce826f160c2bf80651c02075c3e588190b0204da08ac5830afe019470081d70f9620642c08115026f129c26183b31c8904562c1857f00ca38040eb87c3009601746b480370b0237146cf80f90eb202346968091830a3952032c1371b7a019426a85631ca9019609b8dbd05ca38ac02e8d69006e016c2c185810afe129c2618e45009a024472083c70762204440b88090fde019472a8179030a0c246cf8d2d022a02343ac409182960f740488e61040a56b495b9555043a5a242b783f0812300dc0a58091039a205c06587ef009e20940ff8de8839b130c722804d00b602441e5955c826f0174172830b1c5635a40a581d9039a39041ee81ed27521ea43d6880f0fd620946f48091026d07b60a584e2839b052c02e8d69006e39540e681ed009a522472241ed83b2016caa491b5079e39820ecc0dd01b6392470b82010489073602e8d69006e016c2618e45009a0f1c8da80dd01aa033c7248d2d1d12353a09bd7031cc103d668a81ef03ea38046f482ed05ea104a048c5810afe129c2618e4507960ec2033c1ed03e2385c0e48e6080cb16042be83a11b1e0b141e28e491c8a15b426193e480bb345424c405b8b0615fc032805b1b7a04fc0a1813b1ad238ac6c282e522ae38049e585830afa017202dc05b1c9d017615882c900b9016e02d8d85027235a40c18e5480bb07146f4405b80ba016c03285830b0215fc0e68d4f00ce03d408380ff1b3e35a404881410eb238ac3e182e503ae3802033c06700ca04dc68a85830b0215fca369403229a129c25c8e45034e0ec440b87c903ae07da0e6c06700ca04dc68a85810afe038c0ec946d2806453425384b91c8a069c1d888170f9207340fbce0105ca38ac8ab81411ad107660338065026e160c2c0857f005e04cc80180ff048235a40a08e2b05ca0b9c70081d50f9620641d78e4507ae08441a441cd8b0615fc0eb41b1a64209c209ad407022f089c1b341118c320a1205cc89503ee224a00cc00b002e18bc00c847b0a360fbcb079425291a5c4439b94e28033002c00b84e902225cdc64d846b158a18bc60980b91156228c90387d1232e045c2918ad7229e51ec00c97a52632528208bc48909de17d408b83932d2e02b4544897114ad045e24484ef0bc62e9408b8592822311ac1f7862f0e261524280914f0a7e04444af8e2f026904463898501045608a4037846b0c5e52341dd84c9236e)) (q (ReplayFast.packedGroup 6 0x13c1b4836f01860bdc0e98375006e06a406d80df00d20a3c12b826303be096c16d833301221c9439185d31d3a06142ff80ab000e13541ee8d1702ce01bc1c8406981b200740e1836906de030c0e98375006e01a419940df81b200740e1836906de030c0e98375006e05e4392833281b703641b4836f003a070c06181d306ea00dc4fd833281b30da400e836f03520dd40e0914b28a6060c0ba86b12a0223542ab40cd825a0892061c2ad26c62f9a057c3b91cfd00761b7801d12ee0da4185914505a500761ba801c81233ec483c8f7901be03e415d93ff05b607bc816408d951229cc1a68a58803b00dc00e8333028e03bc1b78369055a4dc49b182a71b8a4acc17c82011b6e5b641dc81e6803b0dd41b780af0122051c0d48369018605e428b8225019a0a3c14891bb00b21a8c354806703a202348e080df028e03bc14085af039228142e78109099a148c00e8289240646fa066c0ef028e03341078a050ba643c414a40cd83520dd41b4836f015e030c28b80cd076e145c9aa8556819b0dd41b4836f015e024407781a9238250d4061817901be145c1128185006e033406d82012db2098c06c852325e204f400340d981b25e8c74e80079e0e001c7fc8f31046e0402003cfb7063a2a5c2b28f81000e4062066c1a906ea0da41b780af0186145ca4480cd21da132429f40cd86ea0da41b780af012206a40a391c1286a030c0bc80df0a2e08941408ad725e20ed403681cf1fee397c066801c81b702448e080df24ce036c22797a326320a5432984470bfe019c39140db81b63a7206fcf7920f2401c0038fb081b73c1c06d8f6f1ff23ea46d382bf04d5036e7db831d152e15946e680071f0103667dc8f7f211e001c80b40c3a4ce024488c87250e4e0cb430b86c3006e019c0e896d903ca030c03c80d901b603741a08c4d189e5a1460e40dd892a303206dcb690e4225a45b540d9950a314c1a08b6e818747041408e9d0ba6030c72f80cd8dbe3e04848857b16ea2ddc43f97230239030e57d81c72f4d02be0a3837501fe060cb7e81248123360465e408d88e23a0a034d1bb17f1019e3518268803b2a7c57c8a57003a2a22032c3590ba9013609d8090806f429c01b80671f9e02342a0804d1f2a01947bb81392ecd019e0d48037818601347ca80651eee019c1eb83e5212e42b4a7490b3213e01347ca80651eee04e401b879d0f2e1ea403480af075a07ec83b905106de4ea47e7406981ba03640348fce80cf0e5c061909f1f9e037403340c3809a3e540328f770272030c7d780cd01b6064c0c4841b275a38e479c40db87c20e5c7e740cd818601940c58155296d030e06d84d5094e01347ca80651eee03dc09c812b0f2e1ea47e780c327663bea061c17f2159019e0268f9500ca0b7c7bb406580ca060c8564065a14e0194033854d2159019e85684d51f9e01347ca817d1f5e01940a88119212e129c86b87990f3a061c8f088131df61fa4200968901c501967e790b100ca150c84f90ad0186429a032d4351f9e02340268f952a063ebc0be90ac809b03340328fcf00ce42c40268543213e42b4853814b03990136a1a90a729120194853806701d2427c2ba9097079201340328fcf011a052c06684e32b7e0f9484a90b300760e1406f91f5028604fc83b8f7705ca40a4b1c851b030e166477d8805080a103a06fc1fd03e2037a074d0a702960334ad240df81be41da046c0dd011a427a066c0cd214d038e4c99094819b03340a580651f9e019c85880e30a8652dc84f40e3a86a03360328fcf019a3ddc09f806701c615dc2619097213e150425383c900ca3f3c03390b103da1ecc3d48401101e559ca9d909507065862066c0e300ce0194066857681c7019403380e30ae611cc0cd40e3894e130c26c909700ca3f3c73484991eee04fc0a5855f011a15040cb81910f5203b4407804f1326276484a408d81aa033c77d94991e71019685381a900c901a60c28efa80cb01a4856806514fa427a032c0db1f5e3bec04680650986425c25380e3212a264c3be954081c7051cb5540db82f242b2066ce6909310196a368dc51f5e051c03390b11cd2042c07f8f7701b610bc03280e3200644ac2e58ad680cb3bec79c95371df63ce4066948b005a1e0c3c0806523c241dca6e836f292e0ada06dc10b00ce036c8584065806e0c0c0a080650ed60f1426f40db9b8a5dfc0c2850515ad019683b81f903fa414403290b281a7034ca8e406780ce036c0748559214d03a626a90a680cf429c03385412f45019e03390972912429a033c0e920ee429ca8f8faf1c363ddc7e7813f006e052c0268067033a065c91787a90f5a479c80685552166427c1f2820b0792570c0278f131e72039482840e9a14e386c7bb8fcf027e00dc06d8067032e1ebcaa590b3170e037e172902881b712fc85340d38846455a048c0fd00920374a02406b833615ca034c1852159019e06e80cf213e10e479c40658392429a02ec3e308da013a02dc4011a390036727805b001a353c0358e4500ba36140338d690b0215fc21c8e5b09560ecc40c87a1110500360068d2d00ba36140338d6901ee01a4024806480d70034696805d1b0a019c6b480f700d2016c02484351a9e0196066808b00c9003602d800d2ae63902033ce4f02a2019c02d4069801a390402d80371ad200d46968e4f01da0f6c0a889d9009d) (q (ReplayFast.packedGroup 6 0xdb416940459842011403c8c2b0b3630da043c61d08ae1b7c614896915962bc42488d06808b1b7c2949273105620cc87c8827113a1cc40229127230218cc37992c880f31b2436f852701c6122485e8297065e0c0c16a882b2c8d010636586df0e0e149c2448ca911d200e634d869d010d003e10c85bf05320d043368041136221940ad81130fa6063c05689708017002c01c800f262e0774001807901225a146264091a62e003c0058401022a024498b81dd001e01e401c865500161004001851702c2150406e84570682426c85091a9006d0586a1a812b8ea214c42874091a62e07740078079000600e40059685149900e698b8b07262e003c38a80912d35003eb959317160e3464b95931700160774001943502ea00e4274812b08ae05841f487090c3a309c5a38ca504320b34319800e82eb002c68c943500065cac07d931702ea329455b86c70b7e145c39485f9001e32ac786887f10be58ac8878c8e801f0c3496c800e82eb002c68c943508ae1874b9580fb262e000cb428969090633f4394830d001e1bcc4bc4161995611e4671412b88ae18742bf85b50c6a25a47868c27168e2adc43e870b04320a8202fca4d06822f5a01cc4570c3a11fa00bcc2117b60d045a1400b83ba002c00b97792db61d245e781611831005e57c800b83ba002c98b8c1d002e5cdc627401783ba00e461e86552b26005a01cc1dd0a2631046278039221e30c201cc0030dc60774b9a8bc90fae06fc59a400b8006002c98b80392e6e564c894812b003216fc5f88b5713ee0d040df85d10fae0d2c4a986e1060659dc0334039a62e2aca005c51700161d24210400b9882002c00195c703521d44b9c8b411902200c5e9400b8a2e002c29a803880830a643368219068258ea01cd10f1545002e28b84a700165bf420685ff00120db4abf827e8017077403c80030dc631043858487001632045e9829920d9002e28b84a70012499c1b682fa8007002c3a48b0b14a600e428b910f019a017c005874f16061d445758041002a000c0b2c52915a1000e30f80030506411c5cb400388ae18dcb87800310f61b9c37d90f907462e5a02fc04100161d3c58180390ea22bac02f85af27ba397a047c59b085d017e047805f15e9023e28b942b08c9017e43f887b109a43e49a9977b150a166c5684041801600e43a887490a6900e656f8041155e294c01c82250a3e564c8948a9b150a0d2c1a08af5037e400416d947700cd0106005874f1606010431b80390e924e943a88aeb0c3a115c1f48365103a21bcb2e942b2e1e07ec02f808f048608bca28405f87d20d9430e8637197e387465086952ee501060058749161500e6005874916160894005874f1606010402f803918d2564c5aa8ab7150a33741a08f612bb617c40cc405f80161d3c581875115d6149c94c88b9240e017c0b28c1b2b262e2202fc00b0ea22bac3a78b030e92059460d805f0a3e129c979819300110596005875115d6149c005874f16064a6445a910b14a650a45429593155d017e2d78c2d26aa110a020c00b0e9e2c0c3a88aeb08ae1d24020911f253101069788aea8073089461c400ba4ce060c01c804115d6017c0ba8a85030a0594581862d2376191435196b9032e00dc1a08b3d168a293432184a30a4e002a0cbcab718d22d545328cdc82cb05d45428039030605940aa8b5482eb05d40cb41998b5e32ea0cbc18315bd05d666c8b0302cb0104575818324ce2abc5608af507d2115c95f881b15a2473c978405f9582499c0c1803715ea294c0038adf155e08c402f4041807214740ba804102ca2d120bac0390a3a05d20c2d1c128ee0e02020c0390a3a560c14c96fb160606a42a0870b0306499c0208a4d19ba08648c383e90ffa00347e6815b033206343d480ad275a479c4b6898d1e6d01061c686c30a3a06a40c1804116aa106416c4041873a00e428e9583053206a410c91871f7656cc0204039830603349338c3918462ccc60d8c4900722bac28e81a90132560a01cc0cd18463124369926718362ccc0c18c3900be06fc5428cd91606115c01c41838a2e5df439285ff0d52140c29b926909aa43a20bad267167a05968c3803682c3055452640238a4e008a0aac341006d050618b8315009d04a63898129045600ca09fc20d172104f62448527065e224c41586c9217a460407184a103fa0a6414e93fe827715fc31d86e515ca21d209cc8a9116e4b4209bc82b105e43e445492d0825b0aa4470412b99ca006467f40a1814231ec4358032824318bc2134001825a04ac0a8805907ba0a4412282931a2e001c26a81210cd619dc22491b720165c441fb84bd096a02741fd80010b1504860a88291048a01641f282931a2e0482096c15100b20f9414882451d0604b40a8818700b20f74b4b412d825613540be912c8257054402c83e5052209141498d170ea6048208ec3592e79046e5748b0682330b84586411595c6002c57c410bab420632084c755006d04062af8567033503fe2a985510a66027a07ccbf515b1029632280a481ef1c441d340db888a036a07ac6c70dd500f63a9803c81e3093419d40ef8b122f72074c379000e0dea025c04b0839038e3848f4681bf126c26040db81ca169a06cc3cf02c102be0c48f63032102ae682801919d102462ce806980322be200ec28f015d001e1ba934301b200740e180ef0342) (ReplayFast.packedGroup 6 0x55e153833882330b2c519404f87ca055c027400380060462084c003021102ae00180aa815f000c05741fb8006153a0fcc0031ecd07de001833283eb000c43b41f3800647920f8c0030f1107b60018f6283d7000c14341e980065c720f0c00324990776001924a83b3000c48241d7800624020eac0030ea9073e0018b9e839b000c5bc41c980062b4a0e3c00314dd07160018c2e8387000c57041bf800630ea0ddc003196906be0018ac2834b000c5c941a180062a720cec00315fd06660018b04832f000c5de41938006343a0c7c003190d06160018b708307000c674417780062a1a0bac0030a41058e0018b8a82bf000c558415580062c4a0a8c00314a905060018af68257000c5d641238006309208ac0030db503be0018c1281db4264a1a40bb9dea3eac79981631f2502e61e881ba8107428427d909880ff15cc12285748087000c58640258dc22d8a00bc70f235a1404235923f11ee0dfc149835907b2050407440158b6244cca108024801f1c1c87c930f0edd002e29280b88007003c28e8d190016010c04184e90ea20054001822503525bec36f80370af215d42c58523017603ac1be834b2b92005c9428aba802b147402187512542147468c80ef0016010c3a881a90aea571c00a84bd09b212ec001971b2df6162c2fc80bb00fe03ac091837d04f216941a58303171e0d5c5d840bb8ea2146428e81151465020e021812b0ea2000c0d497390a3a15d4291822500165bec56c9285186e2fb40aa8b5280871474095822502a215743a896fd0e1a5becae3838d0d461aa405d8e530c8e12040c8802722ae586c163808300fa010a05dc38d0d521a8c3a895c72df614740a8855d2dfa1c340c5818d22ae02ec0768029004e1e6c163808300870e04021829482a31d4428e96fd2b8e06a42b9858b0c8e03b40c5811582a21e6a071c5af0b6a4f7454040cd880e2bea05ec553019902ce291834b04a9004e05e8a9b00265b3456f4013817a2a6c0018b09022a186c38b88a3232e02cc585801315d6149c96684e0817b000c58481150c361c5c45190f900262bac0598b0b12ba2b4405e92f1237e0e8c57e919514d902f60598b0b0caa000c584811500262bac4ae8ad10b362a141a1810881675b3c377817500262bac0018b09022a2b4430d8717115a1d8c4519197115220e445587d101c62a6c2b08adf0a4a123c43385f50166294c1a288c10556151c3748d3315fa5acc25740b395a2038c54d876d02ea158456f864f14da123c0018b09022a186c38b88a91146465c0098aeb10ce17ac2fa927b155e0fac0af8525115a1d8c41c88ab10de1f5415585450a8e1ba4229845b08ba34cc57e84af07560ebc7cc85a50b5a204405e94e30b5e07448f08e2104b202cc18e8ef682eb004c575800316120454568864f0c361c5c451919729362b7c29d806481c7000c58481150c361c5c1aa80e32a7a2b42071c8a3232e004c575937102b605c4a4d8ade8027038c00987511611004e08a8175287e2a6c009834b02ee2a1418689772f1e06f45298281047105de5608ee702ea2c2c08a943f153650ec568848704261c1c1a195750532003498e40139dce2c2c31b8175287e2a6c0098a5282eb2b0456f8ee7161605d408a8cf1114643e45ac8ad111521c1c24485330dea101c57e857f0dca463c444834b01422a6c14c8a852b7645144bb40a1a6c64d5c9b8915f055a184c1158169014200cc1dd845082eb294c1a38345150a06c454d41158d9e2b02071c11501c606c4542411581c62a14b9c8b091536285401b40e380062c2401b834714a503760018b08819b15340cd4091861a0a7c37983572c61021e0d4837c80bf06a46ad40458dea161a020c4b90845008e21482f2801f0334011800f008a017c0208bc3286a002c00188ef116e217c02286df28ba2f02020c05f004650d4005800f0a4e000c020897312de308421d8c468083017ca1a800b001e149c00186370082021a02fc00300161b7ca1a800f027a0114011805f001a03bc0488a7711de22d488588b7117218dc36f87070532222452282192df20cc2048d435001e008c001800b0dbe037202fc00b0a4e000c00b88ef1172481c31b80ef00be3fdc2df89d5275609b42c84023a86a002c0078527008a000c0118091151a3bb453b90a514890246316874f06ae482c191828f01d20df45768176801f003c0488c41156d02460078ab7001e2afc28b943500161cac0018461117221bc55d85bf285614d455040878006002c36f91a71172481c60f80030cda2cb2007c00f008a021c001800b01221d3c6208037015b29ec54883411491024636f8aad15062a645798a510fe24b7414c83410b5e2bec11093dd14d5021e007800b0e565cdc29a8adc801f021c001804500161cac00791290d52024429a8ad881231b7c942945d0a46226c564920714f619b4524400f94ea2a945458a431552145c0074087801650d400197890c3a115c4b4872b02c2002c00197890a46411c0434045a86a002c39580030e1a564c0488045015a108c24280e3156e045430e84572f1225a40b0c55b15b50456ac98aa481c723bc45a918524aa01e455040ad8016000c04895930e56005456b9788808b0244186830b02265cac001800b286a1b7c02280ad01bb04f455f40adae562b72048c977061a0c2c005872b0b36145c8a280092dfa)))) (q (q (ReplayFast.packedGroup 6 0x1c4003836b0076163c02f80310b8e3e9407e803523820ac4434403583de45147de4031800e0dac6f0805f00760d8c03f803103fa07bc7f08fbd03660b6c17888cb04ca0c2c08182e88063001c1b58edd16b601fc7eb804900be00ec01b85e51eb200c47f0803507920f347ea8fd30712546a01ac0352a120ac4a184031800e0dac7eb8edd1e3e022c5ad803500be00ec1e887ff2a121ddc7ee82b12ad2550400093b108023f4c7b9803080ff017c103803b06d600dc00380f32b3a0a547f081fd0bca3d640008fdc80e30d5c02f81e903fe0dac1b190430002061c874405f86d600dc1a8897703ed00ee1b1836b00763e440038fc503f6035477981ff1e62033c0ca87ab0f1a1ea48f380eb006e13cc7d4817b01363dbc49c825d056207ac7fc8353286246b40f4403b86c60dac01b820d0076542c1a8897503ed00ee106836306d6001c7e281fb01aa3bcc0ff8f31019e06543d491e70f5a00eca1a81a7210642341ff841b0522289a01dc36306d6052c0038fc503fe3cc406781fb041e146c05b805f00fe55b4038820120fa4244813803b01b1083e075809b09e63ea2106c36306d6422a0ffc26729c503561b1836b1c7e00dc06a8f9106a207dc0e08499211503561b58363000e3f1406a82df1e0a3dbc7d4817d211907ee71f8fef1fce0bac84541e9840e36320eac27f03ed04ce32a8132834f423c2a18fc483472a7c5448a570da203da086c64508e2043420a419b8ad62c1a021c00b008500be3a98b0b005e2b4403d90ab158100be3a98473005e06a4299857481ef0d143b2407b80f603fc07b9701156e2b1c97a8ad880f703dc07f807b0d8a101cb809271156e2b6c4559207182e2b6207fd701038503de07f815f01ee070a07fd701154a3b9cb468ae303360e4c563807b0dbe1b148d685af07be03fc0d196270a461be455b889b1126481c87c8827237e1cc45088adb0bbe18fc1d592ab21e2299a0d1d23f235a083c0d140ff81fe027c2b18eb311ed066e28d815281ef18bc07b407bae022b7a032c0dd008605440bb86df070d01765398a9512a2290201ed35726e20d44309822b045205a407481ab0066093c108803d07225b7c24980d68017050406e805d10de5b2c0cc800b038e18e430c85bf03f6197a02ec05d1dce50d202ec07b00ba0684327889b107620c43fc800b038e1bbc03283592d76148c29e81c30392037424786e30962049c4c381af02ee58d4a7a927280f75b2c0cc807b0c9e117442a884510760d2ca9e81c901ba1bbc03286e32d76148c0e191b1035e4ce4699854680bb5b2c005805c80f73b4442a854480175b2c0cc800b02be1944895874d286a5c7c0e4807b0a76070a005d26f00165c7c0e4400b8016070c0cd86b12e7d066e005924503850566b32819c8017037425396cb03320d6c0ac86ef0342002cabc830d2a3a0b5a005c6e3286a06bc247870902ee09d4005854b03390586b7f88b91755056632a808080db0d449b8815b00da228c8cb93390a46028209dc1a90ea658ca036c6cf25ca4cac52640418b361cac05c86df0d8a01b4186804103aa50d407481ff12ca0d2c3968160808318dc36286df239222ac45488a310de217c87c873122d2148c1a5813b08a6150415886f5061a06a4abc95bb2f325e3c0118325041a010437c8d470dfa17a46ea413b8c3618dc656866080db02e436f83351532166c56e8abf0e564b2c2b5840715f6148c24486c501f61bd438381a9038205640d3819b00da07a42758231155a5d5c31388ab027622a2118c0e1096e466a0f4ca991f5a0d14528419b957e2b740ad817b02fa02a45018aad01c211a41e9415981721b7c19a8a990b362b7455f92cb0ad607042fe815902b605ec0be8a032c1e2ab20acc72b00da39646d68321063a258a036c1a9053e04cc0cd806d25bd04fe36f86f9112643e4118918e81bf02e40cc81af0d921bd406f81c702b205dc14f813f03d206742b88231af4e0d2c0e895ba82b3037c0e380b9035e1b240d086df09b6136414c815903d2067437c857f112a5784a1d81c2827f4f742dd85af069615c206fc0b9035e1b240cc81a1069a15c420381f0817b29ac54c82b3150501b626c84db00da03ec09f8aef048a36340c680bd222e037a117cacf0a4a2b72112c4712ed9023e388830f011d087638d871d0d1e4b3a10dc17102e90836072826304020604a7f420b95760cfc560420992ee0c348a2829f287609dc17e86b129690816367813709410046370801083cf49cc77096348217538c08541918a6602820bcc6ef24a1052610d834d0c7e1cca0a3d1850ec21a4205cc013160502069b1805c80fb2efc05c90de80bb0d7c9a0937122be0194156816900fa01741b88fed1ee63b1c201957104024aec0f3407da6e205a41af82ad22be019415386ef08824a6c03e8081257619ba02ed35726e205a41af929722be0194b66870f028e05e41bb83110626017408a814880bb0d7c156915f054e1bbc180866f00ba05d20a3c14726820a9c9ab915f06be0ab49b881690dde0c043378ec706220c4c02e8373045600cc30981b12a1a112c323961b0321017611580330c265434225805d073502fe08a80be828f4dc40b4835f028e0c4c5d94147a6e205a41af8377028e2eca03ec35f253601f45d941ff8a4e2592099c32503a900be0d4819e804f00bc01381330959) (ReplayFast.packedGroup 6 0x32400b80070ea600243358371006200141f793db02a610ac20b8166800b0064317802b0d020fd400b80070ea600243358371051e00c4a088077000a06dc11681b900ce0112015c03521d200c40158019051e0a44149846b01d207e48d68313140a093cb8894e32d2d00d600c804f235900ae0588019052600c400380e9005611ec28d85792bfe0222015c03101d2005c00c8007286a135400485150a7e105418982fe802f0064018874300fe13543a590a70e9605e400b81f680330064018802b055a1c4c01d828f0526001c921803501ca19ac33b809d031a05a409483bb05d100d60158031003200d40ba853704a90066015803500321cac00396cd015500de2438204805700ec01a80190e560a3c1498031000e00ac04d95a1006e07b40578009000242ec85081f30dea03ec13f859b015210aa01bc28f0056568401d8035286a001c01b8cb9000211f201bce5702e900ae01d8035286a00641478031000e00ac01e80371fa100f601a8031000e00aca1a803b029a0a3c149866b0cee14e404e818d031205d4000909903ee023c0ea402b806a0a4c003802b02ea191465c80e500e206340008677010500ae01d803500320a3c14882930062001c2748711007a0dc4335867d0cee14e404e80af031a35cc00084f909ee125c0698fe503aa27bc05d827f05ee049480781b7010a00ac1d28a0b00be2f9201ec03500320a3c0188007006e42fc29b84d4807700ec2388058806f4d340f9803680771a040188007290a00d4a1a8293010a04640ba871101b2033a01ac019052200c43a981ab016a00ec01a863f2f321cac1478293000e036c0cf803f000600f40fa8065038a0124545403d8ea64d5c300803d07f900fe299808a8077144406d4035807614cc14880310ea606ac05a979901d20a3c003803f006a296c02d82dc807f07340b181a5039e055404c812a80770a440188753035602d40038577009e16a201ac459006d00661478031006a00ec01f87430ea62e84bcc8019175d00feb65803b02ea00d41478007032e2e845c68b95001217842918046807700ec01a828f2d965b340cb8b1514b60d14030403b807e148c297803a807f00c4147849105220a4c003808b270a0324065803f220500d601a80a5013d032e37a9611055e135c1df84ac814b032ca1a87110a460a3c1498031000e191406786810cee029426540cf81d2043414640cb800e0ca204fc0350a4604740188007008e02ac3a980e92dd6027c00140ab82ea0022023c04701170a4400387530396008c06580b4808f0a3c1498007286a05d40738cb90d0219dc0a6847d014a000201ac0ab01aa011c1b8866b0cfa19dc01d800702ea32e4018807f051e0a44149807100024d548508035007e0aba01ac18d013a1c4c01a40839d4e027201dd103008e19dc149828f0e220294335803100fe05c401d8497000a13f401a90a8807705bc0b880470cee19ac1498711013a19f43408371286a00c403f828f000e09cc0db869f01de582c0418001007603449f190ae808f50d4018807f000e039c075808b008e440c10d81ed006a11ba045c08b286a039c075803101d201fc0038415214e13ec0ab80ce8117039c2488711006203a41498007035a03c4057828d07aa022a078c29102d503ae018807f01e200d401b40e782ea0392038c00700e103960038cb921d20004038d3ad00e1035601880ab00fe0a4400387530396032c02c80b5077215e4288819f03ba063c0dd81850306064c1f4862b09ba22ca055c031000e03543a98473111e02ac06dc753051e001c65c857902160002055c75301d21d0c04f830d0155035626a80d515f2010c5598ad525ea2b1206cc291000e05ac0d680ae81ab1d2c08e853b02ea43a2067c30d01dd032e01881aa80c300dc322800706e21a043a586770ea60024a1a84d502ea426438882a301b601847e540b1839608d2017c02f01b900fe01f83b5044a14dc067403f820e1914065803f0a6e1324a42827d05d2402c05840cf8c8a11c448c900b12be4d5c14540cb8c8a041c01f948504fa113472b911700aa02c6156828a8117133c17384cc80ff1d2c376407185a20632023c031000e011ca42404f85220a4c018804f0cfa03a2030d0711dee54d479a405f9dbe3b642848b1d236a050c838405b85220a4c1b8804f008e0ff49ab404982461dd40df403b8b161454057403186d600dc0188351007609dc0fb403b86a20dac01b81f706b20dac01b8351006a0d8c18581130b3600c40988357069600ec0d080dd038e070c0d786df09121b2465b89f9116d00ee2cd804100b20ee401d8a41148a28f45248a53149e1ab49db88b5064226a201dc3450c521adc8c88a96806b295c08f804280630dac018835700be00d478a80e5019200a4a70403586d6001c0188f8700e23b4c01d858f1bb100c602f9145007600d40f781fd00c200c41ab807100be0dac8208ee92b3a40dc0248f2701ce022c3d591e12a8202c402d903080930dac01d803503de0d5c0fe90411c26017c10380e5052a19cc052403580620d5c003836b0076163c02f8207006e00d414a80cb01ce1eb43f58049061100d6018835700e2001c1b5803b0b1e00d45ad807f23660c2203fc36b006e01261a881ea806b0a4c02f803b06d6171c01a8309056253f49d840358fce1fac3cb87ad05c6454476a403186ae)) (q (ReplayFast.packedGroup 6 0xee45b885f0086037436f9181035d001e00c81a100860d4401788bb0ec6114cb66800703c21514a1a402f8032068415388b710be22e443680030dea0374017835d11320674b2c81d105f20c0c0d896510d9605da017c8b910de000c0e381511c4216bc9aa805e803322d4885804301ba1b7c18c8019005e01340e381f50146118c14b817702220502017c02f0386006418c88b5230a010c02681f5035e010cb0180c102be00eca1a404d8112006418c88b5221622e443680030dea03740218357010e05dc04895bb033a074497d8140805f22d488580190006166c0bb83190112021a00cc00302b6014c0af804d035e122401788b5230a13bc00c84e900a6057c021852301020782029c0dd035e056c45c92070072000c02186df2206070c8be85230302067460b8140803300bc06e81af0d9222d402186df03b2075c02b80950be6087c00c402f81ba06bc364815b11761d8c45b885f105e22d400184a700861b7c0ec81d70bde025c02d815f00a603ec2cd829f038657840ae83eb09d60a6c3ac8799025e0184a1a8b63005e460419388d90a890186299851b01c23e8475b84c680b7000c1f491030385015e45c80430e0e00e465f814080a706bc001804301ba1b7c0bb8299138e0136a0881c28073000c021863f0c76071c8ca819c800706bc02180030c76067431f81c727ba16bc01c815b233e06842f381c901ba1c1cb1e8aa7112643e403e40038072072402180dd0dbe075c029815f035e000c02d94350a52233402b9111116e115441c885f262a58d4b1e81fd0099016e2838038800706bc029815f0086037436f800b0386000c8be40538282072406e800b008606bc02981c300061fcc94288b710be01dc07a819c80a706bc0a0803902b6072402180dd0dbe1c4402988b718661cc2029c0dd00861b7c42f963d01ea51742d7819d00c201dc29180528073016c45b885f105e072406e803902ee0a7c0f381ae8073072402d8039034222d488588b700860a640518084810f0a640f5833080735b340e480390086067431d8879038500e60e48043001600e41a8805b116e072406e81af10be20e4b1a96830606049ca43405b8086037436f805b0342021c8df8731033a18fc44c81c6810f010c0e4800b007300e4001405b80fa021c045805b035d022e18c808b03ed016e03e804301ba1b7c65b81c70632072429581f70122016a03ec29902ee01f4045c04301ba1b7c65b81c7237e02440ce407d80860724005852b000614a4a1a804307f203740d7829902ee1a4c36f8cb7038e194c048819d00f6017cb1e813f11361ac4436910900fa0fca03dc04500f5021e04387f70662022610c8150810f072402180dd0dbe0884042c1c7035e217c06e80430e0e1b24243963d2692056202dc48701ba1b240218707033a15fc3e38aa70a52017ca1a8045010900ee000804b008a016a003c03b000d010632a8040810b03fc00340838caa037a000c001000d01ee03d8006810304ec003406b8caa01aa03fc655021101f632a810080ef1f940034071976e001a033c2b9000d01968ee800680c345fc003405f8caa07c202dd749000d0166b65800680a71394003404fa456001a025c645000d01263208006808f11cc00340458ea6001a01fc68b000d00ee000803a807b05e4040403b8ea6021a01cc529287e50d2018c695007100be3649764805700bc05c40278dea009a010c6ab03c50076362848f0dc60cf485195f70966151c2a283cb02862e6a004c1a9061a0022003cabf0332001c9728af2800f007458380070dbe2c0a003c8a321f222a441c801d160e001c01081992eea32dc56e8a6b005646fc57d90f119160eac8938ace8057007400380210a82066436785230236166c2488a832e0e0d0c14c815b0eca2942010ca99003a2c1c0038541004206640d88a51150618a43fa8347114643e48df8afb113229ac4728b02804314340cd401d86b21bbc00e96bb15b90076274835911ea23e400381990d9e54f4567822f160649acae292810dc611d200cc489091a122c3d34017835200261c0803101d1001ea1a8199000e4a5c583943f15ba2c0c9c7806d159d001e54c81990d9e1c145818ee7160e001c541834305324c7c05e88a900122b3ca1d8add09124d24066400990be066438284312c7a599457d40079606066402081c1159e044c9c7927315ba20bc10488a92eae2ab2002c3510321000600e8005001205f400c851500561d4c33e866b0d020dc400b862f051e0a44018800704fe055c0da8539000207dc076853f26aa0aba00ec009006254748ab814512ee0b4c00e805880130064002851500561d4c3408371002e0a3c018800700120624a71841f016e1044b4c853f08560fdc0b340098056070400c80050a2a1d4ca1a867d0cd61a041b88017051e0a44018800702fe56846b980090f6e00f401d82ad012605b4061803527620484019842b15ae3a541c58389213200847bd811500fa012c26982f5207500f6083810f036a0bdc0e994268077394c317817300a6029c0a6842b0369002600c80050a2a00ac3a994350cd61a041b8862f0062135437a8027006a05cc053814d2a3e06d2002c02b0ea650d43408371002e0064317828f052600c4003800907ea0324002934708fa00040c586f5004e05cc01ac0bf26ad00161478293003218bc015868107ea) (q (ReplayFast.packedGroup 6 0x3c00c801b2c5616bc5258233075607448518a631492085c31c8283047a5c3c9cb401ba86a000c02c835900261b1430d8719115621bc9a188a91072217c45687632a7a38c429d8523002a003c00c87d50fa2291c5308e21042e18e4141823d0c0616bc9df801f046500661ac953d1c62193c377870f21e2127c0f28441077a0dc41b080d705f20084113801a802b000c36287710b6a58ac55a400f80062b34476801d15b5002e007800b0b3650d400180150046240c00c8aca80470054105800a80330cfc0094015802a003c00594350006166c00c8ac1148a2ad4362862920960d144928a5f0c76024455e4019a86a002c00780150b36084c0018019068a070452381130a5200da00cd4350016003c2cd80032696228c87c80190bbe18a44668a46803350d400180152696228c0a4800b001e166c00c852902ca29840488acd10b22b2a00cd43500064d2c45687630d9e002c007859b04260c3400093330a8e0d2cbce4015801e002c158943500060054546859b0d9e2a3c3738529090e04e409b84a1153620e442f931516c613fc8c040158362002a007c00b286a06c40078a91153601e4546400f8006003c00a8adf14c61b7c07c8cb6802b002ca1a80030ad200545368ac10c7e0d34bb8401580061b1436f92e900f200c488084ed14be05843108aba801f002ca1a8003001e0d145248a5300f22912007c35700160c34a1a872b002a006445190f9237e3db437a80272b7604b4007401980064d2c55b8569028e22d410e401580160244a1a8adb15fa1b7c09e8abc801f228c87c88ab10da074431d86e50b3e46fc1d5852304f6015413780c700de010a005c00300161b4400c80250066003c0568a910e3625244558a63240e4f7452485af26a62b62007c0330b2a0064001800b0da250d401d871b1152228c87c91230072012400786f300960a644a4832b14da005429495b71dd9003e00c8033001e000c01193dc801f002c14c8003286a0064019803b00720004368871b1146448c87c88ab240e0fe401786e70a522334296800f0bda0d2c242808702b6127c2854039800637bc6458a8f129200e4530404b94b618fc4668c8b151d00ee00c81eb001500ce00c81f700761b9431d800300161b44a1a871b1156228c3e8886d21f246fc8c788cd0a4600cc1fc804d00a2440c0ad80531482015c454885f00962d3c009405794b6085c02b83ab0b3e091c9278a9480af114463d844680a7000c3688299044203dc51e4051951e1274530404da86a00ec001800b0da200640fb871b114643e48df803307f21c44291863b119a1b942bf8653009a125c30b8051151e291c14c866301ee1214b844051a86a000c0058019007607dc31d86d10e36228c87c88cd237e00cc02683f90a4622ac43686e50922010a026c3f900061b4438d88a321f246fc2919123042a088c113805102b6021c547807300061b4438d88a321f246fc29183f90446089c0288653231e0d2c9eb825f018a12441fc86f528c2135c9918075051a0dda019d4350076000c00586d1003207dc38d88a321f246fc8c7834b0a4622ac43688a90dca18ec2bf80250e561c145488a491eda0a641108629043222245318875090a194c1f380430446089c019804d088d00ce37a83ab0776167c082803303a21b62026c63b0dca010c37a84cd27ae135c0a593191a3d010e32986f50086133422884d7088e052c9918d1f03b6053a021c65307560ed42cf81d1029d00ee01280190006002c368943515b62a5c14c803b0a522b34881815b01ee293a01dca4f0006002c3688019152e0d0ca1a871b115a1d8c454885f053223b4478802515b603dc0ad910315fa2b34afb962b060e0c142a2931b0a8d0096a1a800300161b449948569003207dc0a388b5237e009401c8afd00061b7cbba8abc8073000c36881f70e3622ac903802fa7ba16bc8ca8a4726a62b2a012c0030da207dc38d88ab240e00944a48a3d118a16bc9a98a66804b000c547944d004716bc02e4019ad9a002ca1a8003003229241a893630c520d1c3fa8a63114618fc87c88cd158e028429188e515bd006600594350ad24d8c00186d12652008c00c8a608047000c0368a5f003318fc001937102b64c9c8cc86df0c52294a00aca6919162982005c01500165b3453d400b802a002c52c863f000615a49b88a3f02b64a8a00ac00b0e56023452c8003150a1ab445a876125ca29fa005c00b26c607da005ca850006002c52c863f00320052005c00b00021b7c00186c500461c6400a88a90c76217c54083570269008e00180198c5228fa00ac00b00021b7c00186c5286a1c64962892528e222a41a58a790ad2217c53d883719160ddc53b8a8106060092005c72b00fd001e001870516022b542188ac4800b59bc001c0070032001400140078032010c06e86df0072001c8b487310a46000c00581f5005e020c01d8133232a06740d781a90046466c229815f002a050201dc00300860064017808301ba1b7c01c80070e62148c0d4806a805f010c06e86df0072001c8b481f500320d2c398852300020114023804f007e019482991af00e1006602180dd0dbe00e40038731000607842cd81772206322c0ad819d003206840a88219010e1fe4903936d02810066021803901ba1b7c003873103c202cc8b44007800e00bc0008019034200ec2d7806726ad) (ReplayFast.packedGroup 5 0x71dce001c015800500121b7c00380450002000c023804f001e00fa004c007000a01ec0048068800b0014005857d15f1002e0058009000a2a2456280030c36001c0158011080e2b54371848700190046005800709d200240028a890056000c580824b0dc200544948ea2801b198c00c400b800a2b8c003802b0006001456288351152217c417848900122a24362870500162b5425086e32c6a0034977400b80061b140038407169e2c02002c0030c360024003802b0dbe002c00980151d4622a441c885f00222adc00b8a9111a20a645318005158e101c3078ada800b217c253963d2cca001200bcab700060e3c1a586df054e00d45638203090e58f4b1a8adb0b5e0c0c379806280235b341fc80031d4622a442f88ab10de21b436286df0bae148c1c7834b0c6e186c00b8a8d1dda194c0088abd022e193200bc0030dbe0e3c1a5801707f2001c12987b50f62035c0ef8050802f000c75188a910be0e3c1a58007040658f4b1a85af0606094c3da8029005a1ac41cd812d051100560018347002a2922009c00b001229ec0098015ad9a07da009c009001629ec53b8003000e00ac3628cf1071e22a442f96cd011a038ca1d963d14f1002e003802b0012000c362800725a6004c0058a79080e2a02005c0030d8a4b4c36f883500161224454885f105e1c1497786fd0942003615d800c80274dcc001400b800620d4454885f0d8a001c55a8407169e2af2004c0070056002c004400f8c2e0c7a005c1b10dbe0ac400181c10226003c020800b106a22ac45488a310da20bc87c927322d62a3c1a5834d05a65a4c00a400f861a001c0228016801725dc0de8abb0dbe1f5a004cac5000e00ac0048045000620d4454937316020a7c42f882f000e079c2038ad480130024003c00f00162be4005800f158a000c005800f000e2c0442c8b0a800f003c005800700062be436692e5115220bc0e08977022606f456293812ec23f2456a4007801e002c003806915c5001e005800f000e2c04645800f0016004c00cd6cd153d004e007800b15aa2c2c3718a890532000c562848712ce2be2003c003001e002c544859500322a7c0778299263e22a4003800f00162a2400c8003153e0a64009910302b6068a00cd6cd002715fc007800b15c62c2c3708ac50006003c0058a890e0a122497788a90fea295a007c561001e000c02c835900261b14a1a91c9115222b441c885f0ec638c4a9e85232daa232453d801d14f1005653c8a6101222b32007c2b1000601641ac80130d8a50d430d803d03ee1c6445588a9115a1f443ea886f1072217c3b193431c6254f429d8523002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34138 : (runProg 6 (evenMask 217) (s34138,get4 s34138 0) p34138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h44 h46 h64 h78 h79 h86 h91 h94 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34138 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3611,(R (R Z7527 u46 46) u94 94),(R u1 Z4 1)⟩,⟨(R u68 Z1002 68),(R Z4676 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1924,(R Z5407 u114 114),Z1924,Z1924⟩,⟨(R u117 Z2741 117),(R Z6409 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3829,(R Z7718 u44 44),(R u68 Z170 68)⟩,⟨Z1182,(R (R Z4947 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2076,Z5704,Z2076,Z2076⟩,⟨Z2905,(R Z6610 u44 44),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4113 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1393 91),(R (R Z5050 u15 15) u79 79),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2336,(R (R Z5860 u114 114) u124 124),Z2336,Z2336⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6864 u44 44),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4488,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z5232 u124 124),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6176,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3384,(R Z7172 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,(R Z7577 u64 64),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),Z4704,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1969,(R Z5547 u106 106),Z1969,Z1969⟩,⟨(R u53 Z2758 53),(R Z6478 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3868,(R (R (R Z7759 u44 44) u46 46) u94 94),(R u65 Z212 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R (R Z5776 u106 106) u114 114) u124 124),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u57 Z2929 57),(R Z6670 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4172 u86 86),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1453,(R Z5083 u86 86),Z1453,Z1453⟩,⟨(R Z2395 u106 106),Z5970,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3196,(R Z6958 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4556 u106 106),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1736,Z5291,Z1736,Z1736⟩,⟨Z2646,(R Z6254 u94 94),Z2646,Z2646⟩,⟨Z3430,(R Z7287 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3735,(R Z7632 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1129,(R (R (R Z4907 u15 15) u79 79) u86 86),Z1129,Z1129⟩,⟨(R u103 Z2021 103),Z5568,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2833 117),(R Z6537 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4053 u15 15) u79 79),(R (R Z7793 u46 46) u64 64),(R Z304 u39 39)⟩,⟨Z1310,(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),Z1310,Z1310⟩,⟨Z2223,Z5798,Z2223,Z2223⟩,⟨(R u121 Z2945 121),(R Z6706 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4246,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1505,(R Z5137 u86 86),Z1505,Z1505⟩,⟨Z2454,Z6022,Z2454,Z2454⟩,⟨Z3259,Z7014,Z3259,Z3259⟩⟩,⟨⟨Z885,Z4596,Z885,Z885⟩,⟨(R u103 Z1808 103),(R Z5334 u114 114),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2678,(R Z6312 u94 94),Z2678,Z2678⟩,⟨Z3498,(R Z7433 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3780,(R Z7674 u46 46),(R u4 Z153 4)⟩,⟨Z1160,(R (R Z4928 u15 15) u79 79),Z1160,Z1160⟩,⟨(R Z2053 u39 39),(R Z5670 u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2883 u64 64),(R Z6561 u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4093 u15 15) u79 79),(R (R Z7836 u44 44) u64 64),(R u68 Z361 68)⟩,⟨(R u91 Z1372 91),(R (R Z5034 u15 15) u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5829 u124 124),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z3001 57),Z6800,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4307,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u91 Z1597 91),(R (R Z5179 u86 86) u114 114),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2492,Z6110,Z2492,Z2492⟩,⟨Z3331,Z7093,Z3331,Z3331⟩⟩,⟨⟨Z956,(R Z4640 u124 124),Z956,Z956⟩,⟨(R u68 Z1862 68),Z5382,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2722 53),(R Z6348 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3566,(R Z7488 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R Z7541 u44 44),(R u1 Z10 1)⟩,⟨(R u68 Z1010 68),(R Z4680 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1948 u46 46),Z5411,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2745 117),(R Z6430 u44 44),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3837,(R Z7725 u44 44),(R u68 Z174 68)⟩,⟨(R Z1208 u32 32),(R (R Z4951 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2089 57),(R Z5757 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2909,(R Z6626 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4118 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R (R Z5054 u15 15) u79 79) u124 124),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2346,Z5865,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6880 u46 46) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4496,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1689 65),(R Z5255 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6202,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3390,(R Z7214 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R (R Z7596 u64 64) u94 94),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),Z4708,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,Z5552,Z1974,Z1974⟩,⟨(R u53 Z2762 53),(R Z6492 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3876,(R (R Z7763 u46 46) u94 94),(R u65 Z219 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2200,(R (R Z5780 u106 106) u124 124),Z2200,Z2200⟩,⟨(R u121 Z2933 121),(R Z6678 u44 44),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4182 u86 86),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1464,(R Z5087 u86 86),Z1464,Z1464⟩,⟨Z2407,Z5982,Z2407,Z2407⟩,⟨(R Z3209 u94 94),(R Z6977 u44 44),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4570 u106 106),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5299 u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2662,(R Z6274 u44 44),Z2662,Z2662⟩,⟨Z3469,(R Z7352 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3741,(R Z7642 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,(R (R (R Z4913 u15 15) u79 79) u86 86),Z1135,Z1135⟩,⟨(R u103 Z2025 103),(R (R Z5574 u114 114) u124 124),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2843 117),(R Z6545 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4057 u15 15) u79 79),(R Z7803 u44 44),(R Z328 u79 79)⟩,⟨Z1328,(R (R Z5022 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2233,(R Z5805 u114 114),Z2233,Z2233⟩,⟨(R u57 Z2949 57),Z6719,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4258,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5157 u86 86),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6046,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R u96 Z3294 96),(R Z7021 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),Z4604,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u4 Z1825 4),Z5339,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2683,Z6326,Z2683,Z2683⟩,⟨Z3505,(R Z7447 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3786,(R (R Z7684 u46 46) u64 64),(R u4 Z157 4)⟩,⟨Z1164,(R (R Z4932 u15 15) u79 79),Z1164,Z1164⟩,⟨(R u103 Z2058 103),(R Z5684 u124 124),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2893,(R (R Z6568 u64 64) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4098 u15 15) u79 79) u114 114),(R (R (R Z7845 u44 44) u46 46) u64 64),(R u68 Z371 68)⟩,⟨(R u91 Z1378 91),(R (R Z5038 u15 15) u79 79),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2295,Z5837,Z2295,Z2295⟩,⟨(R u57 Z3013 57),(R Z6817 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4386,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1640 96),(R Z5186 u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2496,(R Z6129 u94 94),Z2496,Z2496⟩,⟨Z3352,(R Z7117 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z970,(R Z4650 u114 114),Z970,Z970⟩,⟨(R u53 Z1879 53),Z5389,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2727 53),(R Z6361 u94 94),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3582,(R Z7502 u94 94),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R Z7552 u44 44),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R Z4689 u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1959,(R Z5416 u124 124),Z1959,Z1959⟩,⟨(R u117 Z2750 117),(R Z6445 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3854,(R Z7732 u64 64),(R u1 Z186 1)⟩,⟨(R u96 Z1226 96),(R (R Z4971 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2121 121),(R Z5763 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2917 57),Z6646,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z436,(R Z4126 u86 86),Z436,Z436⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5066 u86 86),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u78 Z2378 78),Z5871,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6907 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4500,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1706,(R (R Z5274 u106 106) u124 124),Z1706,Z1706⟩,⟨Z2582,(R Z6214 u44 44),Z2582,Z2582⟩,⟨Z3417,(R Z7247 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R Z7611 u64 64),(R u65 Z33 65)⟩,⟨Z1087,(R Z4724 u124 124),Z1087,Z1087⟩,⟨(R u103 Z2007 103),Z5558,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2787 117),Z6510,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3880,(R (R Z7767 u64 64) u94 94),(R Z250 u14 14)⟩,⟨Z1288,(R (R Z5000 u15 15) u79 79),Z1288,Z1288⟩,⟨(R Z2212 u44 44),(R (R Z5786 u106 106) u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z2937 121),(R (R Z6686 u44 44) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4206,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1472,(R (R Z5109 u86 86) u114 114),Z1472,Z1472⟩,⟨(R u103 Z2429 103),Z5994,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R Z3232 u64 64),(R Z6991 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z833,(R (R Z4578 u106 106) u124 124),Z833,Z833⟩,⟨Z1789,Z5303,Z1789,Z1789⟩,⟨Z2667,Z6294,Z2667,Z2667⟩,⟨Z3473,(R Z7369 u64 64),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3759,(R (R Z7651 u64 64) u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1148,(R (R (R Z4917 u15 15) u79 79) u86 86),Z1148,Z1148⟩,⟨(R u103 Z2029 103),(R Z5584 u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2847 117),(R (R Z6550 u44 44) u94 94),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4074 u15 15) u79 79),(R Z7817 u64 64),(R u4 Z340 4)⟩,⟨(R Z1335 u94 94),(R (R (R Z5026 u15 15) u79 79) u124 124),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2238,(R Z5817 u114 114),Z2238,Z2238⟩,⟨(R u57 Z2953 57),(R Z6747 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4286,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5166 u86 86) u114 114),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2483,(R Z6062 u94 94),Z2483,Z2483⟩,⟨(R u96 Z3306 96),(R (R Z7030 u44 44) u64 64),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z917,Z4620,Z917,Z917⟩,⟨(R u4 Z1837 4),Z5358,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2699,(R Z6332 u44 44),Z2699,Z2699⟩,⟨Z3531,(R Z7460 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3801,(R (R Z7692 u44 44) u94 94),(R u68 Z162 68)⟩,⟨Z1169,(R (R Z4936 u15 15) u79 79),Z1169,Z1169⟩,⟨(R u103 Z2062 103),(R Z5693 u114 114),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2897,(R Z6582 u44 44),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4103 u15 15) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1385 91),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2318 u46 46),Z5846,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 Z3039 121),(R Z6828 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4406,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1650 96),(R Z5192 u86 86),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2502,Z6146,Z2502,Z2502⟩,⟨Z3359,(R Z7131 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z980 4),Z4655,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),Z5396,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),Z6378,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3587,(R Z7511 u64 64),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R Z7566 u64 64),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),Z4694,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1964,(R Z5526 u114 114),Z1964,Z1964⟩,⟨(R u53 Z2754 53),(R Z6454 u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3861,(R (R Z7754 u44 44) u94 94),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),(R (R Z4975 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z5769 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2922 57),(R Z6660 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4142 u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1447,(R (R Z5078 u86 86) u106 106),Z1447,Z1447⟩,⟨Z2388,Z5954,Z2388,Z2388⟩,⟨(R Z3180 u64 64),Z6934,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4510,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1724,Z5284,Z1724,Z1724⟩,⟨Z2623,Z6234,Z2623,Z2623⟩,⟨Z3424,Z7270,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3719,(R (R Z7623 u44 44) u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,Z4731,Z1098,Z1098⟩,⟨(R u103 Z2012 103),(R Z5563 u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2810 53),Z6524,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3884,(R Z7786 u64 64),(R u78 Z269 78)⟩,⟨Z1299,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1299,Z1299⟩,⟨Z2219,(R Z5790 u114 114),Z2219,Z2219⟩,⟨(R u121 Z2941 121),(R Z6694 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4230 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1496 u94 94),(R (R Z5132 u86 86) u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2439,Z6008,Z2439,Z2439⟩,⟨Z3237,(R (R Z7000 u64 64) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z854 65),(R Z4586 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1799,(R Z5310 u124 124),Z1799,Z1799⟩,⟨Z2673,Z6306,Z2673,Z2673⟩,⟨Z3489,(R Z7396 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3763,Z7665,(R u4 Z144 4)⟩,⟨Z1155,(R (R Z4921 u15 15) u79 79),Z1155,Z1155⟩,⟨Z2045,(R Z5665 u106 106),Z2045,Z2045⟩,⟨Z2875,(R (R Z6556 u46 46) u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4086 u15 15) u79 79),(R (R Z7826 u44 44) u64 64),(R u4 Z347 4)⟩,⟨(R Z1339 u94 94),(R (R (R Z5030 u15 15) u79 79) u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2273,(R Z5823 u114 114),Z2273,Z2273⟩,⟨(R u121 Z2979 121),(R Z6783 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z595,Z4294,Z595,Z595⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5174 u86 86),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2487,(R Z6082 u44 44),Z2487,Z2487⟩,⟨Z3319,(R Z7081 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z942 u27 27),Z4630,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1854 68),(R Z5377 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6340,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3546,(R (R Z7479 u44 44) u46 46),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3823,(R Z7704 u64 64),(R u68 Z166 68)⟩,⟨Z1178,(R (R Z4943 u15 15) u79 79),Z1178,Z1178⟩,⟨Z2068,Z5698,Z2068,Z2068⟩,⟨Z2901,Z6594,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4107 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1389 91),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2323,(R (R Z5854 u114 114) u124 124),Z2323,Z2323⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6846 u94 94),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4474 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5206,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2506,Z6160,Z2506,Z2506⟩,⟨Z3376,(R Z7144 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z987 4),Z4666,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5402,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2737 117),Z6394,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3594,(R Z7521 u64 64),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R Z7528 u94 94),(R u1 Z5 1)⟩,⟨(R u68 Z1004 68),(R Z4677 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,Z5408,Z1931,Z1931⟩,⟨(R u117 Z2742 117),Z6418,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3830,(R Z7722 u64 64),(R u68 Z171 68)⟩,⟨Z1186,(R (R Z4948 u15 15) u79 79),Z1186,Z1186⟩,⟨Z2082,(R Z5705 u124 124),Z2082,Z2082⟩,⟨Z2906,(R Z6614 u46 46),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4114 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,(R (R (R Z5051 u15 15) u79 79) u124 124),Z1394,Z1394⟩,⟨Z2342,(R (R Z5861 u114 114) u124 124),Z2342,Z2342⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z6874 u44 44) u46 46),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4490 u114 114),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1659,Z5234,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6190,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3385,(R Z7197 u44 44),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R Z7583 u44 44),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),Z4705,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1971,(R (R Z5548 u106 106) u124 124),Z1971,Z1971⟩,⟨(R u53 Z2759 53),Z6482,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3873,(R (R Z7760 u44 44) u94 94),(R u65 Z213 65)⟩,⟨(R u121 Z1270 121),(R (R Z4993 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2161 u46 46),(R (R Z5777 u106 106) u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2930 121),(R Z6672 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4175 u86 86),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1458,(R Z5084 u86 86),Z1458,Z1458⟩,⟨Z2401,Z5972,Z2401,Z2401⟩,⟨(R Z3206 u94 94),Z6964,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4560 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1760 u106 106),(R Z5292 u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2649,Z6262,Z2649,Z2649⟩,⟨Z3441,(R (R Z7289 u46 46) u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3737,(R Z7633 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1131,(R (R (R Z4909 u15 15) u79 79) u86 86),Z1131,Z1131⟩,⟨(R u103 Z2022 103),Z5570,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2834 117),(R Z6538 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4054 u15 15) u79 79),(R Z7795 u64 64),(R (R Z306 u15 15) u39 39)⟩,⟨Z1313,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1313,Z1313⟩,⟨Z2224,Z5800,Z2224,Z2224⟩,⟨Z2946,(R Z6708 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z563 4),Z4248,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1507,(R (R Z5153 u86 86) u106 106),Z1507,Z1507⟩,⟨Z2463,(R Z6026 u64 64),Z2463,Z2463⟩,⟨Z3261,(R Z7015 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z887,(R Z4598 u114 114),Z887,Z887⟩,⟨Z1815,Z5336,Z1815,Z1815⟩,⟨Z2679,Z6314,Z2679,Z2679⟩,⟨Z3500,(R Z7439 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3782,(R Z7677 u64 64),(R u4 Z154 4)⟩,⟨Z1161,(R (R Z4929 u15 15) u79 79),Z1161,Z1161⟩,⟨(R Z2055 u39 39),(R Z5671 u106 106),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2884 u64 64),(R Z6562 u94 94),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4094 u15 15) u79 79),(R Z7842 u64 64),(R u68 Z365 68)⟩,⟨(R u91 Z1373 91),(R (R Z5035 u15 15) u79 79),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2292 u106 106) u124 124),Z5831,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3002 57),(R Z6801 u44 44),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4310,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1637 96),(R (R Z5182 u86 86) u114 114),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2493,Z6112,Z2493,Z2493⟩,⟨Z3337,(R Z7094 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u91 Z958 91),Z4644,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1863 68),Z5383,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2724 53),Z6350,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3568,(R Z7496 u44 44),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3639,Z7544,(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),(R (R Z4682 u114 114) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1949 u46 46),(R Z5412 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2747 117),(R Z6434 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3839,(R (R Z7726 u44 44) u64 64),(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),(R (R Z4967 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2091 57),(R (R Z5758 u106 106) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2910,(R Z6634 u44 44),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4119 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R (R Z5055 u15 15) u79 79) u124 124),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2347,(R Z5866 u124 124),Z2347,Z2347⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6882 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4497,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1694 65),Z5256,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6206,Z2576,Z2576⟩,⟨Z3412,(R Z7226 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R Z7601 u46 46),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),Z4716,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,Z5555,Z1975,Z1975⟩,⟨(R u53 Z2763 53),(R Z6493 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z225,Z3877,(R (R Z7764 u46 46) u94 94),Z225⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4997 u15 15) u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2207,(R Z5782 u106 106),Z2207,Z2207⟩,⟨(R u121 Z2934 121),(R Z6680 u44 44),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4183 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1469,(R Z5103 u86 86),Z1469,Z1469⟩,⟨Z2413,Z5986,Z2413,Z2413⟩,⟨Z3211,(R Z6978 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u96 Z803 96),(R Z4572 u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1765,(R (R Z5300 u114 114) u124 124),Z1765,Z1765⟩,⟨Z2663,(R Z6276 u44 44),Z2663,Z2663⟩,⟨Z3470,(R Z7353 u94 94),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,(R (R Z7647 u44 44) u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1137,(R (R (R Z4914 u15 15) u79 79) u86 86),Z1137,Z1137⟩,⟨(R u103 Z2026 103),(R Z5575 u114 114),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6546 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z334,(R (R Z4058 u15 15) u79 79),(R (R Z7808 u44 44) u46 46),Z334⟩,⟨Z1329,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1329,Z1329⟩,⟨Z2235,Z5809,Z2235,Z2235⟩,⟨(R u57 Z2950 57),Z6725,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4266,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1553,(R (R Z5159 u86 86) u114 114),Z1553,Z1553⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6050,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨(R u96 Z3299 96),(R Z7026 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R Z914 u114 114),Z4608,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u4 Z1828 4),(R Z5353 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2684,Z6328,Z2684,Z2684⟩,⟨Z3506,(R (R Z7448 u44 44) u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3787,(R Z7686 u64 64),(R u4 Z158 4)⟩,⟨Z1165,(R (R Z4933 u15 15) u79 79),Z1165,Z1165⟩,⟨(R u103 Z2059 103),Z5686,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2894,Z6570,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4100 u15 15) u79 79) u114 114),(R Z7846 u44 44),(R u68 Z372 68)⟩,⟨(R u91 Z1379 91),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2310,(R Z5838 u114 114),Z2310,Z2310⟩,⟨(R u121 Z3036 121),(R Z6824 u44 44),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4390,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1641 96),(R Z5189 u86 86),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2497,(R Z6130 u94 94),Z2497,Z2497⟩,⟨Z3353,Z7122,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z973 4),(R Z4651 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1888 53),Z5390,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2728 53),(R Z6362 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3583,(R Z7507 u44 44),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R Z7558 u44 44),(R u1 Z15 1)⟩,⟨Z1018,(R Z4690 u114 114),Z1018,Z1018⟩,⟨Z1961,Z5417,Z1961,Z1961⟩,⟨(R u117 Z2751 117),(R Z6448 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z188 1),Z3858,(R Z7746 u94 94),(R u1 Z188 1)⟩,⟨(R u96 Z1228 96),(R (R Z4972 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2123 121),(R (R Z5765 u106 106) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),(R Z6654 u44 44),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z440,(R Z4127 u86 86),Z440,Z440⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5071 u86 86),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2382,(R Z5872 u124 124),Z2382,Z2382⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6910,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z758,(R Z4502 u124 124),Z758,Z758⟩,⟨Z1712,(R Z5275 u106 106),Z1712,Z1712⟩,⟨Z2585,(R Z6218 u46 46),Z2585,Z2585⟩,⟨Z3418,(R Z7248 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R Z7613 u44 44),(R u65 Z34 65)⟩,⟨Z1088,(R Z4726 u124 124),Z1088,Z1088⟩,⟨(R u103 Z2008 103),Z5559,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2806,Z6512,Z2806,Z2806⟩⟩,⟨⟨(R Z253 u14 14),Z3881,(R (R Z7768 u64 64) u94 94),(R Z253 u14 14)⟩,⟨Z1289,(R (R Z5001 u15 15) u79 79),Z1289,Z1289⟩,⟨(R Z2213 u44 44),(R (R Z5787 u106 106) u124 124),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z2938 121),(R (R Z6688 u44 44) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4214 u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1473,(R (R Z5112 u86 86) u124 124),Z1473,Z1473⟩,⟨(R u103 Z2432 103),Z5998,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3233 u64 64),(R Z6992 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4580 u106 106) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u39 39),(R Z5304 u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2668,Z6298,Z2668,Z2668⟩,⟨Z3475,(R (R Z7388 u44 44) u46 46),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3760,(R Z7656 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1151,(R (R (R (R Z4918 u15 15) u79 79) u86 86) u124 124),Z1151,Z1151⟩,⟨Z2030,(R Z5585 u124 124),Z2030,Z2030⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z6552 u44 44) u94 94),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4076 u15 15) u79 79),(R Z7818 u44 44),(R u4 Z341 4)⟩,⟨(R Z1336 u94 94),(R (R Z5027 u15 15) u79 79),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2239,Z5818,Z2239,Z2239⟩,⟨(R u57 Z2954 57),(R Z6763 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4288,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1581 96),(R Z5168 u86 86),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2484,Z6070,Z2484,Z2484⟩,⟨(R u96 Z3310 96),(R (R Z7033 u46 46) u64 64),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨(R Z938 u27 27),Z4624,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1848 68),Z5362,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6334 u46 46),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3534,(R Z7467 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3803,(R (R Z7693 u46 46) u94 94),(R u68 Z163 68)⟩,⟨Z1175,(R (R Z4938 u15 15) u79 79),Z1175,Z1175⟩,⟨(R u103 Z2064 103),(R Z5694 u114 114),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2898,(R Z6584 u44 44),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4104 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1386 91),(R (R (R Z5043 u15 15) u79 79) u114 114),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2319 u46 46),Z5848,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6838 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4407,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1651 96),Z5201,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2503,Z6148,Z2503,Z2503⟩,⟨Z3372,(R (R Z7132 u44 44) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z982 4),Z4657,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),(R Z5397 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2734 53),(R Z6382 u44 44),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3589,(R Z7512 u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,Z7567,(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),Z4696,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1965,(R Z5529 u124 124),Z1965,Z1965⟩,⟨(R u53 Z2755 53),Z6462,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3862,(R (R Z7755 u46 46) u94 94),(R u65 Z206 65)⟩,⟨(R u57 Z1253 57),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2131 u106 106),(R Z5773 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2926 57),Z6662,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4150 u86 86) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1448,(R Z5080 u86 86),Z1448,Z1448⟩,⟨(R u78 Z2389 78),Z5958,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6940,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4511,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1726,Z5285,Z1726,Z1726⟩,⟨Z2634,Z6236,Z2634,Z2634⟩,⟨Z3425,(R Z7277 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3721,(R Z7624 u44 44),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1099,Z4732,Z1099,Z1099⟩,⟨(R u103 Z2013 103),Z5564,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2817 53),Z6526,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3885,(R (R Z7787 u44 44) u46 46),(R Z277 u86 86)⟩,⟨Z1300,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z1300,Z1300⟩,⟨Z2220,(R Z5793 u124 124),Z2220,Z2220⟩,⟨(R u121 Z2942 121),(R (R Z6698 u46 46) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4238,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1497 u94 94),(R Z5134 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u103 Z2441 103),(R Z6010 u44 44),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3245,(R Z7005 u46 46),Z3245,Z3245⟩⟩,⟨⟨Z859,(R Z4587 u106 106),Z859,Z859⟩,⟨(R u103 Z1802 103),(R Z5311 u124 124),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2674,Z6308,Z2674,Z2674⟩,⟨Z3491,(R Z7410 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3775,(R Z7666 u64 64),(R u4 Z145 4)⟩,⟨Z1156,(R (R Z4923 u15 15) u79 79),Z1156,Z1156⟩,⟨Z2047,(R (R Z5666 u106 106) u114 114),Z2047,Z2047⟩,⟨Z2878,(R Z6557 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4088 u15 15) u79 79),(R (R Z7833 u44 44) u46 46),(R u4 Z351 4)⟩,⟨(R Z1340 u94 94),(R (R Z5031 u15 15) u79 79),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2275,(R Z5824 u114 114),Z2275,Z2275⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),Z6787,(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨Z599,Z4295,Z599,Z599⟩,⟨(R u96 Z1588 96),(R Z5176 u86 86),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2488,(R Z6086 u46 46),Z2488,Z2488⟩,⟨Z3321,Z7083,Z3321,Z3321⟩⟩,⟨⟨(R u91 Z948 91),Z4632,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1857 68),(R Z5378 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2717 u124 124),Z6342,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3547,(R Z7480 u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3826,(R Z7707 u44 44),(R u68 Z167 68)⟩,⟨Z1179,(R (R Z4944 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2070,(R Z5699 u124 124),Z2070,Z2070⟩,⟨Z2902,(R Z6597 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4108 u15 15) u79 79),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1390 91),(R (R Z5047 u15 15) u79 79),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2325,(R Z5855 u114 114),Z2325,Z2325⟩,⟨(R Z3074 u64 64),(R (R Z6847 u64 64) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4480,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5207,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2507,Z6162,Z2507,Z2507⟩,⟨Z3378,(R Z7164 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z989 4),Z4670,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5403 u114 114),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2738 117),(R Z6398 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3595,(R Z7523 u94 94),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R (R Z7530 u64 64) u94 94),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),(R Z4678 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,(R Z5409 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2743 117),Z6422,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3833,(R (R Z7723 u44 44) u46 46),(R u68 Z172 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z4949 u15 15) u79 79) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2083,(R Z5706 u124 124),Z2083,Z2083⟩,⟨Z2907,Z6618,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4115 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1409,(R (R Z5052 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2344,(R Z5862 u114 114),Z2344,Z2344⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6876 u44 44),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4492 u114 114),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u1 Z1663 1),Z5251,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6193 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3386,(R Z7198 u46 46),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,Z7586,(R u65 Z27 65)⟩,⟨(R u117 Z1064 117),Z4706,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1972,(R Z5549 u106 106),Z1972,Z1972⟩,⟨(R u53 Z2760 53),Z6486,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3874,(R (R Z7761 u44 44) u94 94),(R u65 Z214 65)⟩,⟨(R u121 Z1271 121),(R (R Z4994 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5778 u106 106) u114 114),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u121 Z2931 121),(R (R Z6674 u44 44) u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4178 u86 86) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1459,(R (R Z5085 u86 86) u124 124),Z1459,Z1459⟩,⟨Z2402,Z5974,Z2402,Z2402⟩,⟨(R Z3207 u94 94),(R Z6967 u46 46),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4566 u106 106) u114 114),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5296,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2660,Z6270,Z2660,Z2660⟩,⟨Z3443,(R Z7306 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3738,(R Z7638 u44 44),Z88⟩,⟨Z1132,(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),Z1132,Z1132⟩,⟨(R u103 Z2023 103),(R Z5572 u114 114),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6541 u94 94),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4055 u15 15) u79 79),(R Z7796 u64 64),(R u103 Z317 103)⟩,⟨Z1316,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1316,Z1316⟩,⟨Z2228,(R Z5802 u114 114),Z2228,Z2228⟩,⟨(R u57 Z2947 57),(R Z6710 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4250,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1509,(R (R (R Z5154 u86 86) u106 106) u124 124),Z1509,Z1509⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6042,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3263,(R Z7017 u44 44),Z3263,Z3263⟩⟩,⟨⟨Z888,(R Z4600 u114 114),Z888,Z888⟩,⟨Z1818,(R Z5337 u124 124),Z1818,Z1818⟩,⟨Z2680,Z6318,Z2680,Z2680⟩,⟨Z3501,(R Z7443 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3783,(R (R Z7678 u44 44) u46 46),(R u4 Z155 4)⟩,⟨Z1162,(R (R Z4930 u15 15) u79 79),Z1162,Z1162⟩,⟨Z2056,(R Z5681 u114 114),Z2056,Z2056⟩,⟨(R Z2885 u64 64),(R (R Z6565 u64 64) u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4095 u15 15) u79 79),(R (R Z7843 u44 44) u46 46),(R u68 Z366 68)⟩,⟨(R u91 Z1375 91),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2293 u124 124),Z5834,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3010 57),Z6803,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4374,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 Z1638 96),(R Z5183 u86 86),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2494,Z6114,Z2494,Z2494⟩,⟨Z3341,Z7107,Z3341,Z3341⟩⟩,⟨⟨(R u91 Z961 91),Z4646,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1864 68),Z5385,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),Z6354,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3570,(R Z7500 u64 64),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R Z7545 u64 64),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),(R (R Z4684 u114 114) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1954,Z5414,Z1954,Z1954⟩,⟨(R u117 Z2748 117),Z6438,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3840,(R (R Z7729 u46 46) u64 64),(R u1 Z180 1)⟩,⟨(R u96 Z1216 96),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2093 57),(R Z5759 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2911,(R Z6638 u46 46),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4120 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5056 u15 15) u79 79),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2376,(R Z5867 u124 124),Z2376,Z2376⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6883 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4498,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1700 65),Z5257,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2580,Z6210,Z2580,Z2580⟩,⟨Z3413,(R Z7237 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R Z7604 u64 64),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),Z4718,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1976,(R Z5556 u124 124),Z1976,Z1976⟩,⟨(R u117 Z2781 117),(R Z6494 u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z228,Z3878,(R (R (R Z7765 u46 46) u64 64) u94 94),Z228⟩,⟨(R u121 Z1279 121),(R (R Z4998 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u44 44),(R (R Z5783 u106 106) u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z2935 121),(R Z6682 u44 44),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4186 u86 86),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1470,(R (R Z5105 u86 86) u106 106),Z1470,Z1470⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z5989 u94 94),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3230,(R Z6981 u64 64),Z3230,Z3230⟩⟩,⟨⟨Z811,(R Z4574 u106 106),Z811,Z811⟩,⟨(R Z1787 u39 39),(R Z5301 u114 114),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2665,(R Z6280 u46 46),Z2665,Z2665⟩,⟨Z3471,(R (R Z7358 u46 46) u94 94),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3757,(R (R Z7648 u46 46) u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1141,(R (R (R (R Z4915 u15 15) u79 79) u86 86) u114 114),Z1141,Z1141⟩,⟨(R u103 Z2027 103),(R Z5576 u114 114),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2845 117),(R Z6548 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4066 u15 15) u79 79),(R Z7810 u44 44),(R u4 Z335 4)⟩,⟨Z1330,(R (R Z5024 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2236,Z5813,Z2236,Z2236⟩,⟨(R u57 Z2951 57),(R Z6730 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4274 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1568,(R Z5164 u86 86),Z1568,Z1568⟩,⟨Z2481,Z6054,Z2481,Z2481⟩,⟨(R u96 Z3300 96),(R (R Z7027 u44 44) u46 46),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R Z4612 u124 124),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R u4 Z1831 4),Z5356,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2689,(R Z6329 u44 44),Z2689,Z2689⟩,⟨Z3527,(R (R Z7449 u46 46) u94 94),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3789,(R Z7687 u64 64),(R u68 Z160 68)⟩,⟨Z1166,(R (R (R Z4934 u15 15) u79 79) u124 124),Z1166,Z1166⟩,⟨(R u103 Z2060 103),Z5688,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2895,Z6578,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4101 u15 15) u79 79),(R (R Z7847 u44 44) u64 64),(R u68 Z373 68)⟩,⟨(R u91 Z1381 91),(R (R Z5040 u15 15) u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2313,(R Z5839 u114 114),Z2313,Z2313⟩,⟨(R u121 Z3037 121),Z6826,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4398 u114 114),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1642 96),(R (R Z5190 u86 86) u124 124),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2498,Z6136,Z2498,Z2498⟩,⟨Z3355,(R Z7123 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z976 4),(R Z4652 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1891 53),Z5393,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2729 53),Z6370,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3585,Z7509,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R (R Z7560 u44 44) u64 64),(R u1 Z18 1)⟩,⟨Z1023,(R Z4691 u114 114),Z1023,Z1023⟩,⟨Z1962,(R Z5522 u106 106),Z1962,Z1962⟩,⟨(R u117 Z2752 117),Z6450,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3859,(R (R Z7747 u64 64) u94 94),(R u1 Z192 1)⟩,⟨(R Z1231 u86 86),(R (R (R Z4973 u15 15) u79 79) u114 114),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u121 Z2125 121),(R Z5767 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),(R Z6656 u44 44),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z450,(R Z4134 u86 86),Z450,Z450⟩,⟨(R u96 Z1431 96),(R Z5072 u86 86),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u78 Z2383 78),(R Z5914 u94 94),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3158,(R Z6916 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4504 u124 124),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1720,(R Z5276 u106 106),Z1720,Z1720⟩,⟨Z2613,Z6224,Z2613,Z2613⟩,⟨Z3420,(R (R Z7256 u64 64) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3716,(R Z7617 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1090,(R Z4728 u124 124),Z1090,Z1090⟩,⟨(R u103 Z2010 103),(R Z5560 u114 114),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2807 53),(R Z6514 u44 44),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3882,(R Z7775 u64 64),(R Z254 u14 14)⟩,⟨Z1291,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1291,Z1291⟩,⟨Z2216,(R Z5788 u106 106),Z2216,Z2216⟩,⟨(R u121 Z2939 121),(R Z6690 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4216 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1487,(R Z5114 u86 86),Z1487,Z1487⟩,⟨(R u103 Z2435 103),Z6002,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R Z3234 u64 64),(R (R Z6996 u44 44) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4582 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1796 103),Z5306,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2671,Z6302,Z2671,Z2671⟩,⟨Z3477,(R Z7390 u44 44),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3761,(R Z7659 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1152,(R (R (R Z4919 u15 15) u79 79) u86 86),Z1152,Z1152⟩,⟨Z2041,Z5586,Z2041,Z2041⟩,⟨Z2859,(R (R Z6553 u46 46) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z7824 u44 44),(R u4 Z345 4)⟩,⟨(R Z1337 u94 94),(R (R Z5028 u15 15) u79 79),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2240,Z5819,Z2240,Z2240⟩,⟨(R u57 Z2955 57),(R Z6778 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4290 u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1583 96),(R (R Z5169 u86 86) u124 124),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2485,Z6074,Z2485,Z2485⟩,⟨(R Z3311 u124 124),(R Z7036 u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z940,(R Z4626 u114 114),Z940,Z940⟩,⟨(R u68 Z1851 68),(R Z5375 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6336 u46 46),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3540,(R Z7473 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3806,(R Z7694 u94 94),(R u68 Z164 68)⟩,⟨Z1176,(R (R Z4940 u15 15) u79 79),Z1176,Z1176⟩,⟨(R u103 Z2065 103),(R (R Z5695 u114 114) u124 124),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2899,(R Z6588 u46 46),Z2899,Z2899⟩⟩,⟨⟨Z387,(R (R Z4105 u15 15) u79 79),Z387,Z387⟩,⟨(R u91 Z1387 91),(R (R (R (R Z5044 u15 15) u79 79) u114 114) u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2320 u46 46),Z5849,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6839 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4410 u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1652 96),(R Z5202 u114 114),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2504,(R Z6150 u44 44),Z2504,Z2504⟩,⟨Z3373,(R Z7134 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z984 4),Z4658,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),Z5399,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2735 53),(R Z6386 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3591,Z7516,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R Z7574 u46 46),(R u65 Z23 65)⟩,⟨(R u53 Z1039 53),(R Z4698 u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1966,Z5531,Z1966,Z1966⟩,⟨(R u53 Z2756 53),Z6470,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3863,(R Z7757 u94 94),(R u65 Z207 65)⟩,⟨(R u57 Z1254 57),(R (R Z4977 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2145,(R (R Z5774 u106 106) u114 114),Z2145,Z2145⟩,⟨(R u57 Z2927 57),Z6664,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4158 u86 86),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1450,(R Z5081 u86 86),Z1450,Z1450⟩,⟨(R u78 Z2390 78),Z5962,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6941 u44 44),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4512,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1729,(R Z5289 u124 124),Z1729,Z1729⟩,⟨Z2635,Z6242,Z2635,Z2635⟩,⟨Z3427,(R Z7282 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3722,(R Z7625 u44 44),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1100,(R (R (R Z4904 u15 15) u79 79) u86 86),Z1100,Z1100⟩,⟨(R u103 Z2016 103),Z5565,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2819 53),(R Z6530 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z281,(R (R (R Z4050 u15 15) u79 79) u86 86),(R Z7789 u44 44),Z281⟩,⟨Z1302,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1302,Z1302⟩,⟨Z2221,Z5795,Z2221,Z2221⟩,⟨(R u121 Z2943 121),(R (R Z6700 u46 46) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4242 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1498 u94 94),(R (R Z5135 u86 86) u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u103 Z2444 103),(R Z6014 u46 46),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3247,(R Z7008 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z864,(R Z4588 u106 106),Z864,Z864⟩,⟨(R u103 Z1803 103),Z5312,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2675,(R Z6309 u94 94),Z2675,Z2675⟩,⟨Z3493,(R Z7422 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3776,Z7671,(R u4 Z149 4)⟩,⟨Z1157,(R (R Z4925 u15 15) u79 79),Z1157,Z1157⟩,⟨Z2050,(R Z5668 u106 106),Z2050,Z2050⟩,⟨(R Z2880 u64 64),(R Z6558 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4090 u15 15) u79 79),(R Z7834 u44 44),(R u4 Z352 4)⟩,⟨(R u91 Z1369 91),(R (R Z5032 u15 15) u79 79),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5825 u114 114) u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z2999,(R Z6792 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z618,Z4298,Z618,Z618⟩,⟨(R u91 Z1590 91),(R Z5177 u86 86),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2489,Z6094,Z2489,Z2489⟩,⟨Z3323,Z7087,Z3323,Z3323⟩⟩,⟨⟨(R u91 Z952 91),Z4636,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1859 68),(R (R Z5379 u106 106) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2718 u114 114) u124 124),Z6344,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3550,(R (R Z7482 u44 44) u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3827,(R Z7711 u64 64),(R u68 Z168 68)⟩,⟨Z1180,(R (R Z4945 u15 15) u79 79),Z1180,Z1180⟩,⟨Z2072,Z5701,Z2072,Z2072⟩,⟨Z2903,Z6602,Z2903,Z2903⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4110 u15 15) u79 79) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1391 91),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2330,(R Z5856 u114 114),Z2330,Z2330⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z6855 u64 64),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4484,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5226,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6166 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3380,(R Z7165 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z990 4),(R Z4674 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),(R Z5404 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2739 117),Z6402,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3596,(R Z7525 u94 94),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R Z7538 u64 64),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),(R Z4679 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1945 u46 46),Z5410,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2744 117),Z6426,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3835,(R Z7724 u44 44),(R u68 Z173 68)⟩,⟨(R Z1207 u32 32),(R (R Z4950 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2086 57),Z5707,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2908,Z6622,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4116 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1410,(R (R Z5053 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2345,(R Z5863 u124 124),Z2345,Z2345⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6877 u44 44) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4494,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u1 Z1672 1),Z5254,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6200,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3388,(R Z7201 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R Z7587 u64 64),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),Z4707,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1973,(R Z5550 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2761 53),(R Z6490 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3875,(R (R (R Z7762 u44 44) u64 64) u94 94),(R u65 Z218 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4995 u15 15) u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2189,(R Z5779 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2932 121),(R (R Z6676 u44 44) u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z493,(R (R Z4179 u86 86) u124 124),Z493,Z493⟩,⟨Z1461,(R Z5086 u86 86),Z1461,Z1461⟩,⟨Z2404,Z5978,Z2404,Z2404⟩,⟨(R Z3208 u94 94),(R Z6970 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4568 u106 106) u114 114),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5298 u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2661,Z6272,Z2661,Z2661⟩,⟨Z3446,(R Z7342 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,Z7641,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1134,(R (R (R Z4912 u15 15) u79 79) u86 86),Z1134,Z1134⟩,⟨(R u103 Z2024 103),(R Z5573 u114 114),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2836 117),(R Z6542 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4056 u15 15) u79 79),Z7801,(R u103 Z323 103)⟩,⟨Z1317,(R (R Z5021 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2230,(R Z5803 u114 114),Z2230,Z2230⟩,⟨(R u57 Z2948 57),Z6716,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4252,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1518,(R (R Z5156 u86 86) u106 106),Z1518,Z1518⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6044,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3292,Z7020,Z3292,Z3292⟩⟩,⟨⟨Z892,Z4602,Z892,Z892⟩,⟨(R u4 Z1822 4),Z5338,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2681,Z6322,Z2681,Z2681⟩,⟨Z3503,(R Z7445 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3784,(R (R Z7681 u44 44) u64 64),(R u4 Z156 4)⟩,⟨Z1163,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1163,Z1163⟩,⟨(R u103 Z2057 103),Z5683,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2892,(R (R Z6566 u64 64) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4096 u15 15) u79 79),(R (R Z7844 u44 44) u46 46),(R u68 Z367 68)⟩,⟨(R u91 Z1377 91),(R (R Z5037 u15 15) u79 79),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5836 u124 124),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z3011 57),(R Z6805 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4382 u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 Z1639 96),(R (R Z5184 u86 86) u124 124),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2495,Z6126,Z2495,Z2495⟩,⟨Z3351,(R Z7108 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z966,Z4648,Z966,Z966⟩,⟨Z1871,Z5388,Z1871,Z1871⟩,⟨(R u53 Z2726 53),Z6358,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3581,Z7501,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R Z7551 u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R Z4686 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1957,(R Z5415 u124 124),Z1957,Z1957⟩,⟨(R u117 Z2749 117),Z6442,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3841,(R Z7731 u64 64),(R u1 Z181 1)⟩,⟨(R u96 Z1217 96),(R (R Z4970 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2095 57),(R Z5760 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2914 57),Z6642,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4122 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1423 91),(R Z5057 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2377,Z5868,Z2377,Z2377⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6900 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4499,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1703 65),(R Z5273 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z6212,Z2581,Z2581⟩,⟨Z3415,(R Z7244 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R Z7607 u44 44),(R u65 Z32 65)⟩,⟨Z1079,Z4720,Z1079,Z1079⟩,⟨(R u103 Z2005 103),Z5557,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2782 117),Z6502,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3879,(R Z7766 u94 94),(R Z249 u14 14)⟩,⟨(R u121 Z1280 121),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2211 u44 44),(R Z5785 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u121 Z2936 121),(R (R Z6685 u44 44) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4190,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1471,(R Z5108 u86 86),Z1471,Z1471⟩,⟨Z2428,(R Z5990 u94 94),Z2428,Z2428⟩,⟨Z3231,(R Z6987 u44 44),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z814 1),(R Z4576 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u39 39),(R Z5302 u114 114),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2666,Z6286,Z2666,Z2666⟩,⟨Z3472,(R (R Z7361 u64 64) u94 94),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3758,(R Z7650 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,(R (R (R Z4916 u15 15) u79 79) u86 86),Z1146,Z1146⟩,⟨(R u103 Z2028 103),Z5583,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z6549 u44 44) u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4068 u15 15) u79 79),(R (R Z7811 u44 44) u64 64),(R u4 Z339 4)⟩,⟨Z1334,(R (R Z5025 u15 15) u79 79),Z1334,Z1334⟩,⟨Z2237,(R Z5814 u124 124),Z2237,Z2237⟩,⟨(R u57 Z2952 57),Z6734,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4282,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z5165 u86 86),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2482,(R Z6061 u94 94),Z2482,Z2482⟩,⟨(R u96 Z3305 96),(R Z7029 u44 44),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R (R Z916 u86 86) u114 114),Z4616,(R (R Z916 u86 86) u114 114),(R (R Z916 u86 86) u114 114)⟩,⟨(R u4 Z1834 4),(R Z5357 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2698,(R Z6330 u44 44),Z2698,Z2698⟩,⟨Z3530,(R (R Z7452 u64 64) u94 94),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3800,(R Z7691 u94 94),(R u68 Z161 68)⟩,⟨Z1167,(R (R Z4935 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u103 Z2061 103),Z5689,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2896,Z6580,Z2896,Z2896⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4102 u15 15) u79 79),(R (R Z7848 u44 44) u64 64),(R u68 Z377 68)⟩,⟨(R u91 Z1384 91),(R (R Z5041 u15 15) u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2316 u46 46),Z5843,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6827,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4405,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1649 96),(R (R Z5191 u86 86) u124 124),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2499,Z6138,Z2499,Z2499⟩,⟨Z3357,(R Z7127 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z978 4),Z4654,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5394 u124 124),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2731 53),Z6374,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3586,Z7510,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R Z7565 u64 64),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R Z4692 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1963,Z5525,Z1963,Z1963⟩,⟨Z2753,(R Z6453 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z193 1),Z3860,(R (R Z7753 u64 64) u94 94),(R u1 Z193 1)⟩,⟨Z1235,(R (R Z4974 u15 15) u79 79),Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R (R Z5768 u106 106) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2921 57),(R Z6658 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z456,(R Z4135 u86 86),Z456,Z456⟩,⟨(R u96 Z1432 96),(R Z5076 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u78 Z2384 78),Z5947,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6931 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4509,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1723,(R Z5282 u124 124),Z1723,Z1723⟩,⟨Z2622,Z6226,Z2622,Z2622⟩,⟨Z3422,(R Z7264 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3718,(R Z7622 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1093,Z4730,Z1093,Z1093⟩,⟨(R u103 Z2011 103),Z5562,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2808 53),(R Z6518 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3883,(R Z7781 u64 64),(R u78 Z263 78)⟩,⟨Z1296,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1296,Z1296⟩,⟨Z2217,Z5789,Z2217,Z2217⟩,⟨(R u121 Z2940 121),(R Z6692 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z546,Z4224,Z546,Z546⟩,⟨(R Z1495 u94 94),(R (R Z5128 u86 86) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u103 Z2438 103),Z6006,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R Z3235 u64 64),(R (R Z6997 u46 46) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4584 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z1797 103),(R Z5307 u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2672,Z6304,Z2672,Z2672⟩,⟨Z3488,(R (R Z7391 u44 44) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3762,Z7660,(R u4 Z143 4)⟩,⟨Z1153,(R (R (R Z4920 u15 15) u79 79) u86 86),Z1153,Z1153⟩,⟨Z2044,(R Z5664 u106 106),Z2044,Z2044⟩,⟨Z2865,(R (R Z6554 u46 46) u94 94),Z2865,Z2865⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z7825 u44 44),(R u4 Z346 4)⟩,⟨Z1338,(R (R Z5029 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2241,Z5822,Z2241,Z2241⟩,⟨(R u57 Z2956 57),Z6781,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4291 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5171 u86 86),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2486,Z6078,Z2486,Z2486⟩,⟨Z3317,(R Z7077 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R Z941 u27 27),(R Z4628 u114 114),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1853 68),(R (R Z5376 u106 106) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2715 u114 114),Z6338,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3545,(R Z7478 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3808,(R (R Z7696 u64 64) u94 94),(R u68 Z165 68)⟩,⟨Z1177,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1177,Z1177⟩,⟨(R u103 Z2066 103),(R Z5697 u114 114),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2900,Z6592,Z2900,Z2900⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4106 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1388 91),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2322,(R Z5853 u114 114),Z2322,Z2322⟩,⟨Z3061,(R (R Z6843 u44 44) u94 94),Z3061,Z3061⟩⟩,⟨⟨(R u78 Z680 78),Z4418,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5205 u124 124),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2505,(R Z6154 u46 46),Z2505,Z2505⟩,⟨Z3375,(R (R Z7136 u64 64) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z986 4),Z4659,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5401,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2736 53),Z6390,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3593,Z7520,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,Z7576,(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),(R Z4700 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1968,(R (R Z5545 u106 106) u114 114),Z1968,Z1968⟩,⟨(R u53 Z2757 53),(R Z6474 u44 44),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3866,(R (R Z7758 u64 64) u94 94),(R u65 Z208 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4978 u15 15) u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5775 u106 106) u114 114),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u57 Z2928 57),Z6666,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4171 u86 86),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1452,(R (R Z5082 u86 86) u114 114),Z1452,Z1452⟩,⟨(R u78 Z2394 78),Z5966,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3183 u46 46),(R Z6945 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4554 u106 106),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1735,Z5290,Z1735,Z1735⟩,⟨Z2639,(R Z6253 u94 94),Z2639,Z2639⟩,⟨Z3428,(R (R Z7283 u44 44) u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3733,(R (R Z7626 u44 44) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1101,(R (R (R Z4905 u15 15) u79 79) u86 86),Z1101,Z1101⟩,⟨(R u103 Z2018 103),(R Z5566 u114 114),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2821 53),(R Z6532 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R (R Z4052 u15 15) u79 79) u86 86),(R (R Z7790 u44 44) u64 64),(R (R Z303 u15 15) u39 39)⟩,⟨Z1305,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1305,Z1305⟩,⟨Z2222,Z5797,Z2222,Z2222⟩,⟨(R u121 Z2944 121),Z6702,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4244 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1499,(R Z5136 u86 86),Z1499,Z1499⟩,⟨(R Z2450 u79 79),Z6018,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3258,Z7009,Z3258,Z3258⟩⟩,⟨⟨Z882,Z4592,Z882,Z882⟩,⟨Z1805,Z5333,Z1805,Z1805⟩,⟨Z2677,(R Z6310 u94 94),Z2677,Z2677⟩,⟨Z3495,(R Z7429 u44 44),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3778,(R Z7672 u64 64),(R u4 Z152 4)⟩,⟨Z1158,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1158,Z1158⟩,⟨(R Z2052 u39 39),(R (R Z5669 u106 106) u124 124),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2881 u64 64),(R Z6560 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4092 u15 15) u79 79),(R Z7835 u44 44),(R u4 Z353 4)⟩,⟨(R u91 Z1370 91),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2290 u106 106),(R Z5827 u114 114),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3000 57),Z6798,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z619,(R Z4302 u124 124),Z619,Z619⟩,⟨(R u91 Z1592 91),(R (R Z5178 u86 86) u114 114),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2491,Z6102,Z2491,Z2491⟩,⟨Z3327,Z7089,Z3327,Z3327⟩⟩,⟨⟨(R u91 Z954 91),(R Z4638 u124 124),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1860 68),(R Z5381 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),(R Z6346 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3563,(R (R Z7485 u46 46) u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3828,(R Z7713 u44 44),(R u68 Z169 68)⟩,⟨Z1181,(R (R (R Z4946 u15 15) u79 79) u114 114),Z1181,Z1181⟩,⟨Z2073,(R Z5702 u124 124),Z2073,Z2073⟩,⟨Z2904,Z6606,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1392 91),(R (R Z5049 u15 15) u79 79),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2334,(R Z5859 u114 114),Z2334,Z2334⟩,⟨(R Z3076 u44 44),(R Z6858 u44 44),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u78 Z687 78),Z4486,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1657 96),Z5227,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6174,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3382,(R Z7171 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z999 68),(R Z4675 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),(R (R Z5405 u114 114) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2740 117),Z6406,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3603,(R (R Z7526 u44 44) u94 94),Z3603,Z3603⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34138 ok34138)
