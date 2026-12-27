import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s40504 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326211) (lf 990896381961420826) (lf 90117)) (node (lf 3825541159) (lf 123151745449991) (lf 3825541159) (lf 3825541159)) (node (lf 55531042054213) (lf 1135009369000935482) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961569) (lf 16845766704) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1812045835) (lf 3547567) (lf 127554355527716) (lf 1812045835)) (node (lf 105015240155303) (lf 837765192095219740) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124496039062568972) (lf 1080983764853276756) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789404901) (lf 999881590043754508) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 1044957173300133968) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 1080987063388209180) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556881) (lf 9298240003512342544486) (lf 123709085556881) (lf 123709085556881)) (node (lf 7584211047) (lf 101164599672846) (lf 7584211047) (lf 7584211047))) (node (node (lf 18143888187405) (lf 963865986695086126) (lf 18143888187405) (lf 18143888187405)) (node (lf 11584834534455803985946) (lf 9150620984139798331438) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 103972048106303450790821912) (lf 124809334931478) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980582645) (lf 104463537258516) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1204363) (lf 3178773) (lf 6789140497428692369440) (lf 1204363)) (node (lf 15637815465) (lf 1035945570965700694) (lf 15637815465) (lf 15637815465)) (node (lf 12027736550504451858438) (lf 8855446063959214129210) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 57731139018789) (lf 1022431477373730878) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9887797105876965343236) (lf 3391829) (lf 118759067680816) (lf 9887797105876965343236)) (node (lf 62125695688745) (lf 1008905279020367900) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707854109071898132620) (lf 1135039055815114836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855486620552901755048) (lf 6936804511016068513804) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10256777027746147745798) (lf 3408255) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416606359) (lf 8264952088618760306734) (lf 12416606359) (lf 12416606359)) (node (lf 46734814781461) (lf 124809334849548) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577312605488510795824) (lf 5903633724897170210836) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1288063580436119574) (lf 837768495663366196) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 68723570860061) (lf 8412634130898297126964) (lf 68723570860061) (lf 68723570860061)) (node (lf 1794139) (lf 124809469181978) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 6789122477532624715798) (lf 2040055) (lf 2040055)))) (node (node (node (lf 122887) (lf 3178785) (lf 990896382364074016) (lf 122887)) (node (lf 12550758539) (lf 1135026961925505114) (lf 12550758539) (lf 12550758539)) (node (lf 5973352521) (lf 1035940071327039564) (lf 5973352521) (lf 5973352521)) (node (lf 9003074083391570215076) (lf 1044959922079203408) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288473615) (lf 3539291) (lf 127555697705016) (lf 3288473615)) (node (lf 16174686377) (lf 112155823800348) (lf 16174686377) (lf 16174686377)) (node (lf 14966907023) (lf 9150621006130030886998) (lf 14966907023) (lf 14966907023)) (node (lf 1941731) (lf 7231790287708884205582) (lf 1941731) (lf 1941731))) (node (node (lf 5973155865) (lf 112155286536199) (lf 5973155865) (lf 5973155865)) (node (lf 1107989974287270038) (lf 8043699246124900122670) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 122610110882003) (lf 124809334865934) (lf 122610110882003) (lf 122610110882003)) (node (lf 974899) (lf 6789122476433113088020) (lf 974899) (lf 974899))) (node (node (lf 12013838499) (lf 918836583665713159) (lf 12013838499) (lf 12013838499)) (node (lf 1564859) (lf 8855419039062914973748) (lf 1564859) (lf 1564859)) (node (lf 9224371956933029609626) (lf 138003608764448) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641107641) (lf 104463671476246) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1253511) (lf 3260721) (lf 14899478560) (lf 1253511)) (node (lf 15906349197) (lf 1080990363332509798) (lf 15906349197) (lf 15906349197)) (node (lf 6107537483) (lf 9298167931624653324364) (lf 6107537483) (lf 6107537483)) (node (lf 1908841) (lf 15570108515) (lf 1908841) (lf 1908841))) (node (node (lf 14027071633) (lf 3309929) (lf 122060556189758) (lf 14027071633)) (node (lf 33538930286643) (lf 138546787287068) (lf 33538930286643) (lf 33538930286643)) (node (lf 12396644407632368042000) (lf 8486529217773582450784) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389533805) (lf 999883789201260558) (lf 8389533805) (lf 8389533805))) (node (node (lf 3959644171) (lf 131950321729564) (lf 3959644171) (lf 3959644171)) (node (lf 2039993) (lf 9298122879135705120814) (lf 2039993) (lf 2039993)) (node (lf 8191327264458147414166) (lf 124809334915092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056371) (lf 6936768486617095995412) (lf 2056371) (lf 2056371))) (node (node (lf 56628003282983) (lf 112155823800327) (lf 56628003282983) (lf 56628003282983)) (node (lf 104466222612640) (lf 918836584202731578) (lf 104466222612640) (lf 104466222612640)) (node (lf 14967070935) (lf 1022421580158320678) (lf 14967070935) (lf 14967070935)) (node (lf 1711436585663037500) (lf 7674566195271317061658) (lf 1711436585663037500) (lf 1711436585663037500))))) (node (node (node (node (lf 286731) (lf 3178761) (lf 107762474844186) (lf 286731)) (node (lf 7046766629) (lf 126452897726548) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115943860034904068) (lf 8486466146488078221370) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8302034753247350751392) (lf 1022435875017654328) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11476770955) (lf 3162439) (lf 103365233573926) (lf 11476770955)) (node (lf 131403519221903) (lf 981880382318559260) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793849485) (lf 1035951066443415636) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404873) (lf 6936669403027247153164) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 83417800140907063963435012) (lf 3506553) (lf 14765719640) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 1080989262411497500) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855446076609772716176) (lf 1022398488668962828) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7449927727) (lf 999903580410855438) (lf 7449927727) (lf 7449927727))) (node (node (lf 10478020867438799962132) (lf 1026916381478387758) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 103916399648923) (lf 9298276001523035996206) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930391) (lf 16845553686) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980549813) (lf 114359142055956) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597587) (lf 3293461) (lf 6936768493214165762080) (lf 1597587)) (node (lf 3959808043) (lf 1117010363385823237) (lf 3959808043) (lf 3959808043)) (node (lf 15503777987) (lf 8855464078357723643962) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076771388835266596) (lf 1044959920871243838) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13758505101) (lf 3359063) (lf 127555160834096) (lf 13758505101)) (node (lf 1450159) (lf 1116991671687872540) (lf 1450159) (lf 1450159)) (node (lf 14966989003) (lf 9150566962934502342742) (lf 14966989003) (lf 14966989003)) (node (lf 909421) (lf 103363488743436) (lf 909421) (lf 909421))) (node (node (lf 14429642899) (lf 3539327) (lf 14429642899) (lf 14429642899)) (node (lf 12416508055) (lf 7527109347266800336942) (lf 12416508055) (lf 12416508055)) (node (lf 12544308436063486623764) (lf 15234859020) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132506789224625) (lf 82473304375316) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6509830173) (lf 1008905281637974068) (lf 6509830173) (lf 6509830173)) (node (lf 16980091067) (lf 963869282075836468) (lf 16980091067) (lf 16980091067)) (node (lf 1558295504352788506) (lf 15234973722) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2039929) (lf 990879889018322966) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1171591) (lf 3178789) (lf 7969876233336327274528) (lf 1171591)) (node (lf 12684976293) (lf 1080987064931844192) (lf 12684976293) (lf 12684976293)) (node (lf 14027399367) (lf 8043744298613848326220) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798886) (lf 124809469689944) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957261) (lf 3440993) (lf 999906882032795708) (lf 5435957261)) (node (lf 3959840803) (lf 1026932871938015260) (lf 3959840803) (lf 3959840803)) (node (lf 999913480043151502) (lf 8412724223781565628506) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1958115) (lf 5682272792713718054926) (lf 1958115) (lf 1958115))) (node (node (lf 14563877015) (lf 9060384796) (lf 14563877015) (lf 14563877015)) (node (lf 1515577) (lf 9150503890549486485550) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 1022399588717477908) (lf 122610110881943) (lf 122610110881943)) (node (lf 13651122103079349665842) (lf 7674566191972782178324) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 55528894308389) (lf 1008908580172857402) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819341497) (lf 8855446060660679245876) (lf 12819341497) (lf 12819341497)) (node (lf 139103322218715) (lf 1022408385884373028) (lf 139103322218715) (lf 139103322218715)) (node (lf 1121531563521802424) (lf 114359276273686) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1253509) (lf 3522869) (lf 96768029491236) (lf 1253509)) (node (lf 1062952877965000844) (lf 1135033558861054054) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14698520779) (lf 9150666036628746534988) (lf 14698520779) (lf 14698520779)) (node (lf 62129454243913) (lf 990869992742436876) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1543675923) (lf 3408241) (lf 7969885260326791331908) (lf 1543675923)) (node (lf 33538930286629) (lf 1035945568885194780) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027432137) (lf 8855473106447699329120) (lf 14027432137) (lf 14027432137)) (node (lf 8389501005) (lf 7231844330904412749838) (lf 8389501005) (lf 8389501005))) (node (node (lf 102264984453258) (lf 136347495137287) (lf 102264984453258) (lf 102264984453258)) (node (lf 12416622745) (lf 9150566940944269787182) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 15234924564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 7010591491709087449108) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10847144907794660253702) (lf 981896877879017548) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1597507) (lf 8412634134196832010298) (lf 1597507) (lf 1597507)) (node (lf 193520556769360) (lf 1022435873809694758) (lf 193520556769360) (lf 193520556769360)) (node (lf 139104127525053) (lf 87971265249306) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 114359544709146) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 136347495596039) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 8265123232001670463546) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013430876934635680) (lf 16845832248) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 13624270987) (lf 3342663) (lf 14899527718) (lf 13624270987)) (node (lf 131404458745999) (lf 1080959575597105180) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510062301325) (lf 1035953265466703956) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905372803301) (lf 6493974566855176880140) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 810731505810817156) (lf 3391869) (lf 15571058792) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 1117019159478976540) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107619411) (lf 1022407284762116108) (lf 6107619411) (lf 6107619411)) (node (lf 16175194287) (lf 108861181181966) (lf 16175194287) (lf 16175194287))) (node (node (lf 4228128795) (lf 1080959575597105157) (lf 4228128795) (lf 4228128795)) (node (lf 9224227824150620029098) (lf 8264979113515059462196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136904298930377) (lf 1022408385213284378) (lf 136904298930377) (lf 136904298930377)) (node (lf 991351) (lf 14899380244) (lf 991351) (lf 991351)))) (node (node (node (lf 106501) (lf 3227927) (lf 7969822190140798730272) (lf 106501)) (node (lf 1433771) (lf 1135024762902249558) (lf 1433771) (lf 1433771)) (node (lf 1646665) (lf 9150620990736868098106) (lf 1646665) (lf 1646665)) (node (lf 134705812644005) (lf 1022435875957178438) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 3154239499) (lf 3211609) (lf 104465953177656) (lf 3154239499)) (node (lf 11879702673) (lf 963872580610506780) (lf 11879702673) (lf 11879702673)) (node (lf 14027382927) (lf 8855446079352376918102) (lf 14027382927) (lf 14027382927)) (node (lf 909411) (lf 114358605185036) (lf 909411) (lf 909411))) (node (node (lf 2214797335) (lf 98959536390149) (lf 2214797335) (lf 2214797335)) (node (lf 12819259543) (lf 8264979110216524578862) (lf 12819259543) (lf 12819259543)) (node (lf 48934106587207) (lf 1130488178395004942) (lf 48934106587207) (lf 48934106587207)) (node (lf 1085498367919390896) (lf 6936669407425293664276) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10625756950164750401552) (lf 1080962875541815348) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 16980091061) (lf 1080962874132299828) (lf 16980091061) (lf 16980091061)) (node (lf 122610379350171) (lf 1022413883174158368) (lf 122610379350171) (lf 122610379350171)) (node (lf 13872496543863466164312) (lf 6789149499130388987926) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 204817) (lf 3309861) (lf 990900780410650656) (lf 204817)) (node (lf 11879620749) (lf 1035953267681312868) (lf 11879620749) (lf 11879620749)) (node (lf 14564270277) (lf 8855401037858544992332) (lf 14564270277) (lf 14564270277)) (node (lf 135805324288199) (lf 16846094424) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9731956877) (lf 3391845) (lf 999917877149237308) (lf 9731956877)) (node (lf 12148170915) (lf 1135019264605519900) (lf 12148170915) (lf 12148170915)) (node (lf 1071978770662473870) (lf 8486529214475047567450) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1859787) (lf 7305586271203111387150) (lf 1859787) (lf 1859787))) (node (node (lf 12416458905) (lf 119855827861532) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 1008901980485746734) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976631495) (lf 1022408384810631188) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 8560009907512451268628) (lf 2007251) (lf 2007251))) (node (node (lf 12148056227) (lf 1080966172666970117) (lf 12148056227) (lf 12148056227)) (node (lf 12819308705) (lf 8855464075059188760628) (lf 12819308705) (lf 12819308705)) (node (lf 123160135155916) (lf 1022421580024102948) (lf 123160135155916) (lf 123160135155916)) (node (lf 2072827) (lf 14765178902) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384593) (lf 3309881) (lf 990895283120865316) (lf 1384593)) (node (lf 34637904994343) (lf 1135039055815114757) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663115) (lf 1008923970718318676) (lf 1663115) (lf 1663115)) (node (lf 62129454227529) (lf 5903624713299868942348) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403094675) (lf 3359091) (lf 14765555780) (lf 10403094675)) (node (lf 64325524299797) (lf 1008926169741606940) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101206729) (lf 9298240000213807661152) (lf 15101206729) (lf 15101206729)) (node (lf 1974509) (lf 87970459942926) (lf 1974509) (lf 1974509))) (node (node (lf 981886983751221386) (lf 138546786828295) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16711622825) (lf 8855446057362144362542) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769431) (lf 1022405086409916438) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131093) (lf 7010609506107596963860) (lf 8121131093) (lf 8121131093))) (node (node (lf 11745419427) (lf 1035940073541779532) (lf 11745419427) (lf 11745419427)) (node (lf 13356277955) (lf 9298077849736501100602) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401054597152) (lf 1022418282294476848) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1139548160517701820) (lf 96767358402586) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 14765211674) (lf 1138823)) (node (lf 11879653541) (lf 138547525812308) (lf 11879653541) (lf 11879653541)) (node (lf 1630279) (lf 9150566947541339553850) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 138003474776124) (lf 1892579) (lf 1892579))) (node (node (lf 1155085) (lf 3244369) (lf 104465416306736) (lf 1155085)) (node (lf 8781505959783715651726) (lf 918833285130780700) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629901) (lf 1080990361923141716) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803273) (lf 999887087601975308) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 98966248267908) (lf 3506557) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002857884217955877012) (lf 1135043453861691420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 1022424876948422668) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 122060555796494) (lf 1974385) (lf 1974385))) (node (node (lf 1812127759) (lf 1116988374025961518) (lf 1812127759) (lf 1812127759)) (node (lf 9224227823600260169882) (lf 918833285667848244) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117015867454570648) (lf 1022431474957811738) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 974935) (lf 7231817313704694988822) (lf 974935) (lf 974935)))) (node (node (node (lf 1155205) (lf 3490077) (lf 7010609512704666730528) (lf 1155205)) (node (lf 11745452195) (lf 1035947770123173978) (lf 11745452195) (lf 11745452195)) (node (lf 7047028807) (lf 9298276008120105762874) (lf 7047028807) (lf 7047028807)) (node (lf 9003074085041039229124) (lf 15235334214) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 783705509597364358) (lf 3391835) (lf 118759604551736) (lf 783705509597364358)) (node (lf 16174686377) (lf 1035930175722176540) (lf 16174686377) (lf 16174686377)) (node (lf 14966939847) (lf 8855464093750886432854) (lf 14966939847) (lf 14966939847)) (node (lf 811051) (lf 14899314700) (lf 811051) (lf 811051))) (node (node (lf 3825410069) (lf 102258473926661) (lf 3825410069) (lf 3825410069)) (node (lf 16577454231) (lf 9150422825756193669166) (lf 16577454231) (lf 16577454231)) (node (lf 12618104419557713788950) (lf 1022413881966198798) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 958547) (lf 999883789603913748) (lf 958547) (lf 958547))) (node (node (lf 2617548835) (lf 1116991672695062580) (lf 2617548835) (lf 2617548835)) (node (lf 4228341807) (lf 8855401024664405458996) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066907) (lf 1022435873407041568) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496542763149099064) (lf 101165136543766) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 598057) (lf 3457327) (lf 999917875270189088) (lf 598057)) (node (lf 15906250893) (lf 1117018060839911524) (lf 15906250893) (lf 15906250893)) (node (lf 15638143177) (lf 8855419052257054507084) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394310) (lf 2056412) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715085) (lf 3539301) (lf 127555966140476) (lf 10805715085)) (node (lf 1466515) (lf 125351037141020) (lf 1466515) (lf 1466515)) (node (lf 53331750395921) (lf 9150621008329054142554) (lf 53331750395921) (lf 53331750395921)) (node (lf 1663147) (lf 5903651735997144842254) (lf 1663147) (lf 1663147))) (node (node (lf 1269787) (lf 125353386082332) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 1135002771931168814) (lf 12416622761) (lf 12416622761)) (node (lf 122609976533143) (lf 855765299705135124) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023635) (lf 990882087907393556) (lf 2023635) (lf 2023635))) (node (node (lf 15369314469) (lf 1116994971095728186) (lf 15369314469) (lf 15369314469)) (node (lf 12685025441) (lf 9298194940028278063156) (lf 12685025441) (lf 12685025441)) (node (lf 138553499295948) (lf 1044959919126413348) (lf 138553499295948) (lf 138553499295948)) (node (lf 208915598835820) (lf 6789122479731647971354) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 1646761) (lf 3473723) (lf 8560172045895129923620) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 1135043453861691397) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388921925) (lf 1117010363385823316) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642313) (lf 7231790286609372577804) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013723795) (lf 3506547) (lf 14765572166) (lf 12013723795)) (node (lf 101716973740197) (lf 1117012562409111580) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948497) (lf 9298194966416557129828) (lf 16174948497) (lf 16174948497)) (node (lf 16980484301) (lf 91268994875406) (lf 16980484301) (lf 16980484301))) (node (node (lf 33537319477275) (lf 837765197128482862) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064487979) (lf 8855464071760653877294) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526426865737) (lf 1022413882503069718) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389566517) (lf 8560136008302017871892) (lf 8389566517) (lf 8389566517))) (node (node (lf 8486285992611741450374) (lf 1135019265209892940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8338874188302428700867) (lf 1026922976333430842) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 1022435874480783408) (lf 123710025179345) (lf 123710025179345)) (node (lf 25636552766) (lf 7010609509406131847194) (lf 25636552766) (lf 25636552766)))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 999903581216161818) (lf 90119)) (node (lf 7046766631) (lf 123154362794068) (lf 7046766631) (lf 7046766631)) (node (lf 55531042086981) (lf 8043744288718243676218) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 1022420481854636088) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 2885787659) (lf 3195205) (lf 990888686185218086) (lf 2885787659)) (node (lf 97318524477583) (lf 918829986595848220) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510062301387) (lf 1117012562409111636) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835916005) (lf 82472767504396) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1220629) (lf 3424633) (lf 14899871824) (lf 1220629)) (node (lf 134702859493557) (lf 1117015860944044060) (lf 134702859493557) (lf 134702859493557)) (node (lf 132505178579089) (lf 9298276032309361573990) (lf 132505178579089) (lf 132505178579089)) (node (lf 925807) (lf 999902480899211278) (lf 925807) (lf 925807))) (node (node (lf 33537319477269) (lf 981880385204600878) (lf 33537319477269) (lf 33537319477269)) (node (lf 11584825526706189451290) (lf 9298194936729743179822) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 103972048137830297584074776) (lf 124809469149206) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712114405) (lf 990899680093700116) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1335435) (lf 3195157) (lf 6936714450018637217824) (lf 1335435)) (node (lf 15637881001) (lf 1035945571099918422) (lf 15637881001) (lf 15637881001)) (node (lf 14430052551) (lf 9150593969139103825978) (lf 14430052551) (lf 14430052551)) (node (lf 107598678076773038304280644) (lf 972881979761164350) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9887797112474236461060) (lf 3424597) (lf 122060556075056) (lf 9887797112474236461060)) (node (lf 62125695688721) (lf 1026919677798285340) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854107422429315212) (lf 1135043453861691476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150634525732254580904) (lf 101164465455116) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10268893331) (lf 3441023) (lf 10268893331) (lf 10268893331)) (node (lf 12819308711) (lf 8855247898978539700270) (lf 12819308711) (lf 12819308711)) (node (lf 48933972254741) (lf 124809469067276) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488242360368) (lf 6789077440436839301140) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1288063580436119566) (lf 918833288956182580) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 68723570810909) (lf 8855355988668131672116) (lf 68723570810909) (lf 68723570810909)) (node (lf 190221619183690) (lf 138003608715290) (lf 190221619183690) (lf 190221619183690)) (node (lf 16577781975) (lf 7010483406417541988374) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 188423) (lf 3211553) (lf 999903581618815008) (lf 188423)) (node (lf 11879669925) (lf 1026943869269082208) (lf 11879669925) (lf 11879669925)) (node (lf 7047094345) (lf 1080976068271833164) (lf 7047094345) (lf 7047094345)) (node (lf 1892455) (lf 15235416144) (lf 1892455) (lf 1892455))) (node (node (lf 5435957263) (lf 3318163) (lf 990896384243122236) (lf 5435957263)) (node (lf 16174686353) (lf 963882476215304220) (lf 16174686353) (lf 16174686353)) (node (lf 16040648847) (lf 9150666042126304673878) (lf 16040648847) (lf 16040648847)) (node (lf 2056429) (lf 990873291411587086) (lf 2056429) (lf 2056429))) (node (node (lf 10268893333) (lf 112159246352412) (lf 10268893333) (lf 10268893333)) (node (lf 1107986675349635222) (lf 8265060175009817395246) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 119311441748119) (lf 138003608616974) (lf 119311441748119) (lf 119311441748119)) (node (lf 811091) (lf 6936696429023057936404) (lf 811091) (lf 811091))) (node (node (lf 11476983971) (lf 102263507550266) (lf 11476983971) (lf 11476983971)) (node (lf 12819325103) (lf 9150566944242804670516) (lf 12819325103) (lf 12819325103)) (node (lf 9224362949183415074970) (lf 1044959918857977888) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136904835801273) (lf 990899680227917846) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1384583) (lf 3309873) (lf 127554087092256) (lf 1384583)) (node (lf 846773498378748044) (lf 1080990363466727526) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 5167996939) (lf 8855464088253328293964) (lf 5167996939) (lf 5167996939)) (node (lf 62129454243941) (lf 15571116136) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14027202705) (lf 3457387) (lf 14765506622) (lf 14027202705)) (node (lf 31339638579237) (lf 981902372551442460) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396716465226405969936) (lf 8855464099248444571744) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584194637) (lf 84671925010446) (lf 7584194637) (lf 7584194637))) (node (node (lf 6107389979) (lf 131948911755271) (lf 6107389979) (lf 6107389979)) (node (lf 16711622825) (lf 8265123225404600696878) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571222) (lf 124809469132820) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859795) (lf 8560081965106489327636) (lf 1859795) (lf 1859795))) (node (node (lf 56628003266595) (lf 112159246417996) (lf 56628003266595) (lf 56628003266595)) (node (lf 104466222547104) (lf 7896125300132025040954) (lf 104466222547104) (lf 104466222547104)) (node (lf 123160269373654) (lf 1022424878693253158) (lf 123160269373654) (lf 123160269373654)) (node (lf 1711436585663037500) (lf 7969714100451206758426) (lf 1711436585663037500) (lf 1711436585663037500))))) (node (node (node (node (lf 548875) (lf 3211529) (lf 108861986488346) (lf 548875)) (node (lf 3825606697) (lf 131950321729620) (lf 3825606697) (lf 3825606697)) (node (lf 125907840311491) (lf 8855401027962940342330) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976714764448) (lf 124809469427768) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 13624254603) (lf 3211591) (lf 990896382766727206) (lf 13624254603)) (node (lf 96218744414351) (lf 1008901980485435420) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510062301381) (lf 1080987063388209236) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789404841) (lf 990876589812301836) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 14899937368) (lf 83418980732527781374738436)) (node (lf 134702859460773) (lf 1117018059967332380) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 1022399588180606988) (lf 1728595) (lf 1728595)) (node (lf 909359) (lf 104463134605326) (lf 909359) (lf 909359))) (node (node (lf 10478020865789331144716) (lf 1026916379263352839) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 103916399583387) (lf 7527109350565335220276) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709622509721) (lf 1022405086678351898) (lf 123709622509721) (lf 123709622509721)) (node (lf 16443547829) (lf 118757188632596) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597603) (lf 3326229) (lf 7674638256163890004000) (lf 1597603)) (node (lf 3959775267) (lf 1117010364392734806) (lf 3959775267) (lf 3959775267)) (node (lf 127008023044291) (lf 9150611983537613340730) (lf 127008023044291) (lf 127008023044291)) (node (lf 134706081112293) (lf 16845881406) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 918813498284261508) (lf 3408215) (lf 7010609525898806263864) (lf 918813498284261508)) (node (lf 16174686383) (lf 1135006070465789980) (lf 16174686383) (lf 16174686383)) (node (lf 14027415695) (lf 9298140915524447191126) (lf 14027415695) (lf 14027415695)) (node (lf 893027) (lf 990896381021896716) (lf 893027) (lf 893027))) (node (node (lf 963853893275631750) (lf 138547391594503) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577405095) (lf 837765193840148526) (lf 16577405095) (lf 16577405095)) (node (lf 12544308434414017740820) (lf 1022399588314824718) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085498367919587536) (lf 5903651739295679725588) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6509830169) (lf 1026919680013271092) (lf 6509830169) (lf 6509830169)) (node (lf 12685107381) (lf 981883680853753908) (lf 12685107381) (lf 12685107381)) (node (lf 1558295504352788506) (lf 16845586458) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 66528440164409) (lf 999887088273063958) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1237127) (lf 3195173) (lf 990899680899006496) (lf 1237127)) (node (lf 11476967565) (lf 1135030260326170720) (lf 11476967565) (lf 11476967565)) (node (lf 14564270279) (lf 8265105227498765598796) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563297027211302) (lf 1044959922616074328) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288604689) (lf 3490145) (lf 107764756545596) (lf 3288604689)) (node (lf 3959840787) (lf 1035940071326973980) (lf 3959840787) (lf 3959840787)) (node (lf 1071971074081079438) (lf 8855446081551400173658) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056431) (lf 5903633721598635327502) (lf 2056431) (lf 2056431))) (node (node (lf 10805780629) (lf 117653515763717) (lf 10805780629) (lf 10805780629)) (node (lf 66524279119913) (lf 9298077843139431333934) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804250415303) (lf 1022401787740766228) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023669) (lf 7969714097152671875092) (lf 2023669) (lf 2023669))) (node (node (lf 10773132748219717271556) (lf 1026922978548154426) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12819341489) (lf 9150593965840568942644) (lf 12819341489) (lf 12819341489)) (node (lf 139103053766861) (lf 1022413883442593828) (lf 139103053766861) (lf 139103053766861)) (node (lf 9187586568371679461560) (lf 990910675344359446) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1384581) (lf 3211577) (lf 7010591500505180471332) (lf 1384581)) (node (lf 1062952877562298508) (lf 1135033558256893959) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 13758980235) (lf 9298239989218691383372) (lf 13758980235) (lf 13758980235)) (node (lf 66527500755017) (lf 999877191997177868) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812111379) (lf 3441009) (lf 108864805060676) (lf 1812111379)) (node (lf 33538930286613) (lf 1080981565829988380) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101206733) (lf 9150621011627589025888) (lf 15101206733) (lf 15101206733)) (node (lf 16175177957) (lf 7674566188674247294990) (lf 16175177957) (lf 16175177957))) (node (node (lf 119857170497674) (lf 136348502523932) (lf 119857170497674) (lf 119857170497674)) (node (lf 16711622837) (lf 9298140893534214635566) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 16845537300) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 7969822183543728963604) (lf 2007157) (lf 2007157))) (node (node (lf 11342766243) (lf 1008918475643289676) (lf 11342766243) (lf 11342766243)) (node (lf 4765294659) (lf 8486421110491804434490) (lf 4765294659) (lf 4765294659)) (node (lf 193520556769312) (lf 1044959919260631078) (lf 193520556769312) (lf 193520556769312)) (node (lf 1139548161054703836) (lf 90170288537626) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 999917874867535898) (lf 1138821)) (node (lf 11879653543) (lf 138546787287045) (lf 11879653543) (lf 11879653543)) (node (lf 1026930679425286276) (lf 8412697184591615311930) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 827491) (lf 1022431477239513148) (lf 827491) (lf 827491))) (node (node (lf 11476885643) (lf 3457357) (lf 101166881374256) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 1116988373152940060) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 1080989262411497556) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388489) (lf 6936696424625011425292) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 83572884127876) (lf 3416479) (lf 15571075176) (lf 83572884127876)) (node (lf 9002857885867424759972) (lf 1135033558256893980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102157552558725185994768402) (lf 1022408384273760268) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1958119) (lf 990906276760911886) (lf 1958119) (lf 1958119))) (node (node (lf 2214780943) (lf 1080959577006932014) (lf 2214780943) (lf 2214780943)) (node (lf 9224227824150620029082) (lf 8486340042399976734772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904298930329) (lf 1022418280818081818) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121147495) (lf 127553281785876) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 172037) (lf 3293463) (lf 990893083829141536) (lf 172037)) (node (lf 1400995) (lf 1008926172224684122) (lf 1400995) (lf 1400995)) (node (lf 4899528773) (lf 9298194943326812946490) (lf 4899528773) (lf 4899528773)) (node (lf 128108474179749) (lf 124809335324742) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9961448974183116652550) (lf 3227993) (lf 107764488110136) (lf 9961448974183116652550)) (node (lf 16174686383) (lf 981886979388424220) (lf 16174686383) (lf 16174686383)) (node (lf 16040845521) (lf 9150593984532266614870) (lf 16040845521) (lf 16040845521)) (node (lf 909387) (lf 118756651761676) (lf 909387) (lf 909387))) (node (node (lf 3825410071) (lf 98964972404764) (lf 3825410071) (lf 3825410071)) (node (lf 12013854871) (lf 8412553062806469427246) (lf 12013854871) (lf 12013854871)) (node (lf 48934106587159) (lf 1022405085873045518) (lf 48934106587159) (lf 48934106587159)) (node (lf 1085498367650955440) (lf 7010456383720266088468) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 15100813465) (lf 1080962874132037639) (lf 15100813465) (lf 15100813465)) (node (lf 2072765) (lf 1116991671688134708) (lf 2072765) (lf 2072765)) (node (lf 121510733439131) (lf 1022420480244023328) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872496543863466164280) (lf 7305658333195195957270) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 335889) (lf 3162407) (lf 108862389141536) (lf 335889)) (node (lf 15906250917) (lf 1080989263820882020) (lf 15906250917) (lf 15906250917)) (node (lf 15638012101) (lf 9150548943038434689100) (lf 15638012101) (lf 15638012101)) (node (lf 128108608413863) (lf 15235530972) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715087) (lf 3424613) (lf 118759872987196) (lf 10805715087)) (node (lf 12148170899) (lf 117653516222492) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 8855464095949909688410) (lf 1712209) (lf 1712209)) (node (lf 1859755) (lf 990874390923231246) (lf 1859755) (lf 1859755))) (node (node (lf 14563942553) (lf 123154362794012) (lf 14563942553) (lf 14563942553)) (node (lf 1405189058262794264) (lf 1026916379263664174) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 122609976631447) (lf 1022413882368851988) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007219) (lf 87970862596116) (lf 2007219) (lf 2007219))) (node (node (lf 15369281699) (lf 1080966174076698682) (lf 15369281699) (lf 15369281699)) (node (lf 12819243169) (lf 9150611980239078457396) (lf 12819243169) (lf 12819243169)) (node (lf 138553499295962) (lf 1022431475628900388) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056411) (lf 14899396630) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1646737) (lf 3359035) (lf 103365099356196) (lf 1646737)) (node (lf 26941189316623) (lf 1135039056419192944) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698504387) (lf 1026938369496236116) (lf 14698504387) (lf 14698504387)) (node (lf 62129454227497) (lf 6051198665889813790732) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12013707411) (lf 3391859) (lf 14899773508) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 1026940568519524380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948553) (lf 9298276029010826690656) (lf 16174948553) (lf 16174948553)) (node (lf 16980484325) (lf 90169483231246) (lf 16980484325) (lf 16980484325))) (node (node (lf 981886983751221386) (lf 138547525812252) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16711622809) (lf 9150593962542034059310) (lf 16711622809) (lf 16711622809)) (node (lf 53332287332425) (lf 1130491477466808342) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121131061) (lf 7969840197942238478356) (lf 8121131061) (lf 8121131061))) (node (node (lf 127005338427555) (lf 1080976069681348684) (lf 127005338427555) (lf 127005338427555)) (node (lf 13624713411) (lf 963872580610719802) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212121) (lf 1022424879364341808) (lf 123710025212121) (lf 123710025212121)) (node (lf 9335178535360133824700) (lf 6936804518712649908250) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1044957169676255258) (lf 1204359)) (node (lf 12416524453) (lf 981902375437156438) (lf 12416524453) (lf 12416524453)) (node (lf 12027664485213765386246) (lf 9298140900131284402234) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859779) (lf 1044959920737026108) (lf 1859779) (lf 1859779))) (node (node (lf 42333143965709) (lf 3342673) (lf 107763951239216) (lf 42333143965709)) (node (lf 8781505959783715618958) (lf 98961684070428) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132676) (lf 1117019159478976596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803241) (lf 87970325725196) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 6862999539014284247086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569923) (lf 1022425976460066828) (lf 14698569923) (lf 14698569923)) (node (lf 62129454063665) (lf 14765113358) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 4228079639) (lf 1116988373152940039) (lf 4228079639) (lf 4228079639)) (node (lf 1548349) (lf 7896125296833490157620) (lf 1548349) (lf 1548349)) (node (lf 1117012018962432152) (lf 1022435873004388378) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7986798679) (lf 990876590483390486) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1220741) (lf 3522845) (lf 990895282852429856) (lf 1220741)) (node (lf 12550791339) (lf 1080983766262743130) (lf 12550791339) (lf 12550791339)) (node (lf 5436416069) (lf 963882476215369804) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229092) (lf 1022435876628267088) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1187857) (lf 3440987) (lf 122060556140600) (lf 1187857)) (node (lf 1450129) (lf 1080966172666970140) (lf 1450129) (lf 1450129)) (node (lf 13624729743) (lf 9150611998930776129622) (lf 13624729743) (lf 13624729743)) (node (lf 614443) (lf 127552744914956) (lf 614443) (lf 614443))) (node (node (lf 5972893717) (lf 102263507337244) (lf 5972893717) (lf 5972893717)) (node (lf 16577257623) (lf 9297996778346138517550) (lf 16577257623) (lf 16577257623)) (node (lf 103367511405016791359471638) (lf 1022425976594284558) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958515) (lf 84672327663636) (lf 958515) (lf 958515))) (node (node (lf 2885984291) (lf 1135006071070359604) (lf 2885984291) (lf 2885984291)) (node (lf 4228341807) (lf 9150548929844295155764) (lf 4228341807) (lf 4228341807)) (node (lf 122610245001371) (lf 124809335013408) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905775456473) (lf 103364159832086) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 79791760605869320014184452) (lf 3178801) (lf 118757993938976) (lf 79791760605869320014184452)) (node (lf 12684927117) (lf 1117018059967332359) (lf 12684927117) (lf 12684927117)) (node (lf 8560262142083443769540) (lf 9150566957436944203852) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266394278) (lf 127558584352872) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456909) (lf 3359079) (lf 999906882167013438) (lf 11879456909)) (node (lf 12550824099) (lf 126450682986524) (lf 12550824099) (lf 12550824099)) (node (lf 62127843418129) (lf 9150666044325327929434) (lf 62127843418129) (lf 62127843418129)) (node (lf 9224444023323630321834) (lf 7010456380421731205134) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3959660571) (lf 126452763508764) (lf 3959660571) (lf 3959660571)) (node (lf 16711622837) (lf 8265105211006091182126) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068439) (lf 1022425976996937748) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023603) (lf 8560027921910960783380) (lf 2023603) (lf 2023603))) (node (node (lf 15369412773) (lf 1135009369605242938) (lf 15369412773) (lf 15369412773)) (node (lf 12416589985) (lf 9150666023434607001652) (lf 12416589985) (lf 12416589985)) (node (lf 123710025195735) (lf 15235055652) (lf 123710025195735) (lf 123710025195735)) (node (lf 1711436585663037500) (lf 6936696432321592819738) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 7379454317793767374980) (lf 3506491) (lf 118758262374436) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 1135043454465704056) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 42336231399437) (lf 1135024762163740756) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642281) (lf 990873291277369356) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161207443) (lf 3539315) (lf 14899789894) (lf 14161207443)) (node (lf 101716973740181) (lf 1135026961187029020) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 9298240002412830916708) (lf 123709085556937) (lf 123709085556937)) (node (lf 2072813) (lf 7674638246268285353998) (lf 2072813) (lf 2072813))) (node (node (lf 15944730714125) (lf 837765192095219719) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064487963) (lf 9150611976940543574062) (lf 33539064487963) (lf 33539064487963)) (node (lf 66526426865689) (lf 1022425977131155478) (lf 66526426865689) (lf 66526426865689)) (node (lf 7852564565) (lf 103364025614356) (lf 7852564565) (lf 7852564565))) (node (node (lf 1384489) (lf 1135019265344110668) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 1035930175722389562) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 124809335144496) (lf 123710025179297) (lf 123710025179297)) (node (lf 25636487230) (lf 990895282449776666) (lf 25636487230) (lf 25636487230)))))) (node (node (node (node (node (lf 286727) (lf 3514795) (lf 104463939911706) (lf 286727)) (node (lf 3288670245) (lf 125353251864660) (lf 3288670245) (lf 3288670245)) (node (lf 97926090784102505085681668) (lf 8265105217603160948794) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 1022425979412856888) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9597722763) (lf 3227973) (lf 96768163708966) (lf 9597722763)) (node (lf 131403519221927) (lf 95663149137948) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082829) (lf 1135026961187029076) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608659657) (lf 5903651734897633214476) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 46731190542357) (lf 3449251) (lf 127557308317776) (lf 46731190542357)) (node (lf 101716973625493) (lf 1135030259721961500) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353737) (lf 9298276037806919712880) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584210991) (lf 103363622961166) (lf 7584210991) (lf 7584210991))) (node (node (lf 33537319477261) (lf 1008901982968873006) (lf 33537319477261) (lf 33537319477261)) (node (lf 11584834533905444192282) (lf 9150666020136072118318) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 103972048137830297449857048) (lf 1044959918186889238) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712114357) (lf 8560172037099036901396) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1597579) (lf 3227925) (lf 90170691190816) (lf 1597579)) (node (lf 8560118009301034123428) (lf 1080981567239487574) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503794375) (lf 9298167921729048674362) (lf 15503794375) (lf 15503794375)) (node (lf 107598678076773038304280612) (lf 124809469476926) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9731940491) (lf 3473749) (lf 14765391920) (lf 9731940491)) (node (lf 1369121227842846736) (lf 1035926877187244060) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8707854109071898083468) (lf 8412697199984778100822) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579047833768) (lf 990895281510252556) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 118207768879251) (lf 3473791) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819308695) (lf 9150395804158429397038) (lf 12819308695) (lf 12819308695)) (node (lf 12544308436063486623812) (lf 138003608600588) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132507192074449) (lf 7010438369321756573716) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1288063580436086798) (lf 98964972666932) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 12685107381) (lf 9150503893848021368884) (lf 12685107381) (lf 12685107381)) (node (lf 190221619183642) (lf 1044959918455324698) (lf 190221619183642) (lf 190221619183642)) (node (lf 2023655) (lf 7231844335302459260950) (lf 2023655) (lf 2023655)))) (node (node (node (lf 319495) (lf 3244321) (lf 104464342564896) (lf 319495)) (node (lf 12685025451) (lf 1026943869403299936) (lf 12685025451) (lf 12685025451)) (node (lf 7047159881) (lf 1117004865827668044) (lf 7047159881) (lf 7047159881)) (node (lf 57731273252903) (lf 16846028880) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731789) (lf 3375457) (lf 999903583497863228) (lf 2214731789)) (node (lf 1466419) (lf 981896874993221660) (lf 1466419) (lf 1466419)) (node (lf 16040845455) (lf 9298239994716249522262) (lf 16040845455) (lf 16040845455)) (node (lf 1941707) (lf 999880490666328078) (lf 1941707) (lf 1941707))) (node (node (lf 10805780631) (lf 5637373957) (lf 10805780631) (lf 10805780631)) (node (lf 1107989974287171734) (lf 8412634127599762243630) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610110881991) (lf 15234875406) (lf 122610110881991) (lf 122610110881991)) (node (lf 811059) (lf 7010483405318030360596) (lf 811059) (lf 811059))) (node (node (lf 8338730055520019054755) (lf 963872583764852794) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564847) (lf 9298140896832749518900) (lf 1564847) (lf 1564847)) (node (lf 9224371956382669815962) (lf 15235022880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933528) (lf 107762206408726) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1646727) (lf 3375413) (lf 8560036937906308562980) (lf 1646727)) (node (lf 1062952877965000868) (lf 1117019160351539302) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1679563) (lf 9298185946023162839116) (lf 1679563) (lf 1679563)) (node (lf 66527500755045) (lf 5903597691702104670220) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7674638256168252850316) (lf 3285391) (lf 14899724350) (lf 7674638256168252850316)) (node (lf 31339638579221) (lf 1008923970718318620) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396716473473078722576) (lf 9150612004428334268512) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8389501029) (lf 6493974567954688507918) (lf 8389501029) (lf 8389501029))) (node (node (lf 120409073868947) (lf 131950455947292) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622809) (lf 8412697177994545545262) (lf 16711622809) (lf 16711622809)) (node (lf 9076770979996205891734) (lf 1044959918052671508) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859763) (lf 96766955749396) (lf 1859763) (lf 1859763))) (node (node (lf 10846892702916925472774) (lf 963882479369502796) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 104465954111648) (lf 8043699252721969889338) (lf 104465954111648) (lf 104465954111648)) (node (lf 1843297) (lf 1022425978204897318) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 990879889286758426) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 286739) (lf 3227913) (lf 990906277566218266) (lf 286739)) (node (lf 7046832169) (lf 131950455947348) (lf 7046832169) (lf 7046832169)) (node (lf 125907840344261) (lf 9150548933142830039098) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976714698912) (lf 1044959920468590648) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10403045515) (lf 3227975) (lf 104464745218086) (lf 10403045515)) (node (lf 105015105904783) (lf 1026916379263352860) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724033677) (lf 1117015860944044116) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915977) (lf 999883789067042828) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83418980840614172431630340) (lf 3219847) (lf 127557845188696) (lf 83418980840614172431630340)) (node (lf 134702859460757) (lf 1135032458745249820) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 1022401787203895308) (lf 5839167571) (lf 5839167571)) (node (lf 16175194343) (lf 990899679691046926) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214813719) (lf 1035923580733145134) (lf 2214813719) (lf 2214813719)) (node (lf 105015911276699) (lf 837768492375031860) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762043081) (lf 1130491477735243802) (lf 136903762043081) (lf 136903762043081)) (node (lf 1135043461982748852) (lf 122060555845652) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 7158066364012550996100) (lf 3162391) (lf 96767761055776) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 1135024762163740677) (lf 3959775243) (lf 3959775243)) (node (lf 15503909063) (lf 9298185936127558189114) (lf 15503909063) (lf 15503909063)) (node (lf 130307766132901) (lf 15235317828) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1171471) (lf 3424599) (lf 103366441533496) (lf 1171471)) (node (lf 11879702697) (lf 918836583665713180) (lf 11879702697) (lf 11879702697)) (node (lf 14966988999) (lf 8412724221582542372950) (lf 14966988999) (lf 14966988999)) (node (lf 893003) (lf 999903580276637708) (lf 893003) (lf 893003))) (node (node (lf 1253401) (lf 95666437472284) (lf 1253401) (lf 1253401)) (node (lf 16577405079) (lf 7896044228741662457902) (lf 16577405079) (lf 16577405079)) (node (lf 12544308436063486509076) (lf 1130485979371716622) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1085498367919587504) (lf 6493947549655459119124) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6509830161) (lf 1026919677798285319) (lf 6509830161) (lf 6509830161)) (node (lf 16980091067) (lf 1008905279020630068) (lf 16980091067) (lf 16980091067)) (node (lf 122610379350227) (lf 1022407286104293408) (lf 122610379350227) (lf 122610379350227)) (node (lf 66528305946681) (lf 87970996813846) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1368199) (lf 3227941) (lf 999906880153747488) (lf 1368199)) (node (lf 12684976269) (lf 1135030260460388448) (lf 12684976269) (lf 12684976269)) (node (lf 15638012103) (lf 8412679180088710447180) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777095) (lf 14496325720) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5436088337) (lf 3514795) (lf 108864268189756) (lf 5436088337)) (node (lf 1482931) (lf 1080976068271767580) (lf 1482931) (lf 1482931)) (node (lf 1071978771065159822) (lf 9150593986731289870426) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1958091) (lf 7010438366023221690382) (lf 1958091) (lf 1958091))) (node (node (lf 12416393365) (lf 117653515763719) (lf 12416393365) (lf 12416393365)) (node (lf 66524279119897) (lf 963865983540953134) (lf 66524279119897) (lf 66524279119897)) (node (lf 119311441649815) (lf 1022405086275698708) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056437) (lf 990879888884105236) (lf 2056437) (lf 2056437))) (node (node (lf 10773348921001831055364) (lf 1035930177802911802) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12819341473) (lf 9298167918430513791028) (lf 12819341473) (lf 12819341473)) (node (lf 139103322218701) (lf 1022418281489170468) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121531562716496056) (lf 118757322850326) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1646725) (lf 3227961) (lf 101166076067876) (lf 1646725)) (node (lf 1062952877964951692) (lf 1135033558995271782) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1663171) (lf 9298276018015710412876) (lf 1663171) (lf 1663171)) (node (lf 66527500754985) (lf 78074720927756) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5570256915) (lf 3457393) (lf 122060556238916) (lf 5570256915)) (node (lf 31339638464533) (lf 1117010363385823260) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948557) (lf 9298194964217533874272) (lf 16174948557) (lf 16174948557)) (node (lf 16980517101) (lf 990879888481452046) (lf 16980517101) (lf 16980517101))) (node (node (lf 119859250946194) (lf 138546786828293) (lf 119859250946194) (lf 119859250946194)) (node (lf 136901614280873) (lf 8412724199592309817390) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332287348821) (lf 1022401787874983958) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389599349) (lf 990893083023835156) (lf 8389599349) (lf 8389599349))) (node (node (lf 11745435815) (lf 1008918475777507404) (lf 11745435815) (lf 11745435815)) (node (lf 5033730115) (lf 8855355991966666555450) (lf 5033730115) (lf 5033730115)) (node (lf 193520556703776) (lf 15235072038) (lf 193520556703776) (lf 193520556703776)) (node (lf 1139548161054703804) (lf 6936768489915630878746) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 118757591285786) (lf 1204357)) (node (lf 12416524455) (lf 138547391594580) (lf 12416524455) (lf 12416524455)) (node (lf 1026932878448541828) (lf 8486484160886587736122) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 843875) (lf 972880880249536572) (lf 843875) (lf 843875))) (node (node (lf 13624369291) (lf 3490125) (lf 103365904662576) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 1135002771930857500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 1117018059967332436) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789388457) (lf 7674566187574735667212) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 810731505810817156) (lf 3441021) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 1117024657037197340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698602707) (lf 1022418279878557708) (lf 14698602707) (lf 14698602707)) (node (lf 16040911023) (lf 114358739402766) (lf 16040911023) (lf 16040911023))) (node (node (lf 4228128791) (lf 1080959575597105159) (lf 4228128791) (lf 4228128791)) (node (lf 9224227824150619963546) (lf 8855274923874838855732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117015867454570696) (lf 1022420479841370138) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147479) (lf 5903651740395191353366) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 303109) (lf 3326231) (lf 8560118000500578123808) (lf 303109)) (node (lf 1532075) (lf 1008926172358901850) (lf 1532075) (lf 1532075)) (node (lf 5436416071) (lf 9150666026733141884986) (lf 5436416071) (lf 5436416071)) (node (lf 134706081079461) (lf 124809469542470) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 9731956875) (lf 3277145) (lf 108863999754296) (lf 9731956875)) (node (lf 132503030849681) (lf 1008908577555300380) (lf 132503030849681) (lf 132503030849681)) (node (lf 14966988943) (lf 9298167937122211463254) (lf 14966988943) (lf 14966988943)) (node (lf 909355) (lf 122060555780108) (lf 909355) (lf 909355))) (node (node (lf 5972893719) (lf 98959536390151) (lf 5972893719) (lf 5972893719)) (node (lf 12819161239) (lf 8486340039101441851438) (lf 12819161239) (lf 12819161239)) (node (lf 48934106488855) (lf 1130491476929937422) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085497268139327664) (lf 7674539170375017906196) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 15100813457) (lf 1116991672560844852) (lf 15100813457) (lf 15100813457)) (node (lf 16980091061) (lf 1135006070466052148) (lf 16980091061) (lf 16980091061)) (node (lf 121510733373595) (lf 1022425977802244128) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872496543863466033208) (lf 91269531746326) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 598033) (lf 3309863) (lf 7969930276531855818784) (lf 598033)) (node (lf 12685025421) (lf 1080989262411497479) (lf 12685025421) (lf 12685025421)) (node (lf 14564335817) (lf 9298122895628379537484) (lf 14564335817) (lf 14564335817)) (node (lf 131407143297191) (lf 127558584336488) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456911) (lf 3457381) (lf 14765490236) (lf 11879456911)) (node (lf 1532083) (lf 119852807913500) (lf 1532083) (lf 1532083)) (node (lf 53331750395977) (lf 9298185953719744233562) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056395) (lf 999881590177972238) (lf 2056395) (lf 2056395))) (node (node (lf 14564139161) (lf 125351036682245) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289616048152) (lf 1080959575597416494) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 118211661586583) (lf 1022418280415428628) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 7010501419716539875348) (lf 2056439) (lf 2056439))) (node (node (lf 125906229436579) (lf 1080966172666970119) (lf 125906229436579) (lf 125906229436579)) (node (lf 12685090993) (lf 8855473082258443518004) (lf 12685090993) (lf 12685090993)) (node (lf 1135030266232520908) (lf 1022435873675477028) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056379) (lf 127553416003606) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384601) (lf 3391803) (lf 990896382632509476) (lf 1384601)) (node (lf 34637904994319) (lf 1135039055815114759) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698504331) (lf 1035945568885194836) (lf 14698504331) (lf 14698504331)) (node (lf 66527500738633) (lf 6789068428839538032652) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161191059) (lf 3424627) (lf 127556503011396) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 1035947767908483100) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16175079633) (lf 8855473108646722584676) (lf 16175079633) (lf 16175079633)) (node (lf 15906676941) (lf 7305658328797149446158) (lf 15906676941) (lf 15906676941))) (node (node (lf 18143888236565) (lf 810743599364210734) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 9298167915131978907694) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 1022407285433204758) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389566565) (lf 990895282047123476) (lf 8389566565) (lf 8389566565))) (node (node (lf 15503515811) (lf 1080976069815566412) (lf 15503515811) (lf 15503515811)) (node (lf 13624729795) (lf 981886979388637242) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 1022425978875985968) (lf 123710025212113) (lf 123710025212113)) (node (lf 25636552814) (lf 999900282681229338) (lf 25636552814) (lf 25636552814))))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 14899429402) (lf 1335431)) (node (lf 15637749925) (lf 1008923973335646294) (lf 15637749925) (lf 15637749925)) (node (lf 12027736542807803314182) (lf 8412724206189379584058) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859747) (lf 15235252284) (lf 1859747) (lf 1859747))) (node (node (lf 9887580933094851559428) (lf 3342675) (lf 108863462883376) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 963869282075574300) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 1135033558256894036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052579048063176) (lf 7674638245168773726220) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5838675991) (lf 3359103) (lf 5838675991) (lf 5838675991)) (node (lf 12819308723) (lf 810743596075876398) (lf 12819308723) (lf 12819308723)) (node (lf 14698569875) (lf 1022431474018287628) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510992464) (lf 14899331086) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 4228079631) (lf 1135002772535476270) (lf 4228079631) (lf 4228079631)) (node (lf 33539064504349) (lf 8043699249423435006004) (lf 33539064504349) (lf 33539064504349)) (node (lf 9150593986187843141784) (lf 124809334964250) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130791) (lf 999883789738131478) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1351813) (lf 3408159) (lf 999902482107170848) (lf 1351813)) (node (lf 11745452171) (lf 1080983766396960858) (lf 11745452171) (lf 11745452171)) (node (lf 5973286981) (lf 1008918473160163404) (lf 5973286981) (lf 5973286981)) (node (lf 8707908163813707907236) (lf 124809335406672) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1140973581) (lf 3473755) (lf 14765457464) (lf 1140973581)) (node (lf 1974449) (lf 1116994970222805020) (lf 1974449) (lf 1974449)) (node (lf 14966939791) (lf 9298185951520720978006) (lf 14966939791) (lf 14966939791)) (node (lf 13355938164704931299370) (lf 5903624714399380570126) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 3825475609) (lf 102258473926663) (lf 3825475609) (lf 3825475609)) (node (lf 855785096216887446) (lf 918829987132964910) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12618104419557713690646) (lf 1022431474152505358) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 974947) (lf 6051252713483388846100) (lf 974947) (lf 974947))) (node (node (lf 11208532131) (lf 918836583665713157) (lf 11208532131) (lf 11208532131)) (node (lf 516155) (lf 9298122882434240004148) (lf 516155) (lf 516155)) (node (lf 9224371956933029675210) (lf 138003474546720) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238745) (lf 990896381692985366) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1106053) (lf 3211569) (lf 122060555943968) (lf 1106053)) (node (lf 15906349221) (lf 1135032459349426276) (lf 15906349221) (lf 15906349221)) (node (lf 1663051) (lf 8855446073854818779212) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 1859806) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14026940557) (lf 3424615) (lf 114361960628286) (lf 14026940557)) (node (lf 12550824083) (lf 131948912214044) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192777) (lf 9298239996915272777818) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941613) (lf 7231817309306648477710) (lf 1941613) (lf 1941613))) (node (node (lf 6107144219) (lf 126452897726492) (lf 6107144219) (lf 6107144219)) (node (lf 1515689) (lf 8855401021365870575662) (lf 1515689) (lf 1515689)) (node (lf 135804116066455) (lf 1022431474555158548) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056419) (lf 90169885884436) (lf 2056419) (lf 2056419))) (node (node (lf 8412526037914533249156) (lf 112155823800325) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 855787295642878112) (lf 9298239976024551850036) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 15101321435) (lf 1022413883576811558) (lf 15101321435) (lf 15101321435)) (node (lf 208915598835772) (lf 7010483408616565243930) (lf 208915598835772) (lf 208915598835772)))) (node (node (node (lf 1138699) (lf 3522875) (lf 14765293604) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 1135043453861691399) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535388872717) (lf 1008926169741606996) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487591464) (lf 999880490532110348) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12013756563) (lf 3252619) (lf 127556637229126) (lf 12013756563)) (node (lf 99517816152213) (lf 1026943867054456860) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579145) (lf 9298276031209849946212) (lf 132505178579145) (lf 132505178579145)) (node (lf 1941709) (lf 990888684574605326) (lf 1941709) (lf 1941709))) (node (node (lf 33537051025429) (lf 918829990421299246) (lf 33537051025429) (lf 33537051025429)) (node (lf 11584834534455804051498) (lf 9298185929530488422446) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526963769417) (lf 1022431474689376278) (lf 66526963769417) (lf 66526963769417)) (node (lf 7852564533) (lf 990896381558767636) (lf 7852564533) (lf 7852564533))) (node (node (lf 2751782949) (lf 117656804573268) (lf 2751782949) (lf 2751782949)) (node (lf 55531042021443) (lf 1080966172667183162) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025113761) (lf 1044959919931719728) (lf 123710025113761) (lf 123710025113761)) (node (lf 210014640652350) (lf 999902481704517658) (lf 210014640652350) (lf 210014640652350)))))) (node (node (node (node (node (lf 155659) (lf 3383707) (lf 999906879751094298) (lf 155659)) (node (lf 3825541157) (lf 126452763508820) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 8412679170193105797178) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 1022431476971077688) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10403029131) (lf 3342661) (lf 101166210285606) (lf 10403029131)) (node (lf 105015240155279) (lf 963865983540641820) (lf 105015240155279) (lf 105015240155279)) (node (lf 121509793849541) (lf 1026943867054456916) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803303) (lf 6789095450437302304780) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 46732801187861) (lf 3473785) (lf 122060556402776) (lf 46732801187861)) (node (lf 134702591025301) (lf 1035953265466703900) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353681) (lf 1022395190134030348) (lf 132506252353681) (lf 132506252353681)) (node (lf 909415) (lf 990896381156114446) (lf 909415) (lf 909415))) (node (node (lf 33537050976269) (lf 1008901983103090734) (lf 33537050976269) (lf 33537050976269)) (node (lf 105016045559963) (lf 9298239972726016966702) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709622509769) (lf 15234940950) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549861) (lf 107762072190996) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1335443) (lf 3277077) (lf 91270202834976) (lf 1335443)) (node (lf 1400875) (lf 1080981567373705302) (lf 1400875) (lf 1400875)) (node (lf 14430036163) (lf 8486529196882861523002) (lf 14430036163) (lf 14430036163)) (node (lf 107598678058756990325784612) (lf 138003609010238) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 13758472331) (lf 3490133) (lf 14899609648) (lf 13758472331)) (node (lf 1369155862660448272) (lf 1080962874132037660) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14027415751) (lf 8855419057754612645974) (lf 14027415751) (lf 14027415751)) (node (lf 9150666052578913616040) (lf 999902480764993548) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14429659287) (lf 3506559) (lf 14429659287) (lf 14429659287)) (node (lf 16577454265) (lf 9297969756748374245422) (lf 16577454265) (lf 16577454265)) (node (lf 12544182333624451366932) (lf 1044959917515800588) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132507057856721) (lf 999881590580625428) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1318945) (lf 98961684070407) (lf 1318945) (lf 1318945)) (node (lf 1548475) (lf 9298077846437966217268) (lf 1548475) (lf 1548475)) (node (lf 190221619118106) (lf 10335576090) (lf 190221619118106) (lf 190221619118106)) (node (lf 2023639) (lf 7305631311597431685142) (lf 2023639) (lf 2023639)))) (node (node (node (lf 581639) (lf 3277089) (lf 7674728328156437577760) (lf 581639)) (node (lf 11879669901) (lf 1035951068658057312) (lf 11879669901) (lf 11879669901)) (node (lf 13490512069) (lf 1135019264605585484) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 124809335472216) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473613) (lf 3408225) (lf 104466221613116) (lf 3288473613)) (node (lf 3959857203) (lf 1008918473160097820) (lf 3959857203) (lf 3959857203)) (node (lf 1071978771065159878) (lf 9298276023513268551766) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1941675) (lf 81373390077966) (lf 1941675) (lf 1941675))) (node (node (lf 12416393367) (lf 5637373959) (lf 12416393367) (lf 12416393367)) (node (lf 1107989973884518550) (lf 8855355985369596788782) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804653084887) (lf 16845488142) (lf 135804653084887) (lf 135804653084887)) (node (lf 679987) (lf 7231844334202947633172) (lf 679987) (lf 679987))) (node (node (lf 1351717) (lf 1008908580038639674) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 8412724202890844700724) (lf 12819325103) (lf 12819325103)) (node (lf 123709890977997) (lf 16845635616) (lf 123709890977997) (lf 123709890977997)) (node (lf 1121531563521933496) (lf 990906277297782806) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1187973) (lf 3424565) (lf 91270471270436) (lf 1187973)) (node (lf 1062946280492531852) (lf 1135033558256893957) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 13758980291) (lf 9298194953222417596492) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642343) (lf 6493893502061884063756) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1204243) (lf 3375473) (lf 127556100358206) (lf 1204243)) (node (lf 29140480991253) (lf 1026938369496236060) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553901350691461164236816) (lf 9298185957018279116896) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7315693645) (lf 7010483402019495477262) (lf 7315693645) (lf 7315693645))) (node (node (lf 120409073868939) (lf 136348368306204) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416622761) (lf 8855419035764380090414) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 9932922900) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1728691) (lf 6936804515414115024916) (lf 1728691) (lf 1728691))) (node (node (lf 10847144904496058220550) (lf 963882479503720524) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 103366442483872) (lf 8265060181606887161914) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332287299617) (lf 1022431475763118118) (lf 53332287299617) (lf 53332287299617)) (node (lf 139104664395965) (lf 999887088541499418) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 548883) (lf 3260681) (lf 999913476820959258) (lf 548883)) (node (lf 7046897705) (lf 136348368306260) (lf 7046897705) (lf 7046897705)) (node (lf 918844288368394372) (lf 9298122885732774887482) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976446263456) (lf 15235219512) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11476787339) (lf 3293511) (lf 14765309990) (lf 11476787339)) (node (lf 105015105872015) (lf 1035923578652311580) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960662733) (lf 1135030259721961556) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835915945) (lf 84671790792716) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83418980840616371656237060) (lf 3375485) (lf 1818844) (lf 83418980840616371656237060)) (node (lf 134702322458773) (lf 1080990361923141660) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107603027) (lf 1022405085738827788) (lf 6107603027) (lf 6107603027)) (node (lf 1974511) (lf 107761669537806) (lf 1974511) (lf 1974511))) (node (node (lf 2214813711) (lf 1035923580867362862) (lf 2214813711) (lf 2214813711)) (node (lf 105015911211163) (lf 8043618184630142189620) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762043033) (lf 1022407285701640218) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023543) (lf 14765162516) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1089541) (lf 3211543) (lf 6936804522011184791584) (lf 1089541)) (node (lf 10994520702000933650442) (lf 1135024762768031830) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8486466154191170060422) (lf 8855473085556978401338) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705812644037) (lf 1022431477910601798) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 3154255887) (lf 3178841) (lf 990896383974686776) (lf 3154255887)) (node (lf 132503030849705) (lf 102260219002908) (lf 132503030849705) (lf 132503030849705)) (node (lf 16040730823) (lf 8486511197877514797142) (lf 16040730823) (lf 16040730823)) (node (lf 892971) (lf 104463000387596) (lf 892971) (lf 892971))) (node (node (lf 1677910037) (lf 95666571690012) (lf 1677910037) (lf 1677910037)) (node (lf 12819259559) (lf 8043618181331607306286) (lf 12819259559) (lf 12819259559)) (node (lf 1761367) (lf 1022401787338113038) (lf 1761367) (lf 1761367)) (node (lf 8892402629997261095088) (lf 6789095454835348815892) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 53328528777241) (lf 1080962874132037637) (lf 53328528777241) (lf 53328528777241)) (node (lf 1548469) (lf 1026919677798547508) (lf 1548469) (lf 1548469)) (node (lf 122610379350219) (lf 1022408385615937568) (lf 122610379350219) (lf 122610379350219)) (node (lf 66527500640313) (lf 90170020102166) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1630343) (lf 3260709) (lf 107762877497376) (lf 1630343)) (node (lf 12685025445) (lf 1035953267547095140) (lf 12685025445) (lf 12685025445)) (node (lf 14027399365) (lf 8486466156383682871372) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777063) (lf 15235481688) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436219409) (lf 3375461) (lf 114361826410556) (lf 5436219409)) (node (lf 12550840499) (lf 1117004865827602460) (lf 12550840499) (lf 12550840499)) (node (lf 1071978771065127054) (lf 9298167939321234718810) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1958059) (lf 7231799294908138962958) (lf 1958059) (lf 1958059))) (node (node (lf 14563877013) (lf 117656804573212) (lf 14563877013) (lf 14563877013)) (node (lf 1405154423310975000) (lf 981880382318870574) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 135804250415255) (lf 1022407285298987028) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007267) (lf 999887088138846228) (lf 2007267) (lf 2007267))) (node (node (lf 10773348927599102173188) (lf 1035930177937129530) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12819308721) (lf 8486529193584326639668) (lf 12819308721) (lf 12819308721)) (node (lf 1135030266232520908) (lf 1022420480512458788) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1121530463204868280) (lf 122060555862038) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1253521) (lf 3277113) (lf 7010609514903689986084) (lf 1253521)) (node (lf 1433647) (lf 1117024658043895920) (lf 1433647) (lf 1433647)) (node (lf 1794251) (lf 981902372551442516) (lf 1794251) (lf 1794251)) (node (lf 66528037642341) (lf 5682263784414951669772) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 3482023) (lf 1044956072983199812) (lf 10134659219)) (node (lf 33538661720085) (lf 1135024762163740700) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432081) (lf 9150666047623862812768) (lf 14027432081) (lf 14027432081)) (node (lf 16175177933) (lf 999887087736193038) (lf 16175177933) (lf 16175177933))) (node (node (lf 119859250946186) (lf 138547391594524) (lf 119859250946186) (lf 119859250946186)) (node (lf 136901614280857) (lf 8486511175887282241582) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426882133) (lf 1130488178931875862) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131109) (lf 101165002326036) (lf 8121131109) (lf 8121131109))) (node (node (lf 15503532199) (lf 1035940073407561804) (lf 15503532199) (lf 15503532199)) (node (lf 5570617411) (lf 9150503897146556252218) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401054597152) (lf 16845684774) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1139548161054572732) (lf 999895884634652698) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 122060555894810) (lf 1335429)) (node (lf 15637749927) (lf 138546787287047) (lf 15637749927) (lf 15637749927)) (node (lf 1026932878649892996) (lf 8855419042361449857082) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876195) (lf 124809335242812) (lf 1876195) (lf 1876195))) (node (node (lf 7453250302387237781643) (lf 3211601) (lf 990896383437815856) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 837768490630152220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793800333) (lf 1135032458745249876) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899561) (lf 990879888347234316) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 98966046916740) (lf 3473789) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002839869819446395028) (lf 1135039055815114780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134467) (lf 1022420478901846028) (lf 14430134467) (lf 14430134467)) (node (lf 1958063) (lf 118756785979406) (lf 1958063) (lf 1958063))) (node (node (lf 4228128783) (lf 1080959577141149742) (lf 4228128783) (lf 4228128783)) (node (lf 9224218816401005428890) (lf 9150422829054728552500) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008925627905540248) (lf 1130507970409906202) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 974951) (lf 7010456384819777716246) (lf 974951) (lf 974951)))) (node (node (node (lf 565253) (lf 3375389) (lf 101165807632416) (lf 565253)) (node (lf 1400971) (lf 1035947769988956250) (lf 1400971) (lf 1400971)) (node (lf 5973286983) (lf 9298239979323086733370) (lf 5973286983) (lf 5973286983)) (node (lf 134705543946405) (lf 1044959921408114758) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 11745239183) (lf 3359067) (lf 114361557975096) (lf 11745239183)) (node (lf 1450153) (lf 1026922976333217820) (lf 1450153) (lf 1450153)) (node (lf 16040730767) (lf 8486529212276024311894) (lf 16040730767) (lf 16040730767)) (node (lf 811083) (lf 14765096972) (lf 811083) (lf 811083))) (node (node (lf 2214797333) (lf 98965106622492) (lf 2214797333) (lf 2214797333)) (node (lf 16577454247) (lf 8855274920576303972398) (lf 16577454247) (lf 16577454247)) (node (lf 12618104419557713788998) (lf 1022408384407977998) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 974965) (lf 990876590349172756) (lf 974965) (lf 974965))) (node (node (lf 123156108083344) (lf 1116991671687872519) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564735) (lf 8265105214304626065460) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 1022431475360464928) (lf 122610245066955) (lf 122610245066955)) (node (lf 113643491687329514818043960) (lf 96767089967126) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 335897) (lf 3162411) (lf 114359947362336) (lf 335897)) (node (lf 15906349233) (lf 1080989263955099748) (lf 15906349233) (lf 15906349233)) (node (lf 15638077641) (lf 8412697194487219961932) (lf 15638077641) (lf 15638077641)) (node (lf 135805189808295) (lf 1859804) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940559) (lf 3506533) (lf 14899707964) (lf 14026940559)) (node (lf 1466531) (lf 123151745450012) (lf 1466531) (lf 1466531)) (node (lf 62128917192781) (lf 8855473103149164445786) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056363) (lf 82472901722126) (lf 2056363) (lf 2056363))) (node (node (lf 7969822190145161576596) (lf 125353251864604) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515701) (lf 1116988373153251374) (lf 1515701) (lf 1515701)) (node (lf 135804653068487) (lf 1022420479438716948) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023651) (lf 7231862348601457147924) (lf 2023651) (lf 2023651))) (node (node (lf 12148088997) (lf 1080966174210916410) (lf 12148088997) (lf 12148088997)) (node (lf 12685090977) (lf 9150620987438333214772) (lf 12685090977) (lf 12685090977)) (node (lf 138553297944780) (lf 124809335046180) (lf 138553297944780) (lf 138553297944780)) (node (lf 2072701) (lf 6493974574551758274586) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1646745) (lf 3440955) (lf 104464611000356) (lf 1646745)) (node (lf 34637770711055) (lf 1135039056553410672) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 1080981565829988436) (lf 1679437) (lf 1679437)) (node (lf 66527500738601) (lf 6936642381429482881036) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403111059) (lf 3473779) (lf 114362497499206) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 1080983764853276700) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101206673) (lf 9150621013826612281444) (lf 15101206673) (lf 15101206673)) (node (lf 1941733) (lf 990883187016384526) (lf 1941733) (lf 1941733))) (node (node (lf 18143888236557) (lf 837765192095219717) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638710399003) (lf 8486529190285791756334) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287332377) (lf 1022408384944848918) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389566549) (lf 999902481301864468) (lf 8389566549) (lf 8389566549))) (node (node (lf 15503581351) (lf 1117004866700378188) (lf 15503581351) (lf 15503581351)) (node (lf 14161600707) (lf 1008908577555513402) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 1022431476434206768) (lf 123710025212065) (lf 123710025212065)) (node (lf 210014640652350) (lf 101165404979226) (lf 210014640652350) (lf 210014640652350))))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 127553684439066) (lf 1597575)) (node (lf 12416589993) (lf 1026938371845161046) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821732469624815622) (lf 8486511182484352008250) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 16845865020) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3375445) (lf 114361021104176) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 981883680853491740) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 1117024657037197396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579048063144) (lf 96766418878476) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5838659603) (lf 3383707) (lf 5838659603) (lf 5838659603)) (node (lf 12416606375) (lf 8043591159733843034158) (lf 12416606375) (lf 12416606375)) (node (lf 48933972369477) (lf 1022435872064864268) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510992432) (lf 127552879132686) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 4228046863) (lf 1135002771930857479) (lf 4228046863) (lf 4228046863)) (node (lf 68723570860085) (lf 8265060178308352278580) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117015867454455960) (lf 138003474497562) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712130775) (lf 84672461881366) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1613957) (lf 3490079) (lf 103364830920736) (lf 1613957)) (node (lf 12550758563) (lf 1135026961791287386) (lf 12550758563) (lf 12550758563)) (node (lf 7047028805) (lf 1026932871938080844) (lf 7047028805) (lf 7047028805)) (node (lf 9003056068993060733092) (lf 124809469624400) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 2214731791) (lf 3490139) (lf 14899675192) (lf 2214731791)) (node (lf 16174686353) (lf 1135009369000722460) (lf 16174686353) (lf 16174686353)) (node (lf 16040845511) (lf 8855473100950141190230) (lf 16040845511) (lf 16040845511)) (node (lf 1958125) (lf 6051198666989325418510) (lf 1958125) (lf 1958125))) (node (node (lf 5972959257) (lf 102263641554972) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974287270054) (lf 7896125293534955274286) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12618104419007622332438) (lf 1022435872199081998) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974931) (lf 6493974571253223391252) (lf 974931) (lf 974931))) (node (node (lf 11476967587) (lf 918836587491065914) (lf 11476967587) (lf 11476967587)) (node (lf 516143) (lf 8265123228703135580212) (lf 516143) (lf 516143)) (node (lf 9224371956933029675162) (lf 124809469231136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 999903580947726358) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1187975) (lf 3244337) (lf 14765260832) (lf 1187975)) (node (lf 15906152589) (lf 1135032459483644004) (lf 15906152589) (lf 15906152589)) (node (lf 5167996995) (lf 9150593979034708475980) (lf 5167996995) (lf 5167996995)) (node (lf 9076870067985174806694) (lf 2056414) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879587985) (lf 3457383) (lf 118760007204926) (lf 11879587985)) (node (lf 1482805) (lf 136347495596060) (lf 1482805) (lf 1482805)) (node (lf 62128917192721) (lf 9298276025712291807322) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194661) (lf 990876589946519566) (lf 7584194661) (lf 7584194661))) (node (node (lf 50031738724379) (lf 131948911755269) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515673) (lf 9150548926545760272430) (lf 1515673) (lf 1515673)) (node (lf 9076798002144061571270) (lf 1022435872601735188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056403) (lf 91269397528596) (lf 2056403) (lf 2056403))) (node (node (lf 1368103) (lf 112159112200268) (lf 1368103) (lf 1368103)) (node (lf 104466222612656) (lf 9298276004821570879540) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101321431) (lf 1022418281623388198) (lf 15101321431) (lf 15101321431)) (node (lf 208915598770236) (lf 7231844337501482516506) (lf 208915598770236) (lf 208915598770236)))) (node (node (node (lf 1006739467) (lf 3350935) (lf 14899511332) (lf 1006739467)) (node (lf 97318524510351) (lf 810743593928343580) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124497688531386436) (lf 1026940568519524436) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 108807751488355205353373736) (lf 81373255860236) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14161240211) (lf 3375481) (lf 14765654096) (lf 14161240211)) (node (lf 103916265447589) (lf 1035951066443415580) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353741) (lf 9150666050922397696102) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 96766553096206) (lf 1957999) (lf 1957999))) (node (node (lf 33537051025421) (lf 95666437783598) (lf 33537051025421) (lf 33537051025421)) (node (lf 11584834534455804051482) (lf 8855473078959908634670) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 103971162662587912732344344) (lf 1022435872735952918) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852433461) (lf 999903580813508628) (lf 7852433461) (lf 7852433461))) (node (node (lf 3288670247) (lf 123151745449989) (lf 3288670247) (lf 3288670247)) (node (lf 46734412161093) (lf 1116994970223018042) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961617) (lf 15235153968) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162371) (lf 103364428267546) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p40504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47728e0c23b0db5201e4659231116e1fd44038737238148ce48f88b6a463169c2d286b323e946fe40188b9237e1692917c07300ee06da916c79917ae2c945dd922b885a1a7a913d229074e489a914c3c121c9489e1db9226a44b1c3c8cb48cb923a24844038803121e22e49124805900a232a913d141077e2c928a0c7d5228146c602d91b106a948962d385a50d5a1ce43ec45998ada14e21c9c7d5072516562ca80770b31159e374921e8ac3159c3ac8560a4471c3c36d522188e211b4016521f8fb248768e7921b8f2e1c1c3fb464b8c2a192a90cc6190e2610b43d1865ea42f11948f052158fba484e3bb8bb28fc71ba43bb87e2a423085c108863aa41f186430e81f8a41b1bc48cd8265055607e245fc805117d482e48988b8a41311d49025207812a0594902c4730059335e3ea82d519ad480e2358467005948063fa9163a2c622e28ffc02902d547f61d691fb8df609928fcc6630c9147de46e8922a3eb1cfc3fa51f38c36187401651f187820e563ea8394a3df1e643fa489391de224a8f6c5cd0df21fc28f4c3c1046a47a28f5c799177547a61d39142a3cf1c7c8f2c911122623a28f1d11b11cd478637e9196a3bf11848eec921100622e448e8807121e1f6439c85a2a3b71c0c3fb51d987862c928ebc90f23ab201c48e87f4a3a741147c081811d5d47464358354a39f46ec48e48dd920a23728e6c3b322f546d63fe91b504f1472e35e88bd11de238a8e4c6cf0d96335a8e3c2bd04c9471637087d8a3870efc3fe51c1921e1f628dfc50f176546f645b91bb923e243a8dcc8ef10b146de11483bb04fa1ff48dac85911de24928d9c35300b646c6437880f91ca203a8d7c2d90ed203ec1a04285809a193c14281f8863700f410881bd03b90c461888753063546b628a85bea35703d40798768a3530b3c1c851a78f4e04aa8d2c2cd0681468e01d878502311a7e3d2869ea3431d6c3b3855ea33f15042a387688cab186432a86daa33b0134118823303f1466e109821104c9466625c9199085e12b41f8849aa333111c224849aa32f1f5411a86daa32b1c4c8c9c4650db504460788110a323082c1a7518f82d205ac1c7918d8b761b6a8c5c0f1029a04422abc2310dfa11a436d45518aae15443b45189809e113403d5187a0c61c6c82b5185879e40b28c1c0ab0dfa0992425c38702d1000e486884a8003002c001800100b6106c40488899216222227dc4fb00f546068bf85a706fe22dc39d87e1900e243c3f0517f90e621ec4038805121e22fc2d285a70e721ab43f0517d846a09ac1328397010e036c055517b8fa21bcc3c387eca2f30dc41b9807aa2ef115c03d51758eee1e6428691750fc2243c403887311e20df435c8748a2eb1aac357874906fa45ce47a890510ed45c60778116a2631f4c2ee9130a2df01bc2cb516d8a1a15b429b516b8e2e13428b4c91f10e5459e89185e8a2cb247c46251639006248288ad1150b8945863ea8235072b0e9c1ca515f87761c2c11487fb227e0e028aec6f90ba1456e2b685e8a2b3185c31c51578f4e1da28aac7d308d2170a890c7d32241454e3e886f908d21fcc3a885c2a2a3058c1c2514f85aa1da2891d11b1189335e1e08390907b448c67f883d19ae34043c091358fa244d28a5c7d10fdd44d637d87ec99af335c61783bd226a452a89ec7d30a2a1784898c46f0b7933d63e985150bc211bc2e24cd799ae453467a890f100e24743fd870b227933d68a78cf50fba1ddc64c4cf5a2a645443ba8cf50dee44c28a9c7d5046a0e5a8a8c7d90dba1b948988cf4a29f0b3c5ea87790fba0e8c587514d846a450e3ea913785aa0e4266bc7d5228520f61cd883d076e0efc1de8b7f185e0b5411d83a9074a1f541cc8d01161e2f540ac81a9229e24644028839226d20f61cd883d0fa21f4c3ea8d0119ae30bc0b1913a907b20f4617914d100e243c1d48d01229f0e6c3ee877907562f528a6c91d116e20f461787f90ff60b5439f87990d661c2c65f8b7f04760f1c1cc81590b56335c2f090e4907b0e6c41e8d012297451c58751498ff21fec39b86a90fb5451e0ad913ba276201c48787dd0e6e1cec3fc914586fe44fe4908875922621d289dc873123a44e61bf87410ff120f689d887310ea21ec4038803100a231441e8921117e1fe43fd873f0f1e1e643598cbf161e056c0d485ab0342335c08d85150bc2158c2b585eaa25f0b1c1be5123a25e34043e89139185e44fc8919143876e0efc5bf914185aa08ec1c851238f22448a89fd12f0752340289ec3c716fd44ee89d839b06fe0b1c1da8bd4a277056c58751398f220ef4891c7f9123a201c4629122a25f1e44897890f1232201c402891d10721fd43fc870b076e0ef45bf8c2f04760b543ea839107320e6c1d2815917aa2c3c0d491378312041c64c512f8eda1f643ee86dd0dca33d48978c2f226b0e84587513388a61a92897c39b0faa08d4898912f072d44c611a913107360e3458783a317aa1e2c0ed8265079e0c4a898c7d507360e44897c2cf161e0e8c5ea512d916e22e44038803121e2484895c7d922531aa43fa512782c608a42d291258e8e0e12891cc99161e15d40d485ea87270b541c9512188de14542e2511f8a1e168a88ec3f1088e1e0c209511b923e247288cc5c30ece0e5a88bc5c3222b146c28e802c8d3f186438a81f70cbd1a7634e80790d3d) (q (ReplayFast.packedGroup 6 0x192297dc23b078e0a6297cc049009a0a5a96ac61903ee4b5297bc7830d221f1292cc79f0e1e186434392588ffb013c2b047098e121e5c3fe52f58c3a1b4c0ee8266a5e70afc90a52f19e1609cc846436586ca049c1a14fdf824e3f7a947cf6f02ea3fda3e7c02508e24a3a3e6c7cd0e961f3a977d29d0c214bb6225845107f14a762c8929ca5d705d40c08e8aa5d305240a387c8a5cf163c2b252e58e1e11942664fdf8b1e15821b1c7a125160d1c19f925f024e0d8c03d4fa58f421a6c1b187c6803b018c00e81dc9dd33ba47d281991fbd4b267f28fa903323bb2963c019003605aa953c70f09da1cc290ac70f09f21cc24c2c87d11024b1a02ed11b119d005e95892a1254e005c01f863925c601744ba89ab13421b943ba885984520eec964405da54e4b8c42c8017007e18e44c2898913960eec02e49858dca1de401c803d00d64b9415e82670f420d8496686cf233a0f94398833f034e134c3a987c90ad618144c287db0be2244690a8910a5cb0efc3728779007200f438582bd04ce089c8dd82bd259a1de400b92e490b34a9c9718858a5cb487c4e652e3807200f41cd92dd857a09b2964c70b2375487609c91b290b30edc00b803f0c7221644ba89ab13421b943ba82291266056c4adc7e1070121661db805d8ef2005c01f8639007200f415e8267259a089c369805d131225e437292c880bb1e8401f863900ba21644e5405d80ba27348a3895a80bb1b943bc921c802f0174035801700da01a496e52e18eea1b943ed52df857a08d413352dd8f420d8416a83c1256e0d0490781f90d0e1c3439587cd0cb2153427a8596a5b741cc7bd82ed21594b660bd8d8aa5af1c3c27a84cea25f08a489752d58d0e1e749574a4f848a1b6a42cc70b007e18e411482c706fa21e443e88ef11022164494921b149e1a1c95792cd25a7077c14f8278a5a33d4c74d817b1fd14b3e38784f50e614b3634392cb8e1a1cb292bc5110b4946ee3ed8fdba376495a749ce891d2605ec7ed4e8982ea060474452c9858e21ce1be87e18fc221ca90ed21d0fb54a9e95892a6a58f24a490d52c585660f14961c36107c94ac601c803d055608c413352a7a54e2672950c78525414a9e958868714d20af43848797254d4b063678730a2e745cc3a452bf8bbe183a950c03b007a0b3495052bd83fa37aa94bd29700b54aee02d929701454ae638784f50e554ade1b083c1067d4ad638792b389da1caa958c2bd007200f439686cf04cd4abe386865aa55b1e7c2c487c4a5571c44159872ca5530d843d087c68c73185c31c52a7807200f4136839b075e26ec1338227046a276c1dd87fd058e4a96490887506f94a8e15e872c8c731e0c348863891ab23bc46a52a186c20c5a94fc7070c8d203647e880d00b5139627288999132016a938c05b24e2072a940c31b068535be46989051229350e0a3807a9a630a040fc4d2d9ade350c6988559031a34b26b7c193031e35bc2ac8da29ae74a0c94087c89a6b37046c68d350ab206646b9482d921620b294ec59300f54a060a8928091e7244c4798748a53722c4411c90d10454a6602d809d252f205c40548b3916623f494ac84503614a4e09e91b2a52321b442f528f885e1342946c50700f54a2e025804d068d4a263be88f5920a23d43a4528791fa22ca40fc90b103d4a161b087c8912f225c40bc90d102d4a0e0a9928181be01ea93fc04b009a0d0a93ec0e100f549ee1db83e4a4f31d343aa83610f8e1a643e4927b24fa162493c527d8b2e39642f98e5ea4f71d343aa83610f92164c93cce5924ef1f4c2e9527587f61492939c89f0a51290e5218a4500f549c6001880a901f016c40788b49133203447e8898a4df0afc03d484d91fa2132936c0d700f549ae0ef834282df055403d416d82de00840b6526985860b0403d5267855649963888298a4c7447c3bb92618d5a1f622d5c38122ca16aa92fc347067e03dc0a3812aa4bb08140e5525ba3b2170c36d851d0a3608dc119802ca44f06a42f642dd85ba0b6c901516590fa220446048b78bda459445b48ad920a22b2401c803244d4726071807a923b220443e4803a392243c48f891d0de22f6c3818802a45b0aa414c48df91de237a401c803172e1fd43fd91eb077648b292cc42d0cb1495e48e887324ab1fdc929c74106f9494646385eaa49f45a4487524b8e3e0a7c14a524982c6169a918d1f30db5489e37d8bdea42b244c46351eb8f2e1c1c3fa51d98da21d8c2e151bf847647c2401c3a7100544de46592309007200c592823b0faa44dc40191d8a32f1bb43f648038e160efc925919717be2444401839b2429465e1d48803a37e200c8cb51bfa37e2f0c1df870b124249248f587fca32f24448cb86fb17be472692787750dee2f4a8cbd209237e2f0c0b28167244e16ec8e489b5137247cc8cb51c985aa4722927c6dd0fb149262f09226a37f48240ac91bf077e1c2c924524d89da132a925c803249324843fd524788ca126a922c45300f548263ea823505aa0e5a88cc4d30cc21caa88bc7d5222e0e5c88c82db05ba4822921c80f00b5445e3ea86d9047e090488b5241908a21b647e886c90e3230c438523f8ca61a8a91ec703100d48ee38187f491c71c4439846bd91c61af291cc6f1246f11bc91147ef8b921fbc3a885bca40b1f543b382db05ba48142e25235900624428eec4610dd2) (ReplayFast.packedGroup 6 0x1dd43ec53bb846a46a29dcc1d104c94e9e28793a6a62b11a498a53b7885a131a9dac7770f3215b49d9d3ab0bd546a61d291a8a6b30f0c9ac53b1a25a168c35686b323ae1f629d7c77f11e94e9e3bb9263225a168c49093a6a75b15c42f551df922a10648ef53ab918e231491a911b22554ea688d85a3274f1acc3fa48a588061b9c3bd850d0a4a229444f88d5111a188c29b93a58cc2106432c53a3917e16929d0d1cf0fb54e7e08383a30a561f6c9cec8a712314e6e0c68538a7331f6c927837ea72f056c4ad53958ede14442b79368a68317349a053938cbe19649c8c2170d4d4e3e2c8868d0f894e360c68fc0a71724643ec538980ee145489084230b0e157c2b0938781ee469a9c2c5231f214e0e90585a2a7031064263537f87461f6a9bec777265d4dee2b78536a6f31bcc3c387eaa6ef1dbc31153759d12132a9b9c8a911fd4dc682d90530a6a3eb2455d23511554dbe37a840d22b14db61de82c70fee23cc490536b86920c4a9a1c6f326854da620192dea6cf023405c5365a46a24029b1c4b121f54d863b786650f6549469319250a6bf230c45d535d90c6202a9adc14d02294d6611d8390a6af0ef443e88b8a6ab1994945c6e725154b7e96f9182a6a7076c18953519242482c8c151b7a36e444a9a7d1bd0fb54d36107820111f54d2e20190f0a4c7482c91a9262a693100c2b6850d0ef614929a3c78506294d16090882d10014d0e3c39158a6831be43f5533f81ee05a299ec4eb08ca131a99dc7db237a495a99cc2b1055a01ea99bc2c707094cd631193338a4a4cc645388d6a65f1ba43ec532d8df2172c3f5495b8452256a995c3a922f54ca62b7910aa6331ba498c9327a37a1f62992c46f0b9216f24adc3a112b54c8e9278380a6431be43f6531f8ae2442a98ec0e1036d4c6e2a2859ca633144498bc4610b454c562e385bca6273bc40ca8ed6a617082c8d952fd8f021f1a97ac2210d414b9e15d82b700f54b7e29288a311754b763b885750f614aee4058863054d4ade2ed85150b794a7e3c186a0a517100c311525f8ae21ec292ec2290709496e30b91590c7a1d3412186daa41b064c83051df915a14da264c6cd099146de85f87af221546661f8842e823f047408f87ff100146162b787b0a307118488f44e5808e13928bec0312575451e3e9925aa24f1f548be51158772449a744c049261534d630b92f48f9f00643e74d2d9a5a34d2698d28b24bd247e026920c92271f4c88a490d8072460a3f7c7d30fdd242e37091de920b1c2c8db4903809e466247ec3a1228d23ee30a92fc86cb1e7c1b248f983063a2247bc615253d23c637892dc91df1bc496f48ed809a34c2472c2d5256d23863cf92e691b700d492e411980720462468c3d12309212e043884a8c47184c311410980660422323c6150c8d073601a81cc839700d40e54407806e101a202c0370809028601880a0813b00c404e409f8062027a051c031014504860218120821b00cc08640b3808202ca0f3c04503cd079602281e4821f00cc0874409806e10220e7c035039d07a602281e8821700cc085441d808e107220fc047083d106e023841a8843011c21046498c2a1922450c9131141233648988d09023247c40848a9923e236a446c91f1151213e472884e9037239440d486191ca2182442c8fd110920c647e8830904b23f4412488191fa2232434c88110d120ee440883a914f23344534895919a225241fc8cd107d20e646688388d7b23bc35e48d391de23b2461c9051205219e482886691472414451487f920a234a289c87f0a25221e43f8886913721fc44d489190fe224244ec8c311c1218e461886290ab230c42a485191862142441c90d110508be485822e8fff242c3ff48539216214a3a4c8fb0e91215e47c8748902723dc3a4481191e21d22289c89d0a2508be42b822e80b7204c02d480b9022016a404c80b00b52006404805a80232004008531188061b9c3bd8481013209ac0e3862890fb21f444089290fed47e6380861523f122e61de816306fe1d1c1c086bb0e821ad43fb8921122622e42d446258c261892313c6130c4d18a63098628a5e71bc497952ed8c364bb2957c619255d4b9627692e4a54f1bbc95352798fa249e2933c23124cd465e3e89196a34f012c8d3428584260a12908c617242147f611a91fca3db1f448f651ad8fa646b28d4c7d52351462e01d918a822300ec08841f9809a07e2217c04f085d17063e985c08b7f1f4c2df43998faa0e622e2c7d30b8916f63e985bc8b871f4c2e151538b96454a055c0390155071630e81c487f3186c1fc41178076045a089c03b0225197e30c865ea2e300ec8b8412b809604aa05cc0490171045601d8114a61f00ec08c463b8c2e18ea31fc6170c7d197630c865c8cb7186432d46598c3219620eec03d03b9104601f8410881f00fc2074415807e1052209c03f0825105e01f841687231f541c843978faa0e5a31ec6170c79190630b86408fe71f443f947f18fa21fc23f6c7d10fd91fae3e887ea803b00f400e46398dd618e2958c6f1256147663e991d8a41f0134907511d807e4472986c3bf0e111ffe3ff801089cb10d4272530b8172023c04886daa61316c40b65307885e186c1fb8768a5ff1da408092fea60b1b4c120823f0ed24c0e28b851900594c0681f90cf0bce434a97fc6d30da2025c8f952fd8e0e))) (q (ReplayFast.packedGroup 6 0x1b8c26b871cab175624a208a94ab131ddc54255878efe2a12ac2c6f92881560e330829f0e3d56063d28768aac31c0c3c8866f2ac21fdaabfc26504d60aec055524789d6491a9b5c9251246235446186250f66071c9b5556daada2492abec1db0dee0992474c36b0f99233646688e8a9af535c491557b8cde1894abcd5750f6555de3378622aaeb2334480546991aa51a2ab8d11b0fed4d4e9a986e12abe2d5c3b687d8a6a74d4c370955f165655c4542557384da09a40e88237005955c61d087deaadf198c311556d91a61c7a9a9c6e12abe1f7c3ec876b0eea1de45a98b1d059e0e6c1b59352aad71e841ad91a4aad31de41cf87daaacf448c3fa55658c8a4442ab1c14f0b2d4fee37b93faaac3478c38e555f8eee1f62aaec83d19d1555eaab81490256150c19894beaab71a6c00b807aaab3142406b84d0aaaf03e407d94bf8f7a1eec3b44125804e008409294beaaab46ac8c9555385da072aaa8d195085d553e07d80f90ed1553604280d1015602e4a91c4650e2e548aaa5c715052955260b491a90171551e074810caa8b1afc366849e894b1294362849c8933126424486daaa870b6c11f8396aa830424a9fc34f2a7b21c4414482b88660fac085882b0809464e0a5811290a7104c20786f52325079642981e504de02e2a9dc6c70db21282a9cc027004605a2a9bc4570a1254d639387250db554ce0c0810aaa6303ac0ba810a9167016402b8053116615faa8fc7c32a3e54be37586a2aa5b17fc3984835912220d2267c52307d61012264c4c9099d54ae2f3910a910f101440ec887103954a60718508aa4f124428455258d7e1b3425055238dfa50b2415c8871055548638d9112880f198c203551f8f861a928f3c6e123cd547621c880caa370b34a6d55198f4a1c540fb865aaa2f1b1436c8264aa2b1beca89c7890fe5124e24284930db50d161038035008604cc921433d868a1d6c19e551181fa1da2a87c0e9021554361668768aa1707040ee55098bfe165aa83c63103b9541631986a6aa070424003809caa0314bc2cb54ff81e2044aa7ec32d06421da2a7dc3330ed153e63198412a9ef1e9c2b154f581d605ec08554f3810e02aaa78c09302d553be4288828a9db0fc48cc8683082553ae16c802ca4ab446c8b49254a9d31d943ab8342a9cf539435e8879124a4952a72c73d0e8a538e95287f6a9c3022406e80aaa9bf08640ee51e7a3ce1f62a6ed221293d536e3d0833ea48b00fc92254d98a2a158aa6bc8c30f65535635487f6a9a745cc89754d1902223faa67c0c1017e40aaa66c0cd01863b92a65c033006e00d47ab54c98f4a197aa63c70b045246eaa62c4411c81530e7188de90c8a392aa60c851101552fe9818562a73f1de49cf54bd8f2e486c8fb88f6a97708a413d5199888e4662a5cc8c3124552de0dc81caa96b1dd490f54b38ff652c689185ec8a7f106429f54af8faa0b548ab54ad829e4c3aa55c1530b2e01cc0db54a98ea60e5aa53c777283152962b681072947143429454a18e2607d432f549f8e261b6aa4ec08702d5526e046816aa9331e940fb8d30a92f1c2c3fb4ee783323b9aa4ac3a92411524e3b687dca92315b42f5548f8dce508aa46c81b104d522e2308480a90f490ca4354898f221fe2a43c8b50b015216a428c770aea330aa42c5710ada327aa41c7a127fd52063cc87f8a8ff07dc1a3547d81ee04aaa3dc73f0d66168a9a3c35b268d51e649389190ff61fe435494778e6e1f62a3ac39b0fb951ce0b1946ea8e31e44a0c546f918222fc48e892728b551b637d943ea36b1c2c8da546b8d8e335aa34c1c70c49519e38987a3085a1962a32c79128bd518e35d8384a8c305742d2545f877e1fe2a2ec16328b70ef43fd94598ff21ad43a08384a8af0efca295455873e44baa29c70b0ff54d1e1669346a8a310b434f8b86a89f0ebc1f1544d874e4f1aa25c7770fb951263308624a88f0d843c087c8a88b1e4c47a544381be06daa20c78907621fb2a1fc3b30fd950f616b81f8a8770ee41149150a8731abc1c1543787420e7c55354358d5e1f6aa19c23104d150c61188298a85f1e2c3b4542d84621b6aa15c163070550a659b839f1645509e0ae94258a1e1692a11c4030c5150860ed8318a83f0e243b4541da4421b6aa0dc78b26a550663ec9417a39e1fe2a0ac26b092e1902a09c52928232284490540f8a1e4f02a02c589280950362758465276f1c4c9db540b8d6e168aa04c08500592dfe3858b7ea80f1e749ff51a9878646a2a02c79f27fd4dfe3bc937ea8070e848bf88b8a80315bc29c53ff8f0a0dac3e453fda25a44da9fdc1db0c754fe646587f8a7ef198432d53f582c60e1435d9248a35308ec8d453f387461de43ee53f18eda1ddc64f53ef9022243a9f6c07900ea167a2ccc50d0b314fae3b6932ea7d31b6413453e781b2127a9f2d3e517ba0e7461b53e587460e845ca53e380e201d40db523182ce05941c79230a7c31ac43fa5291a5220a9a9efc06f0a114f760ad837ea7b70b3c18a53d9870e05b29ebc25d0db54f564118808a7a7076c9e8c6f70c814f3e3bb932f237a460a9e6c7170db54f2e2868524a7931e642b687f9224617aa47ec3bd11f94f1e11a8390a78b0b3c3b44911922217aa9e1c8a3118623d429482e50f692266221820f09c7226427153c18f221db49d853bf924248d43ec53bd8dca) (q (ReplayFast.packedGroup 6 0x18645e78bd30cce2f4295ed66f257a3762b43c2ef296d5a1609f81371abd5a0e921882702155a060688d95810a02e268bcd9502ee345ab3fc03d007209aab3ac6d30eca185c30e874f04d20994b089674ace7490c3d79672acfb020404e54df8c2e1874a6f567b829e167ab3cc0cf018234f2b3bc45108255916b228314aceb0c540ee56458682373e0a180ef02252f5eb228bd69aaf373c6ab82e91a9d373e17582ed1b9d59ce4378350ace31244055566f8412080c6e454c1a982073a938c1b924e159b6b36818302f2352ab36cd5702ea3652b33d667101159ae06280cd1a3959a640688091032540e4119502accf208c0875665892e1052b1dd63b18f1595eb2b8d170302355ab2bc1832cad598e0d7963eacc3006402f80aaacbf0994b2ec3052c85596e72085e71c95596613283572c85595e0c28d089bbb37746fe81ff1bd5377610682031bb958962259624acab357c2f38d5c9a93356c29a8d48aca7586473155618dbe5582b0cc6170c325862b28c6030fd5593e56f8c8302be2ffab26c14b261d592e1bf8189107221eab24cc950cc6326ab19c0f1022d5866b0c96332c8f199c3378b06ac8b198c5ed56438c2e187471a5641ac8233843378ce8ac8319943338ce2ac7f032c95d4d7b808e010c6bd563d8156008408a563b8c2e186463a866518e558e63ab87630aca12b42b156379cc6393c3d78e0eac6b116435156338c2e1864b18cb0f0cca2c22b17c6170c3a58b610e81dca66b1b9c2019334ac5738b42918e4eac53185c30d8412ac4f227440556258c32186c2a2842eac47205c04e5621926624dc03d561f9c9e390c2f38dc4ac3b122c2278410ac370ae4111872ca4ff1d5c3b2927eac2300ecb0856198c2e1864b0bcb0b162a198c5885615829a4c3ab09c3bb130a44ba690cd2103023582a93c0dd2a4d4d769ae82a49c930c6c14a4e35843607726c1ce351c9214d46c1561181e2021c8f9560f8c2e1864a7dc07700ea1a829fdc8c1123a0dfa91fc7870fe5296e38187910fed28463c593fa936f113452d430f80860c3c76b480f901e15fa4d3c80b10e246421fbc6bf0d8e0a62199c6f722b10c3e0228ef9008e3c4419983291e020fdc3c2878b0c6e3c5c4d3844d088e3c7c1878f0e934f1e2c3c280451df2011c78889ad1e1e296c78f830f8f5e26dc5088ef30a460c3c763463782921534317c44b0b350fde0228ef906523c0419980471e2245c4763862f1e2e05242a6844b0b3644743c187bd1e1e0c6c1fb8f1e8c5f45c476380451df20ca47808333008e3c4431b85231e1e111c3174637808a3be44d382ed1de60c6c31887831e3e1ebc508462fa2e23b1c19980471e2244741f889ad0c5e18dc78f4a5b842e48fa4dbc7af0c42296a4d6c3f1082518de19980451df20ca478087af142226dc29182ed1e1e3bcc31b841287ef3bcc176862113590cce0228ef9008e3c446a383f702921534225859b00960cec19983290f8e194c983455d88de13321fbc0451df2011c7888d471a8a0fdc2aa855d29f5266e421882302110fde78b80451df2011c78883f70ca6195c78f8335065207dc7858f010f5e0efc4cd43f7808a3be40238f111a8e35141fb833506760ca48d7812a87ef01dc21783f7067653ea32bc6530cae1f12b06d1a729f5582e16a96098f4a0d02b03c2db047e0e42b02c641043a4562b01c6fd04d555de3b79576ac03038407183e2abff036c071849ea7cf03849f355678aea1e44ab385eaabfb3bbc7d5819f208557ee0699366a40b1d9c90255f98db208fc1208912abef0f041f255f58c1e06cc0da95f10d3257ce39983db0f9957c68bc807b0d361f32af7c5d70c1957b69d38a84abd756f43ec51d5a3aa23faaf4c70d0d0e1caaa24c733038e5122af3c8ff0f6957963d08340a7631e6428893b0abc7512c54255e1abc21f342c885930e6b49a4399c7350d7e1ccaaf0c5070bf214148bc87ccabbf1bbc27f872aabbb051409555db8fb257669b287b0abaf191c3d884190ad6157aad2d5a50e395756454890eaba7245c469871caba315ac2b152058b8a11d490255cf8a2a157aae6d1d70fb556f6ade890eab9710b43d1855ea52b203494a55c98cde1ec2ae3c6e1277d57161d48cd6a32b18648ca5385a1e64e1488548ab915614e2ae1c687255157063ea914eab7f248c46187b0ab7b446c8f555bb8f16076cadcc3af062556de0fc833eab6b11bc26355b3aaea1892ad8c5db262956be5478a94ab5b0b343d38340a8d7206404e485d818e0a9404e881710b9449eaba87b0951f0ecc5478a8128d62a3c540946d0f0e2a3454283b323da2a0c20186e70ea6561c3f285c91512449caca8628a24f24b40e39126a8d751ac3f84a8fab5651b43c48a7f058e1e1c5468a85076647b454184030dce1e0454987910c26561c3f285c91512143c2308811119e188c3378a8f152156ae1d986fb0fe156a63fb86b506f9569e3d995a5918623aa547c6612b0e184c37384030cca204c54788930e1a11fc269872aab471a04ad0c70d0e55567e2c5860eab3b1ebc292559ba9721fdaaccc5890f915656230850f2b29565e46a88bcab2b233c91985a2ab270f6c3e45591912a1202ac7c62308fe225644a88d685cb0b94408558b88a6105aac4c6830f95561eac38a8d0ef62a12ac3d5892b0e29faac4d589152a1bccac5558d8e06) (ReplayFast.packedGroup 6 0x4892ad8c5152b615e86011802702d55e7e37386df18851fbe3f886c50fdd5e76385822907761af443c88bd070a1d1c2d455a7ab4e1c7abcdc023046655fabccd4b914b55e5e9d087f6a51b1414946524faad2493ca2a53dd858e0e749ee56898cde5a2208fc043023d5be611096f8aab71a64aad54dd8c325372918c7d52461505637a9414ad4f080cb5342fb829a0beab3ac6c12ce9550609c9540a60b1f549825307809e4c1a051c43b01455dc60a09770a7971ddc9e55581a41e5602b93c7912e4d04960348124a9cb1ac4a7252df8a1e4b7a9b4c77b26d134d63608d34a4fb012c93e574586ae5d12b58c1392d615dde06380a0a85f185ca17573188e65cc2b43c1fd2d0d586e378961aaa6704dca9944cf886e133aaa9c2072aa5547e22c951ea9db114ca76538f8f3a4e3a9b0c79326c14e262ee9388aed711442cd481d843a2072b92c21d2ed5541e10e950688d711acb9242f984360be2193c143064d5ae62fc96b8aa0b0874a8256b788a65adaa5bc1fd296d55de36f9576ad1f1b04b47551b86b6546aad1c6eb2b4552863d294a0a99f030ca6754cd819e53329a6c79726994c962ee932491f71e5c47d48f78f2e23da476c21311d923963d088e48233052c08c4a81a3d22a02068c0d12eed5e560a594fe861f010418749ad888e26b2bc9c4512c514f4e3c593d285a30b4c168529b82764a6abc8c2ab28655e3e48e891b0fb95e368b4837ca6df1a4c9b7578b82be169abc4d6e70cb15e1e45f85a6987b5e1c64786e119160af437492a718795e1ebc391cd190d5e1e36f86e7191630f4bc2c2bd254d5e0e8b187f6af0347a45fb577f8d521abca7155bb859a0d5cadd577d8d221e0c954577b88b2167a0b7c21f02dd5de60a69778ae37103cb8d8412adf349a4352481d88a65be2051c0c908fa102440e80a2aef339bcb635777810a5dd638b80b8aee71c5c9b357718f5e0d4a40fc043026a203240ac7830c7502ce0618819102a220440f841b001602cabb7c6c509995db638b84caaed718cc0ee576982822032bb3c6f10e5d5d96089930f03ae5b2abb1c0d526cd5d8601182852d795d7e36786d909a15d7640b971caeb7037424894f2aeb31afc3678264aeaf218442357558f3e15a28bbc22122ed5d4e04a80930db55d460708508ae1f0374b8742d185a200b2ba7c70f08ca1bbc36d574d92260594016527d828a49f29e2c7d527895d2e377846525ca5d2613f974781aa3a228f2d1e50e415d1616695b8ae871e049a0429b8ea21d643e4429385361b3c149523f8de648faba0c23105520fdc134572b8f425caab9fc2a907bd5cf634387ccae771bf424d57398f4e159224ec49d09421bd44d6573785aa0f04b95556f8dbe55bab9ac75906815cce1ab91a4ae630094014851b02d2170ab97c75306815cb637782210e52491424d572b86c20d02b94c6e12ad15c9e3b695ccae4b029c11b8096ae471c3432c550f825e543a8d3d1a72d461da245ac5590255160e92188b50b055c8626491992dce119438984ccae3f0b64080551181fe5442b8ec07f017a027ab8dc6f50c755c6612586daae2f124c0555715889601eab89c0472529108621097119122016ab87c48d01555c362fb970b8b62178ab38c0dd2ce15c2622581530a8a17ec2cb57079032027c23b840ea52f05ec04080c9252e5b8ab82c7270d4d5c0e1768354ad430bb4b5057018c0209b60a9859e84c7098c363826c906b048441a841eadff00a4a7c56fd85be0432b7dc1532d65560601381f905b25602b7cc6330d45266e4cd81b0adef16c42e956f582f65b82b79c45308255bc6226842e86670ccc0ee56ef81b25bb624b80aaadd705543e184590b355ba606c80aaa85f0b34a1756e787e2111c20756e588a2165ab71c0c908fa027ab70c081013d5b7e21a841aadbb088c03d482b88fa20aab6dc6910dd61cb2b6cd54f02555b5e19883390ed15b5642181b0ada7021406880aa864f03bc095431d864e0c743b456d1843a4622b67c09502d15b36043890cad3f03c4b4f551d808e5472b65c015003601eab64c013003201eab60d6c102255b1e8d58112aa07205ca81553daa7a043ab62c06f00e6167a208d54f2d550fce1f98410ad870454b60d1a323550be617c81dc860f088c35142fb822a0bec1838768ad7f13dc94e5531826e54c2b5ec08901161b6ab5dc5492d695ae622a81490a92165ab5bc633082153e622994f8ad0700ccb4156b5829251f2b59c03901b201eaa8ac4ab096e1b6a261c43307d6106c202888311150ed61da951489771bac95c42898976130c36d427f84fe0a2436d56b181d60bb408456af80ea01dc32986a4aa0b114ca8256ad8bee06da318c63106355aae0a4854902555aa64058871069d5a9e02284390c8a202c0f3c85503cd5a960398071082600ac0ee529b82164a6c2bf56a38aa603ec09556a1840e0d3ab4fc14f022545be039916ead3b07e401180b8a2ef038c8bb569b806e10f49214e6f860e585247cc8f91cde05e473b56998f121e1c0ee4d179a2e06140bc8d0cad2f14d46c2519ba33623b41a05695811a47cab49cd9b0bce3662b47c6d32d1d380e2f38e089aaf355c6e68e0305de3552b48c0bf1a7950fe37d874f287d5a3e13594df04d15a361ad9642ad17353409d8db8ad13199c648566f88fa03240514bd185d604e40844bcf8c2e)))) (q (q (ReplayFast.packedGroup 6 0x46f68de9424b1cb1b7c35e58e381d65502a15d169285563861dc924eb1bf3e3c0838bc8b1b7636c59854eb85ae53aac6ed43f0df61f4cc6dc231304d636686990d90f5e42b2c6bc6d908e611d4b3f802cb1ab1bb43f558d38bb244f2c67c7d30a2a1e9cc6758d1807a00ec18c58cf8f125432ae8c11b2ba163369a887f8a2b31c348ac5201a402460ac65ca5b00ba6092bc4c68128cd4566340978922b11ffe16582c90ffe21240e558c98dce100c37687d10e220aaca16823108ba545c13481c701325644a1158c782c651bc2d258c5ab16105c227872ab18722fc8c158c19f1e442429190f0b17f40640ba8f8eb17b172c3f958bb91ea502e905940ab1731c3c276872eb16f47ac29b8c1f08321a7ac5acb710cde2db2c59c9210fed62c688d8a5aa55f1e9495758af842207e2c56c7030dc25e5ac55d571121d62a658293bd15f9629e3e987110aad539643b98a68e9353943a488f5123a629e49195a8a9cb1ae4a7258a582c6628ea379424b1430574c4fd16328495e3ebc7912ea3831c448e0589da1a6432c2918f7ab1373044a078c24b13301fc05e80a0af471c44bd1589788a2167ac1bc5630ac21d7c3b185190a2e013cc1b589581ee0d0ac49c16702ca47cac48d7533069623e82f8f8f03023adac46c789265961962769864b0c713b4c31526b823649aac45c6810e5d60dec1b86dab1131bbc2769808b10f4594a1250419e0e3ef40c99040b10b13b4c41c465093d61ee08d987ab103113c20b587f82c65fbac3ecc25277a3072c3dc34923496016ba998049d0b061c742587991be6112c3bd7c5304553463ca94d1230950b637d943f285961d62288416a66715d43b898250cde4ccc46a873f120e1ec2c39c03f007a1902999c77108064cccc12587181a63a2293ac66128cd1ee63b888a311861ee43da86610e7e49d48ac53698a1e4da2c0dc50d303550062869400b0df06f4133586d82521464080559da516100cace586b8d025462a22c615288961a62b7918530ae1492c33c86912356196232870f0dde15bcbf191850a4a14a41a4866107f6040cbb3849f04aa0944188586388ca1c3c37784c725ca26b4c31849ea60b1e9c9825863814e02a405c58618e261962c2fc7770f3714343cd558388de1702a6cc5890f3e53620f9c1f32b0561760958340b0b7110c40658598e2e1332c2bc66107f64562c2ac79d0cb1614e0cc8f188a3f1ec428f9576a003056c800585182ea14a2c27c6612a316136026804f0cbd612e36c8266aff71c04bfd58498cce461244bc89709c1611e0de81f8b08b1c0433387930c91610e46a98249727309c5088b92b08300cc01b852ab07f199c3c987b2b07b2cb4a338b348f3718543cd583ba356045abdec2d72f7960e623785dd0b8160de11e8239005960d6a888168b06711d423982d1005a07441895831820614a2c17c7930c8d225644a948ab05b14944538856b05714543b458298bb6573a8c2c77123095f8e3b897e2b04f1c5c23786dab04b100cabb582383ee0cfabe2d5192f8a1a7ac10c717098d46163ca9184a7ef01dc03a86a6a6634cc429548cd919a1c723cdc79b11e909e68dc88d304f21c7c0ef93f6b03f077c1a4833eb03b199c67c51cb8a1e1c1411486e32fde472c39e87453031606e2b78528b03322ec46088f5123a1ae41c2581788a2103ac0ac163239711848e558138d8a1b6413557f988ca5fe2c08c03d0072098ac07c15b02c62beac06c025005205a2a00c795280111e623c852ab0174f4c5088453081d319637186df18c9602623284a0b00f00a40b95805aa2205caa10c78b2841600e1cd9140a397472cbf758019eea3a940c0903aafff061c81d57fd829a53fa7ecc17d1fb10e5e11a82cf07560e5abfdc6670e3d5fe627584cca40b57e49028396afef3414bfaccfb0cca3402bf9c66f1a055fbe28797eeafe323544499310aaf71b7cabd57ef88c216a2bf6d6bd01555faead8816aaaff55fc043826aafd31afc366849aafcf1e7432d5141878e45028ffc02523fd5f9602d889b09c15f8e3ca856f0f695f860a78114afbf013c215802cafbb08540fc57db8e2e0a529bac6cf0da61b649ba57d9829204aaaa5c1f72a9551fe3d2947eafaf09a4b698292afab143c2d457d384d25b4ca1857d1adce456422696050d4a4562be7c59b0292055419e5211a42207e2be6c1f906794dce3c987010cce19249b987b28c7718ec8998640873357e49028398af970b548df851502ce146c69881f100595f263c8879918f14e0e8f7851127062482be3c78928d951a6337876f0dbe55b452d829f124a51a413257c58446113435357c3857a5f063788730a5a71c3439792d3255d4ee611993b8af7f07dc3d29519067e19841a487b2ab071c5414a95830cb55ef611c81f103895eee1c087412f731ad43fb57b78dca1dd431257b588ea00b28f0c51b08e616f2280c46923c113ee28084faaf6755b452d82a105462494bd991b9008a010413e57b394b6249446a95771246230cab6866f0f225eac3d881412d3621bc8c857b182ba44dabd7c70f0bba1332bd6c6f12f4308d41325543af42550abd5c66f2f53535c52d556d8e061b7c52d866f2ad95e9e5fe8add02be3202925c7152a3207dc330924aaf4b5e5cbc6c90f0d6a5e32bd1c2310de21b6a2d5c1630ff61fe435a86b30e7e16aa912c6f108de) (q (ReplayFast.packedGroup 6 0xb343c48357062a040c294889f114e446c4848a5b19c21ec41db83bb0f4a61dcc5a4bbfa3d2470c60e8afd0f5650fc434818b319e2f1c1ce82c7177d470e8e687aa9c2b1e94c304ccb8a1a61a2664c0872dd132c646188a30ee214b4c2b87b097930f049dd4bbf8f221c0c8a24b63876245ea434d911031621a4664866f15e21c643d587a90df60ecc5e48bbf020e0e74163879105c6538c52d8b63076e3176aa582a904621a741328f79063658548b8833c97935f1c3d548d98776296a434d91103161c0c3c88af12b7664545df418b8f561dc40c58791199621a437d91e9076630848b982bd0b9663745f38b3126e61c2c467911b238521a63c887ab0ee21bec1d98869160223645e48107073a0b1c70a87a70fda1d4c62e94e316e1317630f87a9078a61dc15483e319d21a74b2686651ef123661d9943f059a1e241ab83b52e8a633c18a85cb038e32c40818c5d291e1434201933090d31eac1d986fb0f221dc415e91732882172cc6e991710d20e74ab848698ee21e443d586fb07660af4a2091730b966374c8b86132ae2041c163927310d263ec6254869858e0af43c8877126e6236443f886905ea0d241ef83b729c963ee1638375168663ec897887710ce4bcc67a82f729e66432ab8cb9f16424dcc1dd870b2ae2233ac8bc61315422b1c54582c726e60eec11488cf22d220441c2850d02b233d457258bd8df262f2c8ac3bd10fa4f72c89c70d0f4a63aac88d1e91821332e3d583b319961eac15e9173254e17420c5c7ab0766062a471c2b311c5643e0ba8f8aa9c70eec385822929c5062e0c5990f23d23072c87c7ab0f0e465cc24d1e91841338e28a94ae83171eac3b89849321e338c57e91970f122f1c08382c7073a056c1de837f10ee21ec433883905ee062c0e3809911e1643e1ba87910f561f4430b87870de6465c58095bb1792041c1ce82c71c2a1e9c28a876905b2045c0ad91451e621bfcc7fd75302d145160ad83bd228a1fda70ac7a9196216542b78e1524e71dc4286856f102249ca171c66f0dbe1e443b889251246147c46a88c30c4a0b8c3d958fda2c61692c7cc92728bd61963859200b093332c6648787232d3386656984919c150be47a88bb0b45147e33786130f221dc4492892311aa230c28f88f4a6e71b9ca11928b038e1984bac872ca2e71bb43f85001859a0d5c19f4ccf83be4dca65ad7470995292e340872c8f5740043c8942f179a292c1db83c130ca309235bc50f020e1dc4163815f073a1eac2d486bb0d6e45cc1c14a4bb1fa4004a178bcd0f520ef41df8c2516ea46fcb198b05020e333c5258595196a15bc7c54a4b949a46fc0b28a4b02ce47cc3d498ff31a5333e2e98ccf1f1a22fc2f18927245663e2c7ed001285e2f343c887710f521fe4491892124162c140838ccf31fa165465a850d0ade388c9e158fd99ea58cc7c04ccf960a509c6675865960a1fe489f93dcaf4b1bdc18d542fa0021e443b882df160a50bc1db83c1078a30945ba870b0452056cc3297a4a85f40049dd8c25077a50bac7cd1eb19d950be80093bb184a2c1416f87910ee2056cbd2942f16ea1c2c11498658fee2494491892111aa228c4618875070a1d1cadd8ce72f6633c4c318cb52fc66194ace8c60b0c744f42f098630bb150be80093bb184a5e941ab82cd0f221dc43fc89251246237c46197bf19da50bcadd8cb519ce61f63329184af4b6294667542f8fa60b3428a87a7285e0cfcc7e8ce6a00340041e090010ee261f43c883b7078a63e448797a5156a4fcc5c857a5af4a63b455058a98d9e09a2c3ed0010f220edc1e298f9121e61f43b898a8b1f3446c8b487f70d6a1c2c54598f9166164360e388f0b2171c2cb9358b7820e62dac54d8ed2b7662a2c84c6f104cd641e1d7973eb20b1d9ca7584730b8963ee5f383bb168562de48a88a30a515356a6a87d8a00347a480087910ee263ecc82850d0ade641c1de83bf156a2e4459898b727e5641e3b88791200263ecc82856f0f52165486f58fba0021e443b89907077a0efc6028b310a1a15bcc5b98fab20f1e443b8941731f763ecc3ed5bb30f963eeadd98fab16f245448788ad223662dac82cc052f4a2edac81c6fd32030aa413357b5a3c25ed42de58ff84761e9c28a87d32b82609c37a878ca00347a480058fd83be63d2800d0010a2a1e443e9877131fa2ad4c7f8b9127e6243c88d9901077e2cc48f5922b183d6406a6a9418b1ff1e9c3c882cd06ae50bc19f8c1d30fa077c3728917122a237c46198f52832307c1df97bf166163f63c88771077a5e94c7e8aa10742056c3ee890f223645a43fb86b5070163f63d390010a2a1f4ca1787910ee263ee1de94190ff21abc372892115fa21d4c7cc3a102b60e02c7ac66511f5626e3788268a00347a4800464b8e0e192a800d001076e0f14c4d98f5314a63e2c7ad8f5313540062e9989b02da629457883bd200163e65b187910e161fdc4909235277a56ec6645261a41648d493097d4b1ef0aa41ee58f58ee2503c5df87912f4b0ef41cf82c72efe5e94ab4585d80ea0d74c2e58f3a6461f72c78c66f19c1215e10589a68f570b1c3b888bb118222fc4518867123a14a417a83830f561ae442b58ef82be5092c76c3a10fb963ae3ca856f0a1a22b44618537274a4612c74c2630dee0772bc7c39f2f1d639e16393ef2ad1552e11882a92a95) (ReplayFast.packedGroup 6 0x16246188bfb0bfe18042f985870b1615acccc8beb332e172460a816d1572666e0ae901cb33330bc3b895b10b9a305455c8c330dc21f6448792332f61665e3c88771139a273c619937d122a243c461911b0f6a1ec41a486610e6a30bc52d83b7077e0f9499c8b34b32b108c2645993856a01eacc8c15d1571663e28a9324a4e307f4938598d8f021faacc5c7c10a861da2cc4d0a11eca148c84d5987a09e416c2918f52b30b052c088593d827603acc9e5983904e0432cc0c6610c7965fe23284ed0935138e06684e2a79b08ec9e6597daf6e35bc9de54d18e2208c415594d0b2571c4411882ab325609a2a68d4d1052d63b637799788b570ef42d5561b8572586a656c617195947063ea91c0b1171ddcc7654238ef6508a2abc7d30aad5ffe0c097feb04f1f4cc1357af89ea5eba059c43501655dc61079770824b018409258858dd6622a711c3af1c45552e1e2954aa91f1deca47464b8f2e192aa6cc5db29b1511e3779884a85b1f44a16528b8ef64a2a632c6e118c951063d0944685f31bb4a2041c183820be2cbdd18900f60124264536b8ede4daa9e1c7732785577e03886a6973b5f1c5ce446789fe1284252952508ce5bccaef586188d21be42e59860b2f313fc398572d8dde1cacb968730b2ef056c80a55138df2544ac39c8a31186332ab87c6f330e555f615e83af27a6076cabe975911e208dcb8797c2b2eb1a0431e55758cca2e7caba92dcb2e7176c28a846f227a572c2ff93b6aa270ec4a8955a58e02199cad259338cc264ca88cc575122a2464461880525ba44642f459718cc24d0aad2d5a525b9648637897a304624ac415592f90e5a1cc4c909516b2df1e8cc9b596daf8e2f02cb5cc7d0ae231bacb4c6612f6d518e43a920b28c5659e37892aab2cb1c3c26559638cc24b72cb0c4d70dc61c82c0ec7030e3951a6bfa94693039657e3e986190e2a155ac45c70d3115657637486e51591656e9d585e8a9ab240447f923522365352a0ec70f283965663309766a8c7518c2d445138c261b9cca740118a260042cabc2bd32ab1bc4967595388de65462ee85c4b29f1c2c11486bcb29b06a426b85ecab931dbcae4590d8fa264329a8d3510fed652e27a860f07ce4b3c39986c5276e547e111951eafa708c4be959498ede1b9c31259478bbe181aa70c6f129c1651615e993aa9c30af4131975904ca5384be147ef8b921fbaa18c717286116ae45c913f0b55650e118871105560a52ca0c41911ed64fe48e892910f622fc28887f70d6616a2c94c4ff325164f69ea810cb2771bb496759398ad6572ac9bc42d0ad164d638792b38dde4acac99c6ed255564c623784f519ea5d8cbd7592f8d8a1b34396592d873a2c9ac95d6d3052d64a637788e2b24f090c12986dab24b05fc74d592384626044378871111c64aac13292f932430874946591f89fe1ccac16c613080660b2a06c5df281914ee20c853a99971dc46655323874263b40ad9322b23b48d4930837b0fb9646e37c85cb0fe164662ec85bcb22f5dfcbcb59118a1e1aaa8aec3b10f1251048ae914ab21b1c5ca1658fd83b64f4c24b8262b0c361843f558aba39e4ef217ac107073a0bd2525c6f10e591eae3868a4a8d571eac35586b131561f62657c771080632bac7dc2332e4963de38698eaafbf5f7c32f58dd82ba627c3fa581b8ee2606a9f7c61327de4ef2c6dc42707f162ee0a881b6b16b167c2b24e238552388ac3bc15f0b4961a623485cb317a61863a885bcae235c44b6f58578a3e296ab0dc21b2eb2586aab8c6ed0f0e4562893c5150b8a449c8d641f3847207caa68d6d304cd4d5643e8384a3f321d491a943506f9449e23485d894971bac5254e23846255f2657c66f224e55da60ec50d0ade388c47a4b9f8ee24d523d5c8f311ea248448a94d48317062c2878b9f183a1eac1db83c5078232bc59847aba3d21eaa8b1c15d24ad1eae60e87ab173e1e440c585a1284e22fc4938f7318420ecc37687f10ba2517c59882b30e220f7c1f1873106be140c0db4f738f2248ea657c70b02ba1e44c7e87f698bb495c8b191ee983b2e7c5dfd1e915692ede15992a6973f62940c548a98fea248cc5d892090d3052c0db418b83162efc7b9886911521c0c3c8866f23aa4612454d1e9180921a6454818b0e063dcc5df88690f562e7c5db8c5d05c60edc52d4b9f8cde1b7c30991852662241c16388d511a66094abb871d173e0fec26986f908d2307262ecbbf0c26062c3378f73115253443c8861f0e321eac3d48bb7058e041c1ce94e316b61bec1d98c5c9153062c3c88f73177e19bc36f87ab0ee20b343c4835707620c54189936b1b9e071c52d8625076e233c46a9645067a22a448387a503be46148fc8caea6631dc499854d18ee22a8457282c726631434a685273877244ba7b9c18b177e21a43d58f7324e60b8c52d87d1077e1beca1f91e931b549ce3d588691ee62f1c8f48b90a3870efc5404f738f5621a45df818b0ee23dcc3818791322a2f1c1d986fb077a1c0ca34822704625ecc5904f738f5621a45df8bc703162a841718ce1877a296a656c6190d3a398a60ec5cb09352f1ea1f98ce977f062c3d587710f5247a41d991c315fa30745df8595195a14342b7879519c22f1c083839d058e1d247b994e3076e5854b2698f716d9338665687950ade14348f48c1d0f560ecc38c87710f52))) (q (ReplayFast.packedGroup 6 0x1e4cc88921b28eb6474490540fa81e304a9bdc5eb0bd204f406696a8a6cb4d949be4b778e22650c37882ab03da1cb439884570d4517be5bb83c50bdd45562e391548bdf2ddc1fb878b0bde51d4a9691a90ed61d3c613921f0dc21ba46148be90e224deaa96c3f70f1654b4490923531164df43a7874d2a462b22a96c7910ed6486c3fb86b5245b4c8c58345ef96ee17bc1fb83bd235227322f7cb7707ee48b40c5878b0ed61d443a59475077a55cc2ee846f0b8a46a4800973303be03dc2f781692a5a30a2ab9d1a9182554b604697aea8eb1e449d383f696ef1e2c3a883f7245a062c5bb8791274e47ac5b28921246a4df49a58b44a45b1e2c9168b7707ee1e2c8f58921246a47a4a34cb3331162a32916d22d0ed60fdc2ba8a5f0f1646a4a348c2911fa2c22a34c3f7078a0d5ccd182b307ee069c1ee839b2b7a512a9bdc557182548b61fb878b3346069c3c8876b078a46a41ab8c27245a20f415983dd28ea1e44487911b077a1fe2916c76b197b1b843ec8c97921e446c91d4c2d8a92165252fc7930dc2199caed45ef8dc26114aea87d887ef1e2c3c2878919fa325c52f818b07ee2df43858cbd2acd0fde3c587850f1233f43c88c9714be062c2ba874b235230b41de87f91246249c4618805107e4b74330951919f2199c67d871105660f14b99811b197a17bc0d284d3015a0fdc3974cbd83522c32632c76b0e9622b4461853930f61ed252fc7890f162f246168c9714be629466a4a5fa45a1d442ee846f0b8a1e2c3c28bc90ea61d2c1ab8a5f09ea1c3cbd784c72ec602343998169136e625252fc78b0f121e1467e8c97179230b41ab922d16fa08a438587510bba4c5423785c5077a2c340ad879114be29743a9874d0e9633ec52d8c65124a248c49091b911be22b443a83850e8e51a41a181df04fa61140568cf90e2665cc2688cbd08324deaa34c3af301a373c07b831102d207440eb8093011a021ca3495730d7e1334278927d07cd51a652d892511a60a7c129871f29ba51a2916c7510bba11bc2e28bc90e961c5c1e2973301ee05a4049808d2459535e1e28357320d5106bc19256a697177498a4c99979230e2618c79129ae3dca60fc0cf10ad30566498c9f0cca3262604d6892c912fee333866319f92fae616936917e12cd615e8ab98d221cca33ed6270cf9273e5fd89cd1866273c60f8c090dda2cd43c39379268217245f58ab9182a05b48c1815d203a22fc2fa892728ae667a59ac9cd1866302437689cf183e2fec6138b3518625d0c3c08beb0fd6172460a93690ad665c259ac79117f6309c3bd89cd186630244e78c1f269617342e48beb182a619459a83b331914d2e4e68c3318121bb41d987f09813302455c4c2f85c63dca604cc2f0e06273c60f89cd18662feca968beb26963054230920127061e446048c310b1251029a5cc2f2a5a2fac4e78c1f139a30cc5fd85c92e624de46138415269554b638189cf183e27346198bfb2e8630c43c88f7331ba248c60a95b1181214342b7952c939f634c4e759879ee664ce26b9166939f27346198bfb139e64cacb8c9cd32e164ce5fd89cd186617ac46488c51186446ca2b8b35330e30c43b887911ee61ec4c998c2eb30f2734619911f8f0251b288cd1832b2e523a5c9c16d3335273e2b58575288230c24e6d11f076e66445fd95f5183e44645f58777139a273c9da99a3077e30246188b3506c22e4c3cf89171232235440285eb0ad6520c3e487cd0e9a1d3c3a987830cc20cfc1a08c2703e2085c09491710dca188c90183fb2f46661c91786a0a23f6644afa8c1f17f6669c87299a9334630c45c9890f2466446c3fd86b30bc2447acd4cbfb2bea307c8228c090ada52ac86f59a7b3222fecafa8c1f334630c45c9890f2236669a88fd11f1829669ea2b83c51669668e3bb85750f224ecacc8d5f531a6307aafad33f18122fec3cc93a7182a177488c8beb267e30245fd8799274e30549c0c5c7221d4cfe88c8beb2b6230545fd92631242515c59a9929185e1b843819991100d44665fd937d121e48cc88c918318294b7e046933ea23344649c0938908ee44f467a980d081e4b7c2ed851517f64e146e794f6a703302488c8bfb26fa243c88d85dd27021e6491d8c2f09ea440a9c0d1190bba30245fd937d121e446c4e689cf09a64e042b5856f186257d4cd08c2ea703134c88c85dd08de2fec604850d26fa243c88d8915115a1e643fa85370dfe4e029c5c44b085d44665fd937d1232201448a88a30eee307c9c58c090a1a456c2b6852509ae100c6178c270e1e668c3758c310f2a44629c5c7d72715634e0d48ab8a7f307c411c8294a71711dcc695327811a05a298bc2bd313544de374873f0e6e4c9c98b48cb919644dc9fc87fb117e1cdc354938aa677057499d59a58b4205740b69018adbb115cb6e59a387f6100c31c8c26b3431e6491d599f91c62cd2ccec78333330d843d087c8b32f1e443fa59938766465acb8d44118652e4eaaf93bd0dc2309c617869117264fcc55c555987f2113caac56058ff6498c490552d8ee2228c46185252b921ec41fd9971184d4b7e5fd858918621e4496f8beb2b62173460a93a718654b7e2c48c31333217fc3008bfb0b0e162c2b592df182a1724ccb52df8f221dc42b589cd139e143cc328b3527824da496f87111866309c1fd86ed0f0e5814cc9952cb333) (q (ReplayFast.packedGroup 6 0x46f467986730e060fdc1868c6d09ae0ef43fd8925124e2354402928b0bd251d42b68cc6861b1e144ad8789237a33cc186867308d22c641de87030f0a1e2492881a92792178466352518ea217140ac9250a4c70d5c1ef52518ff6249c402883f0f0a1e243a8874b03524f240d085eb2ba2331a8dec3f7277a19cc381890f22361fec1de91e919b347ac3c289cf28ae5a2459c430d8ce61c0c1fb86df061a1e143c48cdf2abe243c88d8cd90ff5256e186878512b61e2466f86730e060fdc8de98ab0ff546f63c4830d0f0a256c66f83f731563366186878523d63364a2b83bd16d20c0c60c495b92b619ca5bdc40321d9256e38183f70f161e143c487510e96256c492892111aa48d42ee9315277a31b4201928b0cc2198c68187130cb226b4879495b8fea1e643c287890ea211bc2ee85c502b2256ccb98cc715da5a249698c2716bd256e8f583f70f0a1e2468193bd1792243cafa916928b519ce4ad890f223619ca4adc7850f122dec68246738f0a47aca2b91bc861b1e144ad964f061a327c6779261274e330c3cb9263107a2484915945717090c36b2783f70ce64ef418689168ce71e14b2783f70ed64ec463c93bd121e446c8f58c9b2456515c5ab430d8f0a256cb279261274e498c3cb8921061a32cc675922b28ae2dca186c8d311aa513cb27895b07ee1c0c93189210ff60edc372880707ee4ef448a88a30a1e16843c482df0ed61d2c1ab9733061a479c33992512f06174c6e790bd20be3e3c2f3985131c55e0e0a29442a4a3174c852430d87ee1b942d087890ed60a7c38d83df07ca188c18681a70ba63e3c2919250a89f593c381926312421fec1db88c707ee1b9439085ed053e069ca27564f8f0a1e2462b98a5194543d64d690f4a8eb198433194671a0549863cc93a692b71e143c4926112b6328c5e48c3928ea340c3cb8163077a627c3fb54758f0a256c3c48bc918724984b4494351712331c3cc83bb0fee51964908875241644524adc95b0f0a5194a1a8bc917fe2734a34c797274d51963c292d30f324e9c5e48bfea86b1c4c3c587850ea21d2c2ef95cb085a161c9c952d38f0a2f2460652618f0a1c1c381870b237b33fcb448b8492b762941ba83f70dca16843c2876b0e9e1d348de8c452a462b7cb278b570776256a8dec76b265e243c88d916928b9325e38187fa992b46a45ff4c57a3d230e25bdd3bd07ed262e8de955e8fbb4a2c6b787da8a0321d491a943507010fde3c285010f160fdc487911b23d230ac1de921b19ee5a243ee8b7a87ef1e14280878b23d230ac64a83f731162c2a3eec7850a021e2c8f48c2b192a0fdc6138b0a8a0314043c587dd23d22fe23eec7dd0a021e2c4c547dd8a021e2c62b8b5304521f741fb876b15b20e843ed890f22d22d161dc83808fbb14043c58c5716a60fdc35491e917f21e441dd87f7124248d45a283f70ed61f72648c9151186245c46f87930ed61d4c3a58649303e1eca62bc78b07ee14043b5874f0e9a5a246488c570dd2548c61f4c57a3522fe43c883bd0e0e46a45fc9797168b0e8456c498b82b62b62280c3f70f2214042f7c6e1192e557a280d2610f220fdc62b818b274e17bc3c5874f25a61c344c5937d2f062d945a2850128d1262e3b5879118ae062c2ba891511861ed496e88a30d56246440292610f160b7ca32898b041e15d42f4844326f551963c88c570316245446192dd0cc254642f752d38f224e9c5bc8cd325a62454461984f25b94b4e9be995f18c549863c883f718ae062c2ba85ef0f161dac3a5870b077e53543fb92dd124a24844938661237248d4402955f0d5e1b7437099a30bd206a426992d31611315e62b890f22361e443fc97830f1649841de8bc91665498662b890f22365192916c46f0b89315ebc1879107ee17bc3c5876b312a315c916926131164e9c6095261956e2a34579870b077651d4c88522d87ee1e2c3b593bb072e0edc0ac86fd0fb21aa437087f7124249849168cd298af4df49d38c56b12b2f243c583f72f064df4c4a8751269562565f48ac9184e2d12181c3c722820c0c7ed587bb1d6248abc1c5ef2d130d5cb24c3c51fb5589e226821d0d4d55ce48a87d8aa5b1b84aaf540f88d2171295ac49f0bb148b638682bd32f13f6e3a9874b30453346a3f86370d3d309e385822907760e847ed988a8c97011c022864a8d5700cc01b852c8bdf47a42f783f70f161aac61387910e160eec3fb8921246a622c58346ab8bde0fdc3c5876b19a21aac0c5857514be0efc2b395728d573344355922d0bde0fdc3c5876b077e438c90f85c70dd22fa2668c5ef0f261aac91683f70f161dac3a883bb2436248c49088c3246a4df4c459627031615d496e955f2896297c3da86dd07360d241ef92b5057a318a355c5ef07ee1e2c3558cd118260eec90d892115e648d4c4546ab87ee1e2ca07876b0f160fdc2f786ab077654b2355c50f184e1e4438583bb0d5651d6a3a87f6a45b48b40c583f7076e17bc3c5876b0f221c2c3fb94d512424b7491a866127d6557c36e86e12ae6622c95a8c630e1e4a8a95ac661256a2c22ab9cbe92f0a30a2916c3b707ee1e2c3a89573245a273c90d8921246a4df49a58be8a45b0edc2f783f70f161dac114922d2ae60edc1fb878b0ea2486c490923526fa622cb13d34b159155ce1db85ef07ee1e2c3b5940f045262949918af2aa5b) (ReplayFast.packedGroup 6 0x46c5c394012976331405784e50bbe13ac8804b77934e1e241fb8303090a06940c583bd2ada299c49188ad06ae1e443a9874b2d1250d45c38cc5045246d49359400945b1e241fb8303090a06940c589a7077a1e443c587510e9615ac2b78a2d2ada33145338925286a237c68097f50e0e191c20c8a6b8bbe157a533c3030f221e243fb945f0e0e2e1cb448d00945b269c18184850ade1e243b582df07ee06940c583bd06f233143c887f9124a248c46f88c3286a34049b0934d124e20fc49288d50ade331453a8a710af21ebc8c8928b10de31ac92195b10196030466e816303450de63c8870330ae5eacab083790416464406797b310de21841524a178f161e14b448a13878a2dda4d3c3bd06061e441fb86e50ed65062355c5790af6307a29ec3030ade143463244858ed60fdc18184850a7a0ef43c886e5283114f6181848507ee2f24355853d17f91aaec558f728a7b2f240d2995717ed12163c48bc918020ef41818a13142e1e441fb82df0ed6121465081e12ada5eacab081410882307a242c789034a655c647430d8e061c2c5aa41e18f223dcca5c95c8835b43840cb8f18834b2f241fb830d124248d49de8485061a248443a8923118622b4492878918021aac0d28c9d0e2608a41de83030f221e243a581ad0cc2196c32c81df08322414a338c7b0ae214f429b8199224906b611483bd0f12284c50b83030f220b7c3b587b30f6205042be81ad03be46d4482820b015e269a0d6c789060615c463d874b085a197a0d2c30d124a248c4618927107e12143c48c010d560ef45098a1711be0c0c3c883f705be1dac3a9874b0cca63d49b094bd0f62077c0f08349028210dc1a1811b069e21bc92181ad015e0692355c78911be0c0c1fb87530e962d643558c9d31ea4d840ef8349078a0cfa355c7892d122d62242c30d124e2014490923512460fdca3a84850d55267ea8c8b608d570c0c1fb88c30f224b7433b86650cea1dac2ba87b511461e2416f8a2d0d564decb44899e945b0c0c2ba878905be28b2242c3f706060c3449188c30f224b7433285752b92179424287130e1e5572242c30307ee0c3449188c30f224b7433b86650cea1dac2ba87b5124248d4a3a8927100a1e2416f8485145b29ac533937a890b1d2c3c48303061a248c1fb8921246a51d43c888c30aea572496e86610cca121433b86750ed61ed4493880505be63ac32d81df120a0104a338a2d26f512164e78c370e1a63aca338c0e861b0c0c3c891eb0fea1fe4a2b86a90dfe0ef44e783030e96117c186968916550c3618689152abd117e3c4968916750c364e788c331d64b74330951930790c0e181845f11fa3362181d4d108be0fdc18692e1121e446c3c291eb090a0c0c5884485861a57441fb845f090a4b82ae8c45f07ee0c349709597921e56468b4911b077a29f266ccbc90f0a33645ff430d861a534622f83f70dca5344aaf890f22362f243c28cd9077a1fec3858a92a6231e645764cd988be0fdc372955f090b243c88d8cd8861b117c186871107ee1b94a68955f122e224c46a839b0f0a1d3c3a682b30de25e8c118845d2a2e09a498881c7159e5edc2429958a9a31e1456f54a3a39e1feaa3ac6e52abd516e2b694a2a89f0eec3fd544987422c0aa11cb03184e2dca9b9c16d29e608d413452538b8a17dc2e1518191aa1bc415e83af26e5328e06d94f299330ef41c04c95857a51249694c57885a65bc9db94a10252488253ec7fb0ff21ad492945a98742460222fc7850f1232545c4845f0776315a22fc7890f0a32643c48785192a2e2453e8cc70f32517c22f85a919be248c4518ca32846171c58c8cf303524f22a11c30d09da11a437787890f0a328c3b587512262126c67983fb112916a63c48785192a2e2465185a928462c6253ec7890f0a1e2c18685a9192a117c5c48ca31632508c53e8cdea847056ca1288c1117e2474493915127631d04a2f4a7dab62618a22fc7850f1232545c4870b0b52328c53e8a79061a0fdc309878b05be1dac63686e7302a337c237845f198e44f467a85d909ea5ebc9c4997332624d9c03884638d461cca22fc6130f321434a2f89251246235428988f5291e4a2c231845f04121ffa44ac50d11294e6628784030a554b4e37897590e6132563a6874f2a461e143c483f7194616a4636830d14fa29e438c876b0e9e1d3433e8cdf08de5e8a44ac56d0a4919f6230850f0dce100c309911923064da445e88bb11aa224c35e88a32516120423f87070a56082422180c9027619f22d4c3af061a1e243c285a917120aac3a6874f2f461c443788ca3192a337c28786bb0d5e089c1fb876b04ca09a40e38099112a31b424297670cc2168cacb8624912b100c44a948e8b531e143c4822918720e5c0ac8ca3192a337c28786bb0b5222fc4939456992b1e243c28c570e9a1d3c18687890f0a08a45c497a308ea0aacc5386f10e22089c3c58c950616534413380ab03da07dc03980dd0d465d9a64ac7890f0a0c34113822917121d3c378874d2f46328c1fb98a718da100c15586bb0d5e545c13481c701325644a11484f909e21ba186c785061a3254928d1e917fd325664a8785061a327c38183f70f12328c372876b15be46f61d0815b2f2e1d049cc4c958f0a0c341de83bf192a2d5a4adc3bf170919ce20c866311ed0c363c28789237a315c3c2895b0f12))))) (q (q (q (ReplayFast.packedGroup 6 0x1fec3fc921b0e161e6467f8b852456330a5b9c511327e518c1c289212f712c0e232985890b347a461183bd24d6333442c8cf316e6172c9518b0323d2308c9ee913f22012dce6598bcb23d2308c1638b03073a2dcc1be891d125233625b9c85919e647a4611822916e60ecc62f48fba43647dc47d4c5f98be33bc155871110b233cca168b0323d2308c6598bcb073a0b1c376992b2a2e32340e3831b0efe041c64a82f710ce5392659c85919e6317c17c8cee98bf317c371870310b233cc58191e9184650fc92f8ceb073a2f2c659892511aa3392659c85919e649ac66691db0f32633c659525fa4d6333442c8cf30df650fc8f48c23044e08a4c138b7299d72c0c9358ccd10b233cc646925f114e47a4611925529ce233c22e990d16e633945e582c70efe041ca7187490e7e1e5c659852919d614542f0993899cb323405797452b76071ca478ce4a7271124217537b858e1de44395263875e498a3a4c50d0f321d229b0c1f529914a9628793aea547544c5e552718c266392935d1e91846497c45f8b0331de32325a2c2291689490612d8640a303186430b86a2a20347a461183bd19b1216658191e9184644043748c5f0dca33948c08bcb073e185c42c8cef24822dccc5385ab199949068f48c23184e32328c0d1e91846388ca118c8ca20347a46119449220135be9be8d6f291d440692091810e0e33ac3858b7310b233bcc358ce50eea44028c0d1e9184646ec1148b732302243c88d921b2a9633aa8ddd1bb24d61cec952526b8fee1cdc8dd48598dc247a4611926b17965ca41cf8779121e216488d8b732a9633ac1de921aa4d756ec37091e9184633943ba8b0307422164a6b8b72a3034604581525fa3d2308c1de892719b149068f483bd184546d637087daa3230b1cad45181a3d2308cc458c8ca2ab1e643fb51259f76064c7825101a74233663fd87f923d61c2c3cc8ceb16e648ac6594c958f1e1e5cab88cea87571ba49bf439787560e5c16794212ffa506a633c0870059319637294b498671f4cc154c1f878a0a5499c812706be0cf243ec7470e7e0eec43e925c96ef5dfcc8b978d0fb52dae057803d00760c5a32dc65f2c4e196a42fc1a9292121367808fb9032640da002c205054a217c426880d000a072a533c04524e128b61d08ad4942f1e5492f47ff8de25e423c5d59525151e2694588d5120e15d496e873f26691e163c995d68cef47a40b6467588d2171c24d46238a1e4cd21fbc3f7251515ee1dc93968a7b1bc4951453b8db2126a28fd09b0c4241a2289c56f0f2a2292242c1a927591206a8c89ce88ff0efc1de8b3a87fb1e441fe405d80ba486a22fc40326fa4e749e543fdaf3257221fbcd6f26f90e0608d853a86071c3c263422b8dca248491a955e834b48cc9d4405d80ba2e7a0d1c575031502be8f481a5034602bc242878907fa2484905942502ba2afa0d2c76b0f120fdc1818485034a062c05781a304562f2461b8c1b1ee619bc0f0851f18622494491856f0e8e23544518c0f2b3a56c45f8422b834602bc18187910f1247a460d8381090a0fdc3c481a3015e08ac5f8876b23022492115c303034a12140c585c704550ff60d180af0f120c0c3c88381a3d6517c22f8c3284570c0c0d2848503161d4489841a3860602bc0d28485031608ac0d191e92be9068e18183f70dca1e443b581a3076e5062185c427098d068e8f581a3124508b65f695b1181508aeb44822b23d20c0c1fb86e5015e0694242818b0f221dac9de9419122a243c1db853d22361fd43859973165908ae24283030f224e9c05783f7277a243c88d87f50e1647a459741a39186237418183f70ea61d2cc7a981f26c102be05783030f220fdc1de81a3282e4b820d1c3bd0346522418141a38606144c1de857b02b602bc1ba81a5090a062c1fb82df0ed624944918921124e235444988df114621d441f838111720dfc11386af0d7608b4115874707fa19d433b830b0806523c2959841090211fc0e581050192060400188090082068a185c3f70606199433787890ed61e14185862316962e1c27f8c948c470c0c1fb866f0f161e24b448a172fe90ff6181837507ee0b7c3b5928b0c46189401b83fd038e1e1432598f503fa1ffa3c2c7890ea20d5c3c28b6b16961bf41d7826b22aa029c18889a781e205a23c2c7892d12319c15486fd075e09922bdc3030f220fdc3c4874b152a0f14b4490011626077c33287070c9247dc3fb4513815e0c0c0d2848503161e441fb87890ea21c2c11483bb0fee24944908875246a0e040ac92e102b6603c8aa8ad10a261174ca84537827a06c4920834e86f311bcbd7411d86ae0f9a057c11d057a02ba08ec303034a12140c59955015f0fdc1818485015e15ec0f08303090a02bc2bd8789034a062c4d383bd14ce2ddc4919435115a331408e9400815f1e241fb8303090a06940c589a7077a1e443c5878505be1dac3a9874b145a02bc1bc835714ce249449188d5115a2ddcb449435170e3314a00850d0a6e046c20c834303be2414056871327261964278866109964a2c2328c6a96ef299c49188c306061e443c587890ed65fd43d840af945a1e241fb8303090a06940c589a7077a1e443c587850ed61d4c3a5956d14e20d5c5338925124623548dc88df115a230c5bb869d1a025fd4c7a8b9f0e0e191c3db81df18d608048008343078a) (q (ReplayFast.packedGroup 6 0x1d5c3a787cb335a38b472b961d298a0604c958e070f5e25a64b492949c0f5a4c7184e03b1ea66b47168e572c3a531430b965b1c0659547038e092d2626b47185693841e63d40c080c51c5a011c30b861b082a390623b917c9c0f63d47168e572c3a596c70196550302031401887570e9e1f2ccd694c5007e1d8c30c85e71c0e1ebc1079693336638bc023951d1012206441199b70ada65c4b148d3d00ca01e4a1c96970aca390466059b78d921b44a878d7d009650e426559b3b25638b2b49d8f5030238b472b961d018a5a4ccd9992b1c5d66ce04080310c2e186ca8e8819334e027a701d8f5018a00c4cd68e2d1cae587430b861b2c5210544d6807708ee53fcb49808102ee027c40c8e032a3a38c42f38e2e9c0766cc1078e02b02b140ca5a52458446491269fc09f2e3a020469f98151b3566d6688965d1a2966ce10782091c0e59746e94d9d9b3a05d46b059b19b3a05e470b59af827e04c46bf4de5808e01146f259ad827e04f470459ab83f6483c95e5691819a5a42cd4cda5031a3612b4bc7570eca186430e81f9051e0d025ebce4b2d2e38da5eac6170c3a4f8c0ee4bcf8c322f3c5eb981f0cde2f52cd3c4770829667ec3187570eca0d1a184c3092c5d666e1e694da97af18645eb8bceac83590442c59918e56594acbcd791144565c630b861b082a38f423b84972e3a3472cacc6170c326562bb4c4372ed1656639492f4b2a3391c29a8d808a571434295593f8e321a82c9cc6170c365992c98d63712b652a673194a91c8564ae30b89acada31b2430b86c10c321a74b688730b1eb63d472e591d828a51f2633c04b01ee319a2fcc5f932230384c83c153036d63d67168dc52c5201cc03b96ad1cad63be06c81b6b1cb03c4b1480770225634e3ab8763319f012c0278564a8130124a0458c989221762c55c4552cf5590630b86192c81627e07796aab12b00848c95815809260529c9c6190c364e4ac33c0d3036d319e30e861b0072319ac31c2130506483ac2ac081018e0272c28c9010f615a8609c96a0b09f0ebcb1758418dce563ac16c28726cd55c61a8884f0395556e3b2874f049e0c54a6f54d18d921b04ab8955b29a21cb2aadd55b0d824aac471982b842e505aaadc2b30eae1b2436987650d821d3c1b088e3078a0d0414c83e525d2035caad9651036d50d63ab874f286a1f1ac0fc6650cc6256a695d81f031a063c69554498eae185c30c874f28921f1ac0fcd71033234cac0ac03b0c3a186c04680f100595fd60c08d10af731b2436983d507920a52720ce411c5d370e6e18db4a98b531422284431c755316a628e4aac3b185c30d961c9c8339043228de69b8736bc3228dc2af235e4473157b38c32186c2f0842eaf3337542918d4e9a33346468f85231a115e466f686451c715e36b658112af070c04b0a576f9cc638b43108ddaac571decb154d539aa637e2b99c13f25295c563bd8788a5b34b646a5c18102ee352ab68c22123015a5636486c107aa1cb28e3c6d30d82471ab44c6d30d8209aab27c6c90d821cc2b15c6e50fb9589eb158d689adb0bfc1344d2f9ada34bc0c98d8aabeb085c0fc52d9a5b23532aadd27f0eae1d941a0833f028a1b2430b86c10c321cc4396845701c2085caad86a2abcf081c1058dcaa5f70acc97d55d7857a0f92ae9c3c505660f92ae8c3af07cd56a610580cb054d49be01e821924dd378e6e486211bc556763d791b2ab2b0c6c19f48ed8eae1d9430c861d068223b4a7455758da61b04133957185560ae4907556185da5502a89c035040e4a52a73c74f255137ce06585369aa7354c2918df2a9cb376c70782ed1ad1534610b920ea96b185c30c807300e21a82a54c71b1bfd52460039532a8931f2422c92f4a87303dcb4a54358eae185c30c874f0d3a085c3e4942388b21a82838c2eb05da41c2a10c3c507c9505e22b9180a8031b1c367872ca5f71c4497d53cb88aa4a342cf526d88aa49b29d7c18b10b14eb682f91090bce43fa9d4c6bf2edd4e863c8877103460694af3539d83461ed28abd4eb22ad4e5e28893c0a5471ba43b686672ba64cba94fc6990d3601ea943c4eb099149ae025925f9e363f440c9905ea49b1db452f51f7a3d6273a89cc70f009e0124232924ca2033ac4808817b1f11430e2258455098d32d6387846f0fa632d43974f838d0e6152755c3a3236934161d193f330ce0bda67fc03d2da133ce3c9957499b7012c027856899874a7c3e64c9f88064e7a47bc8f7139d323637e924698bf100c62f4c6984fe3a225edc3bd28be44fc92e4bcb8a6a3f4a5e3c0ab0de25af25c2c04f2e290e561208394962b430c75581871ef9256e64683bd1796248443a8b1518d22e144ad8cdb27ba2f1c5ed4c699a0a23f458a4b85993e330c6348b15170a249c402885e99df1decc164c358b2a44224adccf3162a256c61a815f19dd33ce4ad8c35117e249c5c2d1eb179633fc1dd954b1709256e4ad8bcb1242482c67783a702b248224adc95b074e4502677d425193d33ae07b949a99cb051ca3e4c69a3d230d442c8c6919b6629464f4585a50e161266cc70b237533361d991ec996750e49bf4c958df60eb411a94a90fe531a664a85c91a0a171c63486e927e22c548f48c3507421f6c487911b22d20e840ad83bd227132562ee910e991b47a461a4c5f820e3e0a2e7c5b10b9d308e0c78f089797) (ReplayFast.packedGroup 6 0x1b0424d96d31c7a030c6a041e580a6014405d86d10ec60794a79943f0bb2494c2eb48359aae589c5d58ba917664e5c5da41e591da026c0298051007202ec3ab86c90da21d8c3b2875d0c321d3c0f28049010a0154080943f017220d42e981b7245e16c40a98125260e131a41ac00107f61d5c36486d10d82186430d86750c0217dc0b69837098e10bc03c83a72ce9026e02987650e9e026cb2695b900a2014c04d964d0eae1d9412881d703ca5a5c1a1409b80a6014404d805503cf0f6c0f2d6791a72030c6fb409bacba014c02880bb0da600841eb83db1219014e42480bb00a6026c6db80c3019e34cc6d8982d333d026e028805310925d6c6dd405380a2212402980551a56362a029c0531092014401096711b75014e42480510ec61d946db80c3019e34cc6d8808500aa0944080809b109236b4c318daf0372014c05d82df03ca52da04dd61511d9015601c861d0c365022028cd29018e313c65b8d3d2c724e4c0288df51af2031c6fc8535109236c405d8869018e00041fd8d5315a6026c261405191da34a405e884900a2618c1ed8d3280a323b469e8d27196e58e49c9884900a2015402980011a9e0f6c6dc8daf1b8636d41f58535083e20d4447800d03cd353e476884907b635c26a4c0010c2e5e6429181a31aca35243108cba9a7b34a406380c9109236dc4b48df6996f313c05d9907196d347e36486c1253e1cb265bc8491b89313e6948849189e32dc30285ff1b7532de0648e42989f1d5c3b18c4f0bbe158a627cd291092347c69e8cb71a9e313c6b886031b01353e6dc86031c8d32de00083fb0da21b0425186031b89313e2f280c7017a212402880550002185c30c8d451a6636c46da8d2730c60fac29a8dc3083e313c65b8889080622bc2bf4d458c06395a69ecd29019221246db8e3d0bee38fa68fcd29017a03249c98d3d098238fa683c14b2d5925a61ed88ec9093031442480bf1a0e59ac25a8d22909325a406680bb1a3e5a4412a8049010a618c7098de7109235146cc8d37032238826a2c2511ba65844b438d5c9093033468f896904a2374cb4898631bce06e40428d4483cb07944244d459092014c05d81e49a7f000c435834e9a3f02fc6a28d1f2eb612d47294d1f810a12d468f4d37850e02e268fc9690176347c6d04d2788ae656268fc19101720a1c7124d0b87d6106a4b4c0cb1bfd1ffe30b861d03f608140ee8dd6813f205c4119491013d138606581b080af10d4921400b821e208cb6a40019c5a5e4c71686170c365bccc7a86190c3a25a400081fb09c2015c725800b041a08241018df91bd2094469387ff03f1015e7168e570c2e186cb3280569453377412892bc80af0004514820309c225a47168e572c3a63d46858de70bce015a685d8f509c20004514820912d207ec1068d1f1a4e0ca46854d27acae093cbfa8d4e9a3f1b4c3608dcb1ada590a685c6190c3a07e419198f50ffe37440ca8d748fff093cb4687ff2c31015e02b8ddd1aee06346c88193032a34dc68e8de080af015c02983291aa2344c95e964305be060468f4a2989c2000402b805312d238b472b961d31ea596c6b28d0b2c860b7c17f8e1b030628a46938d1faa065b5268ec0d53059342ec7a92bd06460ca471481951b091386000896931ea59740a692bd29fe0ca4cd4965d257a0ca41048d75031a363a005ce4b04123752000c96931ea0004005814d29fe366c0c68dcf1afd002e00099b31c62002cc7a8e2d1cae587471d80cd1c96185c30d96851abe00cca8e8845082a125c2708d1e801738b472b961d31ea069cb0f40019c5a395cb0e98f51a1663d400089691c5a395cb0e94c53366346c09f86170c3634fc019880900b6205c4118891082a38b472b961d336663d42f38e2f08ee125c68e8181013e001c00595330ada106a69fd8f50002179c4b48e2d1cae5874a6299b31a3604fc1a486170c365954b32814d082a382469f8d1d08ee202440b8d54800338b430b861b334e395c716961d298a25a4cd9800089c363d40c081b08003346cc7a813f069238b4b0e803f0c2e186cb14841500ca01dc24b966b1a7e202402d8817113613847178d1d1aaa38246cc8181013e5c740008d3d0a6a50e46be4d5582ee5b8269fc033006a00c4cda8d089a3737941948d7a9a1702ecb48966b010a5bb2514ce2d3272395a4b4ce2d1cae185c30d8d3f12d228a4b328d26945338b472b8d3f12d21d5c3a787cb31ea66b4b0e94c50c2e186c20a89ad08ee125c68d8d1f1a3a345402387af0bce03345148dcf1a1200ccbf24a299a36011c68f87570ec6159468585351452160a69fc7570da61d9436086190c3a34fc106820f0412080c6f88dcd1bbe093caad8dcf233534fe706820b040e37f46ec955b1b9e23b24b4ce0331ea66b47168e572c3a53144b48d3f31ea03140188e2d0c2e26b4b898e369a7f63d4716818102ee3594c728da492d363d471689691a7e06040bb8d5531ca364a69fce2d1cae58744b48e0331ea031401899ad298a64acb898e0492d3380cc7a80c500621d5c3a787cb335a38b472b961d298a185c30d8e0712d2357cb148415135a01dc23b8e3129fe54746cd881902ee34fa4b4d8f5018a00c4716861712d205dc4d6961d0c2e186cb14841500ee11dc70497e5008e35ec6e78d5a9c133574a7f8d9892d31ebc4b498f49c0f380cc7a80c50062))) (q (ReplayFast.packedGroup 6 0x1c0c38f4a69807a00fc6a44a618cc2198c5344a21921e446c8f5954b14424ac4cd08a609aaf19b450a8d570fba4a844d2877904624ac450587030dc21f6cae68917121e1e5c469911b140e35d43fd4d578fba4a844d2839b073e45044e14d458fba1c0c3838a3b25aa28da69cc03d007e4f445294a2f8eea4cba3eec7dd145e34e49588b6b14160e6c38186e12e4d34e66ab8d39145e1f743b68039007a351411892b10552274c13391b50dfa1bdc48b89bf3086272a6a2ca2f0fba1db43c88d791a8a35f638186e12b99351601c803d04624ac41548d4513e535e651787dd0eda1e4437483bd28311f765178039007a283c3bb823125622dac154895b0736099c37086fd0dee27dc52c87dd0cc6552c5324d75876e492a517c66d145e00e401e89f91adf08c4c814d6d8ce6268a51fc03b007a3d72517c66d1ade29ec50a8d750ade28bc2ef8d6d147e00540098d5702d244826bbc52321d935b653d8a15230622fc4938f731ad935d650a8a7b0ee21e4401e803f256229cc7b981e11246297446186f733021ec26b7ca7b142a4ebc0d199871adb4ac45394d5f80864d126aed1bf05aa48aca4c4a69aa3229a26adc6132511294e9588a529aaf0e9c5b54d5583323eaa6a9d02105de40ba6a8cfdd1dce3e8a6a7d3fb0b4935263c193d09a8b1bf41334d419cee3d0c0bb8f309a7b04f47b54d3987362daa699ca3714d22984370898a996f272c44789da8c7f198431f8a0499231dec99a4c4fa6ca461252fc1a314bd2f563d380af059a30ca5b5c2a93021225e370921e911f1e1cb8747cb859a0d5c5b5466d876619b23c4c3bd058e0e7cc8b4673815e0b34c68466d84621becb3f429d809a012436c86cd053919ae44b971c8c470fac02d88912a02106a295c217089a194c350442580f210940fc44e3aaa653bcb584381a95a02bcb6341e784260f4c19e41e5841637ca04dc1e7156a0e0455e84e3156214ac55f878701362abc55b913d03462acc9b481e5155914ae3118abb0e1e1dac33589210a5648d4330932f25662ab2335c381157a1e442718ab10fea47ac38589cf24562a02295c1e7156a0e0455e87910a55188e0f38ab507022af43c887030cd6273c33386228cd7138c55894670cc21c0c0f38ab507022af43c886238fea14ae49188c325ba2aba1c0c781157e1e0c55b8aaf28ea243c88d84e315620e044e7922b28ae2a02271c1e7156a138c2b68aae89c71e643b584e3157666844918921118648d43118abd03c21ec455b8667139e1c4c29546238f021e0c55f8aaf28ea2ada271c7990e1e138c55e87810f060e0455f8aaf156e273c286947523be3e0a271c7190f32079c55a80af152e24e449e876b0c46273c8f589231242249c4619235100a1ec43da86650cda19ac1a68ab70f0e2afc557932f22b6138ccd1462383ce1ea4387852f0a562adc31193bd157e026c61a46238f321dac3a98915121e230c88d87f50ff21c2c1db86228a571e643a58787157e2abcc758915124644a4aaf43818f021e0c55f8aaf156e08ac8f542e785da3de20f3c1e7157a1e0455f995715761e0c55b8aaf015e2a5c3b587510e960b9c9a58ab324c24ef455889170b1250342ef88df267e19cc2af42e7955a100c6b783f7265e19843318915139e228ca338ab10f32143429582e727dd079e557879103ce2adc3c38abf07024e9c559438183ce2adc3c38abf07022ac43c4876b2b6265cc2378aad267e1ba49978707243e245c1db88df0f962aec3338c908f9712ec38784f50cc2650426343818702079c55b43818ade14343c48791015e2a5c3b587530ea21d2c3c38abf24c22acc98a8aad265e245448788ad11864f0c88d97e3230a185435887f7069219844e783b71c2a0e041a047898f22079c55b8787157e4e9c2ee8ab283cf1ea4057861f03ce1e32311d7bf1501144e9308ab283cf56ac04dc09b156a1e0455e8aaf0f0e2adc3b5874b03ce2acc2e58aad0f121984332866f139e2aec38685130cb210b455841e7955e068c55a85a10ba20796287879103c2069455d88ff32c664d204dc781157a2abc3c38ab70b9217345598aad01364e542ef8ab081372abc3c38ab70b9a2ab420187e50f022af43a8874b03ca026c31181e721ea157a311caaf156e2ab420186650cde273c55d870d318a43ca04dc1e50fca1e0455e8aaf0f0e2adc3b5856b0c4617fc04d86650cde273cad08aba8c4707943c08abd0f0e2adc2ca91130cca130ea3389ce83cb1e045578787156e1dac3a8874b0cc2079c0f2856b08b2026cbbd8075029264dc35141e58f0e19840f38aaf015e1d443a5855f0ac626b40f241e78f022af45578787156e1dac558850d0ade4cd455685cd0b2a442a0f2d1712709026e2e485cd1566188c55640538bb2503c2e9405180a6026c6a2805300a202ecc83405183ce079404d805300a21d5c3b2874f2c724e4c2618e471c66654444782511a4e0c4c3e58e552c9a3524b1d488f80a6130c0f280bb0d821b4c13287650e9e21a418a8bd48987026cb1c939303ce0004029805104aa37ec7238e33018265446a096d308ee130c2918d6102960ebc98744c3898600020f3d43f00a2632404d41e580a6026c6a280bb3175026e02980510176026c44781e503ce00041fd87630da61d9436080552da60404c5d83d107ae19d45dac39102d9223e00083fb0da2) (q (ReplayFast.packedGroup 6 0xe9c38f89db11ce0eec92a493b802629ec009801714e6005449d893314b924ee00b8791002629cc00a803d007e1bdc9e986410c7a26ec3b5866123d2276c1dd852105d25ea2499c0132ada24b61dd88efa3d2276a439c7cb13751d260838a148ce70ba41758f5c8cdb00ec01e906d05de3dba290c2c729c5005e01c803d002e23c2173c6ed00d31e043f6401780260ecc3788069002e29ea034c013007200f403388ef13b5019e3c8839b002a004ca7182c7075e26ea00ac067002a004c4ce83b10ce6019e0098015133a25d403489930dda019c173892c80cf00544ba803b0a4225fc0338f7a8a43005400983b3133901a600a806912fd0b9e00a839b073a59fc11a897885cb0eccc084069802a25d400a8013133a223c4c486df0e061c643be803b007200f4035806d0766098c14f911f13321a9c03487910cde569c0ddc2e905cd01a600a8013133a223c4c486df0e321df4309803b007a00fc035806d13321a9c3c8866f2af618947ad9079119e14841724013837619b40094067820e24b2009c1bb08ca004c0dd87490e0601a41cd91b5122e234c49986e110e6019cc7089cb13861bf401c803d007e127c269871d0e4219843378663053e27644e682670f421b3c49d8659020e12c44be82752f2e1cfc3a0939f0c4234124bec03b007a00fc75f86211d8101a637e86e1007200f401f826330260a7c24f84d323ca4712033c8730f9601a4033806b00da26844d28c272c4124ce43987cb03761d2400986e10e0625f44d0863f073624ca4bec1bb1af21e0c43980130dc263844ec81bb00261e4437088730e921c0c499839b077e5e5a499c03f0dea00f431e86610072098c14f91e690e7005443987cb12e921ce00a897900265ca4487911b192e00541de89788fbb0ef48dd47498ed61ddc3ba8d79140919b601c803d046a0e9cb01422fa236325a0ddd1e9002a06ec4be89790f9625d41de82c7073e004c00a897f26fa243c88d87770dc2487c52d8749131a26644c08a69131249d41fb41bb80261b843e581bb077618fc92783a1126506ee11781bb138e0efc33646bd820e606a336c01313864df4487911b0eee1b8490f8a5b23b627344ec8799138a16241b087cd0cc21a0c1fb89ca8c7f0eec336422f80261b844df83bb0cda493c1cd8d6c8377004c38181bb0dc200f401f89251242234c91a952d13be135c9978a2f0e3a1dac31f41bb80261b8438180153342515c4be897f1302135c9be891711a61c74330801523d6519c4c6401393061f2c37881bb0dd2004c3ee8873045e1af497194c68d7b004c01c803d0d7921ce3ee81bb002a25d43bc86f10dd200e401e88ef057a4b8c4bc8267058e089c43947dd80261f720ddc0130f96260c0dd87dd802a00e401e897f07761af647789c283771bc400a86bd0dca26944bf8a050376281c90d892110ea11ec8f489c28d7b26943bc87dd277e1af23eec7d70f221f724c1c0131415216e11a967e8fbb1bc400b8a0e8cdb08a466c422f8ef22692009c7d7045e004c378801680271f2c00a866d00261e444cc89b50fba27dc9be890f22d211ec8f489d88fbb00e401f94468cdb248443a923526fa19b43e5801512fa268c23d91e9137d19b649092350dde4b8ca2540138026517c00a8039007e19b235ec015007200fca4b866da88e25f2009d45f26fa243c9198915114611dc3e58015133225d449681073036260400a892d0fae019c00997b10172260c89e846f2f5e176223dc3bb28a908be00a899323d2274c6138960837700f401f9974802b005401c803d1add005600a822f0cda355c3ee93a724c21e3c3cb93cf13d627944f783c506c206ea00ac01513d200546a287dd06c20f143d0822f146619b46ab937d121e446c8f587f5146e1e647ed9599143508be117866d002a355c01c803f08f6511c51d9261274e28943cb922b107911ee117866d1aae1f7435e9261274e4f3c23d879713e649644f746bd845e00549588a3a845f19b46ab952d121e446ccd0891711a61b84381822f0d7a198438e84d713ca47ac91589ee8d7b08bc3368d572a5a243c88d99a1002a47ac23d9467146e4f3c4f7447b8cda00546ab8a1b279e2792117c66d0bca00543eb8039007e08bc2e984a4845f1c5c3368d572a5a243c88d99a1122e234c370870309a61c84c0e829f0cc211ec3fd84b1076e0ef414c823b045d11ee33686e11aae54b448b88d3303a198448c8805121e446c3818719002a1f5c91d91eb0ff617b43c781910cb234ca117c9c528ce47da0ddc5891fb61f22041c3610f9900563368d570eee00548e2890f22361c0c5b583a72a9647ac3fd83bd139d005604180151aae4ac46ba4083a5421f7200ac66d1aae00e401e823125622dac1d799010dba1bf400a8083144a294c4b089f31362143464f40838cda2dac1cd8d570eee28848da4015807a020c1ba8039046264043628015002614542f081690b89020e51f8039007a08c49588b6b074e64044e986fd137e19b43818d570eee09bc01d8039007e1ba48e2891711a639fc7c38d6708f611f435e8721010606ec1178205018e216c1524a538fba34e43c18a528cdb355c3ee803b007200f401f806b00da19b495089bb12de041c11892b114d2552cc808a7314ba1a8437e8a6113f2100c7c24d7f815e0dac3e34d79807a00fc37a86409aeb26c408389609a93) (ReplayFast.packedGroup 6 0x48fc5068a6f30fa295a3f9c7f30eee28323f9d32f13ea126c1fd8895141917b614e804f009213242f1846f09961c4cbb689bb0fe617b44c38a47261a248491a885f238a293242fca1d261a249446a879910be29141da923f13520e6c29089c890bf198cab783fb093627b49458a028bdb1fcc14e804f009213242f1846f1376007c03289b123d624844939235100a47142f6849b131e28c44b9885f143117b614e89b123d6249c40285ed13ce250c42f89e293631fcc14e804f009213242f1846f09961c4c51199a1124248d44d891c514d926c6027804909920a742f1846f09961c4c51199a1124e20144dd801f00ca17b44f8849b131f263c3c384128fe70a7402780490992178c23784cb0e261dac39b87f3148e48ec4908927246a20144d88a6d131e17b44f849b1aa5a28223f9c29d009e012426485e308de5db44dd89b1130e1fcc526877714051fce39d87370ed61fcc1cd94e313930eb44e449b18e6e0a7491d8927100a26c44e685ed13cd273639b923b124248d43b5829d131e28c4a9689fc93631cdc91d8927100a018402f89b1036e013c02585ed139a250a2f6c4d70bd926c639b923b124e2014491876b131e1cec030805f036e26c4027804b139b06a48288fa90a6a17aa4d8c94930be25ca4c7c04f0092132414e932d0bc50a7600f898f00ca103c14e913d139a26c24e3c7810fe526c6030805f0092012c0db92c72cc2250c4d892c9138e403423e8e8a939b018402f8049009606a40db92c72591272e7e881991e35271e024804b031a27160c78ed2938706347e8490b82c651bc924429d931e44f4024804f146a27b414e8a490e1e132c4e58a4708c2242c4c383bf0e12248490589c70b4d242e36c82ab25f10a7689e8a350092013c4dd80610096019438189c50e2e5db414e83b71396291c3cb87f71216270c52649cb8f4661324e2d13d146a01344c389c52432291a4e2c79730ca280a4c7c04f0092119426587130dfe26ecbb69139227a263c51e89972aba28341df87091242482ca138964931f272c4e28a39131e2824a2b89212416509c4ae49c580ca0184027804b23d6248491a89c52a5a27344e18a40938b018402f8049009606dc96389c5129127368f5892124161e5c9d3850f31ba5094c63815912e6325449f49cb946a261c5238a03077e143c3848921241616944e3c15d12a526fe3c089be938b06a496449bf80c2013c0258065137d270ecc687eb137f1d2c3a898b493771afc36284ca936b1d2c3a885648bdb01240258fc71e26064c2f649b18092012c8258f0d03263f0a4d5c13f027a1ed24d2c04f00961454baa49a38092012c4d0cf1d241a3f4a4cec4eb267a13240689524933754b44ccd1cf3341264ec9a92a709da1bbc232870f0c36186400096f107f6132ca2395ff05563652198c3310ed10976124825d1319138e0dc84e2931b131425e86da931305f45e84317815e0c5a4c1c1472d4653f24c0c4c52e8d25fe34592ca92fb05fcc2a497980265b720e6d777001207324bad22f0b3925be03880792ec9106e018880d10022064444971d083611dc1f4840e92cf02ac12c96bc92c3011c2bb856d2e21255e04385b102d5212e07b884a927701cc03886a49267004c0d99268925b0cf4a1e8340925752c464b48ef8eda1ddc641488f8eda1de49094381829e0e02432c013312630ca42dc7950ae257223e7c08d0f9d1f2e0a080cf101d1ce613a827321151c8e77e8ef704e23c1a336cf7b03023aa2296c025300d149e37e8237014e099a28fc13b019a179c0c1899a85eb021cbf594f285cb14b439c852684f30f1c388823b0529089e37d81bb84c609a4036c1bf03b901ae009807b02de08843e340678026012c6a1403f8eee4d3cbea403d8d121caa01dc6d9093d00e63bc91c4805f1b84c7040178e1e13d42ee95b4802b0e6c2904013805e447c00987cb136a0ecc37d967f046a276400a839d12cd005600a802f223e004c1d986fb2cfe08d44ec83bb111e296400b895b0dbe1b3c1139811053e1f2c4da870b0a4244bc3c7879710f209e45324013805e004c1d486fb10b5004e01787cb0072004c14f82e480731e4400b801513a626c4290839d12c1004e017888f0f221f2c00a8013076600e465b89ab0a420e744ab403980d6005c036802f111e1ea43538791002a1c2c01d876f0dbe19bcab6871f2b4e0eec47589a110fe06ec312402f8f96004c4dd8013005e29ec17a801714e600543858039007a00fc336893314b6297449286f711a618f4330871f0e461b8c26991e913f2276c24f8067302500be017803b007a219428f8f5c90cb005400b866d002629cc8f489db225e1d2648e8929192d19b6009892c8a3f0bac1b0866c85eb00bc00980150e160a7cc08839b074e25bc4ed83bb04520b1c29092550e6e21943a482f6805f004c00b8a7312560054385803b005e00fc28f829f05420a8cc08839b074e0ebc4b789db13760eec1148067058e148492a8a7b0e6e21945348a5d142a041c17a8f871f0210041e692931ea521ce0bd8ff08a3f004c4398013002a147c11488ee8a3f004c00b8a73127629a452e86df007600fc28f897511ce35243108f8705de0bb486583d5216525d600a870b00260d848f489db07764954174866c8a3f004c00b8a73127629a452e86df002a1c2c01d803d007e3d94c08851f05de)))) (q (q (ReplayFast.packedGroup 6 0x51e4173955d2912256c3ce86ff309a1c2c35a87990e821cdc30c887b170e2d744ca89910fa21e04216946726c21a0c5bc91511c42391cae0830d0a3219f46ba86f9168d0b9e4f98b8105ce249c4c549f3993632745c082e7124e486c5c189cf04761c441e182b323520a54b6d831b13e5262e3fc87fb0f32262a64ec92710f6517264dc92728a52e061738927291224645c042e785ce56aa253c15f094d267e3cc949685cf267c88f82e6894f249c43d837f0e8e38b2173c9272912325c4ad899f193a0b9c90d8c7919361e8c71f83b30462129a71fc2e7124e522443d8b570e161fdc3a08b57287649425c0c7f90f322e024cfc9272902249ca44899f12322e0690d87f90ff61cdc354870b0fb238fa4cfc927192e24644cf8c9d0ff21fec39b86a90e161f645c0898b2456331264ec92729012e065c3925916c1267e49387fb124e2464354899f28ee1fe24cfc92724363274173c5e50b420b9c2e9498b8e161a1c92c899e85cf249c3fc87fb0e161e6475f8e771316325ca4482e71d5652240b18b809d5747a4755815f15da48ac5494e3f9c7e340a75fc9270ff2249c73b898b12323afc76087992912325c2f2921b2aba1fec38591e902c63aaa760c5e52436325caae87f90ff61e64385945119893afeb0286a92abd39de1cd8927192e522490d887b14fa1fe43fd87991d7e3b044e78e771c793afe3858c9724361794aae8ec11c43395459b498b8bca16842e9898b1c420ea475f4ec18bca16841d685d29d7f249ca44921b139e325c3fc87fb0f3238f472a8e77a5aa39da71ec70b165a2ce492c8b369317388449394891c7a522464b87f90ff61e64354870b131647a47558c0f24562cea755ceab16720b9c59b4eab9caa0b9c73bd22b181939569158c0a9c8f08fc12087d512b62d743c08d73229d38fe663922b171138f6493921b1c4217942d08e3d0ff61c0caae82e70ba538f649394531703486c4e7914117013886493887b28b2249c3fd44a78dda1fb405786191c421c348bd82bd2f86545c18d84a70cbd38b6bdd8d4e9c530504b544e2582060d2418a42118422611a710c7d10e1a1bb436d41ef83de1a2c9574e1b88ae1422709c7a50e26613490c842d28ce07d410b8c570ebe35cc23893b709a2115c06b808f00f63a24a9b8fdf0dea5c1262bd4672432085c0fa842d0f4a1c4cc268c570abe65bc09481491a0a37842684e0da332132a704c031006a00dc0198f591ce6125c7ab4e07810e05a26f9c7830d22647c9b78d330b2637ca702c6910975380e33092a892671bac2ef84f525724b3c34989332b3e34ca6fec79f305137e63e183e69bef0e8444a4df58b9256aa6f9c3730f9937a62e591729bcf07fc68fc2eb2a81004e0098d1e9bc3004c9364ddf80264f2a6eec013253d2e160098b849bb3004c8ab439980260e6260fc013183d315e0098c568e6b004c39a4dd7802665ea6eac0132839374e00997de9ba3004c9024dcb802653aa6e1c0132f6936d600999049b5f004c9824dad802660ca6d2c0132f9513ee00984fa9b43004c9464d9b802649f2168c01305a13666009974c82df004c0b74d9580265be26c9c0132d7d364600995f89b1f004c8bb4d85802657c26bcc0132bc135d600994dc9ae7004c9814d6f80264ce26b6c013246134d60098d349acf004c97f4d5d80264b9a6abc01325dd3516009929c9a87004c6b94d3980264a0a1b1c01306c50b7600982dc9a6f004c8a34d33802649a2685c013222d3416009922099b3004c9034cb78026480a64fc01323e5244e0098912992b004c8c4402d802600b203dc01300f52dce009917896d71f543e9816c94f71c2c51c4a77878205a2311c4330c4529ce1348237046a05a2537d4a3236929b6b4c87ec94d3004c22a91c894cf4c4c0cf81971f59028603f80bd10320282532c5e52741298636797c28b53057c2d44a5d8f3e662a52cc5df3295294e3bb932293d702bc4f54057808e015a0e6c205039925d60a98974813f031404f4a4d808e5da251fc39f26f528f63cc8b72947700d45334a398f3251022bdc7770af5277e36b89de946f1d7c1c04a358faa4f32519c145036d28c60a296ac945f1de4755487d8e1621f2512c77b273126ee3b789ba931303ac4c44a218866342a50dc0d51a6d28561e38d5c8a2f145cc6d4a0f85b261b2505c0af27b5282605793c4940f02bcba24313815e0c4a18cc0af06310c5605783148f1b02bc3c64a0580863f4a4fcc0af2a0d0bee3a6874f0ea21d2c17d49f7829a053c3e649f5878a0ab40f6829293e70af41d397ac93e302bc9b549ef84625f5a4f5c2cd2c8927a6ba9918e93cf1e4cad244678dde119a4f2c2ab3245278e3cc939a93bf1b1c9ba49db8e1e5d2a429d62910a527660d1996a93af1de4bc749d38d8a635a4e6c6eb22b127263b7957a938f1e44bd449bb8f225eaa4d8c01308b2088494149a9ad465832318c0af0c61015e0668056932f418487281971e39263eae09834930f0e84c79485f8e1e13b437784690fa6172c89e988909360fec000954d099646644d6988504aa48fa3f9d23510ea0b1cab486af06f91c2637c91948bdb1dfca52429d8092013c26489bb053a178c23784cb2eda1c3c38985ed1492265c513955d077e1c2449189211146230c43a92350fe629dc42f839b12ca22541d489d6912b056c5a2485f938e) (q (ReplayFast.packedGroup 6 0x46c609e91b0a737008c0ee5281a68e542c940408b811602aa9ccc24704b21b6a9cac6c10da609a29c9d73b01554dee36293e8a6d71afcc545365a6d64d947a648f38ee623ccc28536bb00206140c18e7aa6cb5ffc74b4f238e324d92764cf231d914d96b239616a63709249eb520f835240aa7d9c2ed14753e8637e84a09f330394b644f438dbe1dbcad995c89e43097cb8c4d538d8a612a67ccd531e7a3d041748f4297f72fecbf98cf89deb1de48da4e91808e01140208ef49cf3008c7cc4333806600dc0188e78863f0ccca85936a85330c7c3b486d3053139ce7488e729da3011c7684ec99f423c840998f409d2b34142634e9181963a42739ce91019e031c74a4cf7806600d40188e728cf3112c98d42998532483a334c6710cf219a467b4d519d9235427ccc02702e514ee363853a993f040464f4edd9dba064c7cc4f95806e03349b24efb80863eca765c0cb1df535466a88ecb1db2067c7ca4eeb9dd63bea9bac18d032a400a791c1371e453bae0678eeaa6df010403f803125314dae30e8768a6cb10ec94a532385d64c8a7d9c047008a3eca811c04d042601ea6a9cd5305d60bb4811534f9dfe3fc40cc8fb6a69740b477f81931f6d4cfe816818d1f6d299e5338f0b208a064c7e053058066599a8c7c20f260934f69068d3ca0574cfc42c4fa1827204dc0978fa09dcb209c40d96f49d9b01248c74ec99d963b340cb81951d913a7674e9105087243da74ec443086a43f2748ce91018a033474e4e919d2203248154e679cce3b9405e8e90a68b3fa477881991f5935fe3d08d7e9e4704f40988f229df7533ca668efaa67f199cc78400b826e002a733c0c5017e399a99cc6c30daa128299ad01120ae06347e45323827254f41aa4eeb81823baa98ac48d2d6d3b460208ed09ccb03040638e64a62703a4090530d9faa064c78f4f2783263c9a983c1931d014c16222967280fb01f4b11410f827254fc08753038dde65fa97fc1490b394be629a8a22a5df1d843aa8340a5cf054cb7252e387b60944189529788764a5a965c7d30bc5221e21d83eb110d4af636086d1093d4ace0779192a56345c4057833085fb02bc17e8768a55f421c0ff9092a0d70bac177906aa5431b6c2dd9804a53f04f4a89529d82922e12949c20f30b54a3610397029b5f0b546d74a658a1e29927cbd3af19153b6e28789f291f335040c288f89d271e8c2b24e7182fa05fc7384d419d263502766cf971fba064c76d4ecb9d9a06740c8819b1d953b366a8818f031a3b32198c54306613b560bb81751cfd35569468d55031a3b52946cfe71aaa3bba7d8c1ff04163ec2944d0ff1d6e11f487848a9840e082c834487390e63a7a358c6b111514a0e22785088f0b199c3c2490b88c2242a93ec589257d49d605786190f4a5432936c15101c225e2934c23124a149563338530a4a3185c37b86daa463447c42c522181e252726f0c0491bc10026004809ca427113ca94520d827604fc0a08f40a40f1b4436484caa40b008405c4cb7811a024c14c4633806659a21f9c1bd050a01342298633324e32dc1f95203aa9e57728f9c1530b2d35560c78d54a3cb6684a08945aa3bf15ac3308c90a15f15b4c9999a0a0eb4f7489f91549efb41d485782ed1ef932fe90d8cbea393046c964818d03263b7a32fc4ad0966197a8cdc5e71f11463e06a807a9823463c55a815d1821463e0ad816315e142de81b90b90bce42da8c4d21b191145e60ad915ea2ef034c06a83e4a2b711948acc7130995455e025804d0679454646285eaa29f48ac4e75147809a085c03d51299f2205d48305117b03a08bc47344a782be0e74bc384a6a1eb4c842e850ed830e06147a750d189ee13c403d50b3aa56440a3bdc77b0c4942ae7538f77030240f2845d0c91eee148c8684893880622f445d88931146522c0c38a24a0f3010c0749344a0df3fc4808871b203d41b60af8c5ca0a3326c4e7504b82b606223bec77d058e1b9c9458403119e563c8b486bb06f940860af89f2899f220c267500d88664aea0b8d6c92d9605c27efcfe71f3a064c7704fdb80f201d42cb48d78806235c45382e48b47168c23085a502ba2ab27e3c28d09561b6a7e1c3bf16353e8e1bd88f49f0b1e64a0c4f8389ae52c27bcc39d0a413dae83790ab05da3dc27adc1071f1e52b48844f598352559a7abc921246a4fca465c3bd02c6232a798c1b503663cc46ee85910c0a1cd2798c1b5036636146ee85052be53c4e10592948c8f0b341ad83168a631e5446e88c3288a191c29887b09e1b0ea42e891729dfb1dc49ce48b788c2135c45b4ef78ede21fc46186250f66071c1a48312916f05740d488b70b4d2336c0f88cd2add3b9e2e483b49d8301dc9ef4ebf843a088c18b4eabab8e66826adc2c71ab539de2b88a170cce22625bfc7070e062dfa723c7a70f4a466271fc21f0436098a716c0eb2ac138860748bd0993b5af4b8b47f3873e1fca64dc5150bc2315a4d5d11b1ee5226606687b50f6226ac44c46b18d661ac4a174b818d8a1b3424496bd2dd1221eb71847d110d2de630b87830ed127ce9d182e6932b630c173499185ce1fe43fd88bf28f5205637b881493170b34189467d8776525a173c9270ff2249c17387fa861b1e7434187830f8d0b9e359830d0bca249c90d8c9728f20b9caae870b0f3228544858e20861b1794493921b192e) (ReplayFast.packedGroup 6 0x62423f4c79f0ba217642f087d30a2a1e043f485692a22507c25798feaaa74f6c0d68e272a014f6eaa993db268b537425a9344aaa706b42c687192822554c0c681931dc6035c25a84b70a124dd46d1848f2931554e7cf818f299a12d476b4301860252b2713c79f0b621504b7b87812ac1359e2a1854d07f2554a676ce271b81270e6128bcd2c2633b20d6ce57035909b62a28e38835b06b46b389c308b209b24e1d10f1ace06b4bbd815507ca270c89e93d8938715244e150e781b2641a33dc67b21cd196632c8f22a6273f5478f8199203d41fe83f82ed1f21359e77481ad08aa167c0a9815507ca052489e93d929ba12d44e24821904220b64169312835b359caf885490a9a56e43e183e5035a163c0db80d3099157c66b395b90f860f942c781b701a657868718fd1033e3c6aa08d4112b8f1524a804d67a27a359aadcc1ad1dd1359e1e6911f035a1e7c6b387bd1cb20cc49ec89c2ab6b372c1a053afa75e2b5a537c70314dd19ae21a866aa9171d5ca454d3d826e34f26aac1591aa94a3609c928c813f060404f41e786ba079aaa3c12f2a8d4b2607e92c8a73b4e74a8b5313825e4c4aad9c14b31dd2e0636a8b809bfb16246fe4a378eb228da40ac6971029145e2368516883702f420d55a584626402002c035000946f61de91bcab4300ccc9e559f8e2264826d2c3c71b4956660a796c094bf1dc452f466b819219aa3c4c7790f1155c61039570a5471c049514dad815e36b26e9c7a31ba506b672b81ad2af7152488741ada27a1e7c2c7931d035a12d425885690a3255ea0d6c58f263a44f43cf89c5035a05b43e0958f870e0f920d6c9c502da55841c385410359389e71381911b4555eea4d93d6aadf409c7da81931df11d261de8748835b06b482e4eeb9dd6437252ec32114b93e9e9c68fa6aac3507c0b655538096150c6ec553f8ece0d023a4c74906fd54f63e8838089a31b2c36a84d09923143c64855378f061a5c3e35533a032417c0c78f1aaa57371c6c481931a8d5496791930caa2f1b4436484cca83f1f54a0f53d1b012549436193d09f4f3b247a9903720ae3e9c82980330416033c21a91b2aa273f44871819b20313b960648ee4aa0f1194b9d5501a206548485354efad025b4ca75c4653219478e8ed91e31a91323664696d2a0771afc36382949d872c143708ec29fcb40ec7f28f4d02f23cda7f2d03b03063f9281dcf75207605d47fd4eb5a02e3e340ba905c9c333ad480b817720b9367e70c81791b3d487670393649edb04dc7b6481583b2205276fc03324393b0e5458b05156a63845504e699d8639a40bd8ede921b008c0e1890c9c1b1194a928e0d09494f5e9eb905ca9bb533483054cf81ae4d9aa66d01d031a3f4aa63d05f1d6e05dc80c54c586d60f9a9efd3df205940d63a983429ea340d41768f50a96330941ce8bcca94b030c0678efea9333f1c7445441818e032484f466d8cda40fa968d49927b53b569688ed528823cea7d9d0bd20fa3e3c84781391f65353e2878d4ea0cf1b843718ad09ccf081c10090669ccb39947334e7f830a060c73f50eb887e10e487554a3826e04f47b7549da0323e3c0bd8eb6a24b449481f530da61a418aa4cd40d03023e227cacfb7032a4262717c001252a3e542198e2ea92302fc0628e6ca9171d3cb0787c6a9031bdc9cd547b8b624f62a3cc1811d3d51de16d802ca593021c1c481689da33b449a2884d259222a48d9818f08663c42a37c71b1e3d50e60ba81831ffd425ea1c90a89acf174c7744739a7b641bc39c8175212d34be3a787650ec6359a695cd2b1a5d39960658e64a8bb0124aa68085193d51660bd817d1d51514637e8268a8830604747543d826204f47dc4fc99faa3edc38d8fc8a8734214322909c9dd71c6c8734ecb9d963baaa17cf15202206647e449cb939640629dfd05f21aa05e480c4e97a77e3a5c81d541d81b601aaa08d3db20de063499a90830e363f52a07d38d1fd23eb40cd9044a81b3a7c75d871b1d614e369c69005032a3e7a9c6c1912719167603280610b393e267c48f6498d312f46344f899f261c6c7c45409831e3c2a9fdc3d528910c0605783010f8d3ba687f8edda14a1c6c8884ecf9dd23b740c7818d1d9d4fbe9a291c9a3924b229f4d8bf20bd3f1622a85089f630ccc0c68fb11e523a0c94b8fc4a67f447c2ec52c99dc6064c7cf51c9831e063476b49c39386417a84bcf650e363e4a841d33f1fe1270e4e190189cf7415c7c481752021271673d91c9138a4b22738ce7120bd1ce683793db02ea3e22347c68f00f51c8e39c87232106425a9efcf6502ea3fc29edd18720594f5e80b818d1f9d379e0748de69f531d9c1a14eed9f52067c77653d1894a54ec232845110a60fc4263403b8d8e00ea9e7d79327954efe9df8ea502ee3fea9dfc179277d4f360b688f8a7971b04368849a89471b0436884a2a10709dc84153c5859a0c52975c4510cea05b264fc7650ec6327a96cc23312253f960be8fe485a30b4418a4ed180863b42742c0791d093e9e02380431f4d3e6e039806f0b353a1603a859a9cf747247cd4a4f84ae293a738d2eb1e6e05dc73d4d4182f6138a47cc8f91a8239c47428f2a9a974b646878d4b1a1205d468653bf830a3a2a74bce9702fe3f929d1caa1160a0e7c55a53a196322af41cf8aa8a73f345c6dd47398e721c8a9ced625240d))) (q (ReplayFast.packedGroup 6 0x41c0d48f5281cb447c04b839b19e22f746508b1701ca069c083911f186e0bdc43d883920950bde88f8c37080e4f72072d11f162e32845ee8c37295a1e7c2b580e52586041c3bf82c7223e29c453a839b079220dc3e388770f06228c4338cfb05ca0bdc20081c90c423d44b318f6281cb447c6508b17020e1dfc163879f07361ef43e183e5106e21dc43382f7038e149c58b80e50352056c7954837876e4f720c4c2c7031220dc41d9169123632ca400c3b726fe243c8b493dc8fd30efc59b4669982e2cdc1df899089c72fac60d4407877a30da136cc3707762e1a104cd151a1a342468884e31a2506b6bc88a50812f025c0d6824f0c2e186438c83d507b2512465686690fd2000401b86170c321c642978ddb1c1e37146568e43041204f4424902b09ae101c1368e5c8fd31c64a2484550b3e0524476433186623dba311c6df2b4d06b61d981ac8a8f109c01641ad812e0f2c1ec81ad0bb2417c87185470a9206547e845478bb2443a0d6c09707b206b42a387e90ba6417c72c954d27a2188ca9d84a50a9211444298fd123fe063480c47e987aa0f2c8bb84650fa6178467a9763011a0ab438b827f098e1bd42a58b8501ca163c3c64547812e0f2c1ec81ad0a8e3c6c82f819721c5151e23285470ba6326c2f084c90a9a152c04b83cb07aa0adc49647c183224392350c5d327d1188e36686bf0ba612822a7c6e12479134682e8fcf03263c620d6c719012e1154a9481ad09a20ea42a785e102d9153ec30816c89a3134404b81ad08aa0f2c1ec854f221e12d4533454f8e3254a4232848f0ba61f4c3e084b72e91134604b814908aa038c2cf81492046012c2a783cb07aa01ac199c753067d06b60d6809707960f64a6e84b51aa106b6199957a812f025ca1f81ad012e1344b7b8e5c8a83185c30c87191e4632b2268c1ad19ea174a138c0551a550286978827104ea3be204bc1ad012e02840a9977b09a21e7c3de911f0bb2174c28a8469283e641c072980d0dfa149ca7c93e689a3028404b81532ef6447c26845099f023abc0bd900489df21cc7b244d1835a028404b81532ef61a5c268854909070f341c5c38b0906066c0ce8ed689073b8c0cf8f9e87173c2c7e081992009025e1c580a1012e5dec0aa83e50e32116403a86a519364f6223ac42d22b50e2e0d6833399ea0ecc2e9433183023a8a197d4791ec90a362e284751b69025e04b933f035902d60b18eda812f02843de87c30f3e11640d68719016a0a3424780970d420ccc7138b6b01ca5d4c327864d06620cba199c1ad0a120a342c780971bc20e2a04bc1ad0f3e02843de828d091e1f0c04b8e2716d60394ba984af06660cc619883e48667085c197c79f1f5215a204bc1ad051a122c38c80a1043a01c43cf87bd0c46120c24784592a4e1f0c3d48cf50ba61f4404b85411d920ccc19740978a9a15246b384ef2ebe025a277d515011e359a1c4cd551fbd0cbe73294dd1d9e1514768428d81421ef42c7879f08b20a341c481ad0a1202d4050871908b20a3435081ad0f3e1ef431187c30f52537484185451f4e33d42e987d1065e467a146c79f01421ef410e828d0a4e0392146c28d0a92150c27781ac851b02840d6879f0f7a188c14688010fd24fba400c08701c91fa6a2e94ef24ed0a360d6828d27de389c4d0428d835a1e7c05087bd0c4602d43f48e73042e08743e1858f266a53742a2828d1ea640dc74d8fe9204e350481247e9811a0392311d5992a7a49da197c32f24310a36a6e821d1c12085c0fd807108b24e3431184952de6009405c828d01662632311cefb21063b247d8900b0c4640221c4c0e5010e0e223f3c1631a9d02d605087bd016a1bd40d6849724811a5e89385d28a8f5db42a28b028a1315242a184efa23e014a1c5d1c926890e26072808d1f3103965b5951102d605a41c48c32816b1bd405086970f7a163c22c81ad08ca02d4245838b0c8102d60508697035a02d467a911f0ba502d63de858f0f3e11647138b6b1bae544402f80e5016a05a40b5838910c90e2e6f084ef00f6012ca9589a109664c6a059cdab031a3622050c1ad01661c6422a80a12d8a14242cf814902aa5c041c585470f82172c9ec8a668f835bdc4d045478e3202cc22a81ad01425c04b62859f02aa05241c585090916519c67a85d3268654949a2920f26250e2e22a8509091e12dc2a08b6b0715150625b848f19ea174c3e8838ba9320f92180c17b20dd02cea8081ad0a8e150405096c5320e50442d896f70fce5582050c58f07164c740d6933f2b8e0e2c05090e7281902861c587e9100206b426880a11c4e4d3a050d44107161fa44008e9d0f3e0c047c48fc9025e010c2688477006614bc3e08883220a43f4050880d054202ccc4c4883a88206b43cf83011f1204bc019871b041a43dca8e88192dea389c83748018f3e15a43a883d70f8d1fa62a295008f8351bc78a44d18b1e619a1c5c38b0a9213448304407808e202402d88831122101a311c0470c45134638c81ad0fd20e2c2a685490f3e1f047e280d709a2297497e85d88f831c642c681ad0fd2549c1c5854d0a921e7c180852f08ee122c87d87c12226429c875820d0196011c19988011012222444190f3080f0fac203841e8f83150c09b94a31ad61f04a7e47e9ab8e0e2e9ed879f035a554c3f48e2713422dac24784b72a2a12c41c585690ea2) (q (ReplayFast.packedGroup 6 0x2d367b999a115d90766ad581d8934f553404689a726c907661f081d92759270e38b926892cf4f945538b17073e2aea0ecc05d03b21bdc3e9910f07ce259c2dd9529242612cc22b925a83b31f4c0ec89678dfa443c1f384b313d2038c15b84e901ee03c40ab96ca83b3017476081d907ce363c3e6431181ba53ca0ecc05d08de3b040ac87d3221e0f9c86a84b3095a51f407189670552363cc9394ff26ca0c448f483b703b2385479189c2969701ccaef4b038f4224b253ac1f706792926057950c9387557452489231242228c91a8a75277a29442b389c294eb31ac6508cc5269233ea466c701119929c60a0918e94bb29742ba856d16bd29765ab8571169929463bb87750ef22eba524cb7f0ff50176912805c93db0d5c4f5488386ae0f7202ec05d27591e3e1de91c283b34e8432e888f0f2207642ba92dd33463f2c0ca94d48cbb2a5455f8aab0f220b1c5ed405d89da0174ac184b52a6513ce1ab82d086d31e442ba995a83b35f245428a9b155e0e7c290405d80ba13e4a7984f30e1e1f4cc0686f1057a29cc478975301e2075c16883692d95017627984f929e658cc3e986f1057a29cc478888301ee12b402e81d913da5b2a02ec6f1057a13e4a798a7301fe009c387975311e258cc9b284f322e6077418d80751c7e087432e8d8507c21e341db898f0f1e0174447995d283101765708ad1161a2c6402e8b1294871c3c23786f11a6d29061af835d00f528663b69470852f1b1c14b4a0d8f2247543d949fb8ede1eca4f6c35f02ad275e54a992d1675270e5d0839f17d126ce3818c5c935f11bc2e1436f8dd25c9a1b6c36f06d9269628184fd00f52656119802c92370ef4a5e49118fa648e2441c7d308de560c38785bd01fe63fa2b4c859031630f45fb8569191d21ee378922290e71b14366873090df1cb490a9146856b1c3c27682b5254d21967c88eb903024182430d01d1d7205ec7c840978152140c04b483b90763d3c74c817b1fcd1fa61de87e890af083410281ff20c920ee41d8f3902ee39f241dc18102ea3a3241bc70d08c70dc423147ff8d921b04b68872a8cd3143c35845698c7e2d422a2cfcf30a6405a21fc45908aa1cba200c401032a064c78344019f7a065c769437188b21154399426d800210fc2198e3681cb0ee44eb40b583da0cf204bc6ef0801004e88f80970f3e02d43a780e50f8e534436486d10eca1b042c7858d06e209b4398927f0686004c2a49815106d0dc605a85d31cad03963e19694812f039489e80e50bc2163405a93fb0bb20ebc07289a506e2449c30c80972aba1d3c3cf87c70a8a52d4c83437186e22dcc0548d348a8b4fec3b186d30d821d3c3cf87c707ca1984c2783b704ce212c2b484192979039605a8097075e4fec2e994ad1bf635843ff8e53000200dc2a4854500a236046bd8e33025e403205ac58d0b1e039413680b4856b5d2426542b18092013c26440b5812e02d452480e50b1e16346ae42afa1f2559484740b5a3d202d2156c04b0092299a05ac0b501ca163c2c6826d87aa0f2c8ab8d3282e30abc15a807a816b447c072858f0b1a025c41d839b012e16342c780e507b20f2c05a85e10736025c2c6858f01ca0f641e580b5134a357205ac0b505620ab46b781711d9a012c6a840b5816a512c487911b2b2219a205acc3719ba09b405a483b941a357241cc2c70fcd20de28a99188be31c1c3cb93508a4f23f456a44e38ef22eb2203c6ef31711006aa2873086db0db403d42f790e24a32153c1a51189039607282a70b1e101c17b82a7875e149c3cf80e524f20e041cd82a708025df42c78839223e176433087c3106e3e3c85e85f110762c742718b5290770eec31f89d70dd22e622f8cb8d17f2138e176997c8803447c2c78a19107620e2153c0e50de21004072911f0a4e17643cf92790702163c2c68097073620dc27182a725e61a4434d86611bba290cb1589ec854f1f0c3d4839b0ad6512c8528f8f217a246409c820b100a0d4c4378861054e56a406785f089c71a44c3a911f0bb21e7c93c838109c62c146308bcd18be339a271d11f09c61df638797c289c715ac2ec86610d22138cc3a879f24f20e04269877d10ae2d2c5938c5f16f9215e2c7856b0bb21a4427183bb25e644f46ee8a41132a27ea3becad115562c3454a83bb0ef9138e89e84e290a7270c5ba42f78f7a0bda203c733263a101a41dd2f31bb920e63788400906f1bc4471931d2589149e95380e489ab5a9413344018e1e1cb217bc79f2e6e150ca5740e5874e149c07283af0b1a025c2b594ad10a6447c2ec839b05ee069cba883d710761004c6f8b00880317642008f8f214a43fc85e89b3154e26bc5d1810509b2135442b42f7906e0bda293c0e5075e025c88f8ca1162e17642b58f5b17b903961d380e4880f0d84afb40e5812e0e6c2b580e5080e149c0d38839107720ec5fe452786d60f941db8527107320e441bd5972895149e5fe8c212896243c88d899117aa305a203c0e5223e025c61b8cf119422c5c203815b1db62f5466e40e5812e0e6c2b580e50a4e20dc429cadd11fa2ff241bc1a7107620dc200c3bd080120ee61089112895149e07294ad012e0bdc293883991fa2b72293c097295a039417b8527106f23f45534527a5860e6c04b80e5295a0bdc1db84018eee0b1c8fc89212896243c8b48a7c85ef2ff46108b951576) (ReplayFast.packedGroup 6 0x8046af504982f23cea58ec5d3208d1c8e39198c120fa3e3c85e82ed1639411e7c7901902fa43526afc1331abd40e62f3990f202940ce3a8875f0eb21d8cc1d427b8e1609ea818c0a12132421413b8efea05f1e7c14d85649ff71b1c9604ff38e1e4ea43984f2f8fa250fc743c0db1fe539d673a817f030e3cba73ace7502fa3a1a7fcc7d101b650fc5e34ff3a31e5fb27ecc1c330dd3db632995f49e9b3d3409e8f6c9e9b40cc09c8f4c993b037464e4f419e82060c7ec4fe1a6f6127a478c8f1262e207401d4fd78f4e24b27c6c5e7087610d487446c58da21b127bac24d04c21b6a2a3c2b10a8e13227b8c4a52fd23234bfc4ea59d4a3dd47fd4d779f1a35dc8834f3d806600d479e444d889a194c49d4f47806600dc7a34f3f9e7e3f5a7a5cf4b20aa10f48234f4b888210ec8244d3d9a7a48348188139027a3d2a709c6191c253da62c7858d00f51a3e81c8ff902ea3dc2346c68d0d1d3d5668b8db283830704a264f419e5e05e47a04f49a0d63d541748f689e7f05f479f490d837a24320e0c1c12f413cd67a4817903063cd27a4cfe102fa3d227bbc441101d3d9e7f98f6702ea40ba092d30f022e52b40924ea79ffa3ddc0bd8ea6a31f091c24c4f7582f63dd28bbcf6f1fee05ec7515151a2a23ffa0ddc6fd0375456e0a596c2a2a351647bd512982aa165a88bd05b2c9a3aca882c1a522a13e0e7c199a0a1fb01cc0554eb3a212442c7c58eb30b6205ec80a41af835e5aa287cc7910eda32f287bd3c3124543b63b695d893af275c1d183a1163543ae69983de83a708cc0e99414a1cf166c3074bbb8eda1de45dd4e95a1a23a5201ecda1007942ce8c58b56a15708ec9254f438cde3d0a847c56f195d41b6be38baaa0cb40fc75481771ffd3ade75b90d5030e3e3a82fd6f10991412e5fd97f6a0831db43d85035875e3574a62502b8f221e64606453f8d3e14fca3f500d858e1dfca6950098f22525a7efc07b1a6625fa479c2c711e53f3e0579407271e53142c98d5c9f9735741f24fc987463f161d08b8e9f831bf4790849e9f7f1c4cbf34fbda23e4eba3adc75b0f9114fe08d853e9f63248c490940b25493ea6bee83469d3b1c3ccc9943f076614f4a708e9d122128f61638a3c9f4f1c1c8364f998e1a1e94344976708925c8a7cbc77931cd138e3bb84e29ec7014c2df4f5b8f3a1e0cac44837906e1cc27a8c14f0cf136766ce8dba9e5759b46d94f278e220aacbe04f259ef640fc0ba8ffe9e1344fc0ec4d239b7e358c0c08d229d3344e4b304e7da252407216dc2db21552d5e5ab90d485b743b474c81831cf908fe11f82db03893c1e2e98fe49df71b2c36a84c69ddb1b2c36a84cc9dd71d6c3e34ed38ea21d643e34ea18d8a170a5fbcea11ece05ec7f946cd9dd64262180cf8906025032362c7d30d8a1b3423497ec975f2ebc5fb904290bb01fc139885c9da3455cada4ec980664f544c44ec58402082c8424ec3a92202f47784e9d837e27e2226c44d2d5e451a735c00107f64af2685cd0b1cd539ce5ff857117e539ae61d857518a52ea65d485750ada2eea5d4cba90ae22eca296ca0b0a5a0b42251c00107f6128a732c7d126f64daca1f942d1d11392693482311c912176105885c9c7f42cc8304e3784164aea713c6950d2601ea3e0c7c120c125f680e90a71d723e4486b90bf131252344be4e1b819e082c8be4baf97ee2eba707d0171f9e066c8704de18d0e57d26ebc4c72ee613226dad36b2f8536063d08a489acf1e8481a87c89aab114c8a34d4f826a04ec7924d158d3e2caa611cd150322308a68ad003032e3b825fbcbf71a29350615997629a2b4dd47ce472981c61ca470d4d11a6d65d9a084c13b0211342e2b8856d1889317e7f48ef1033a41125fbc191031a3efa521c7d308de4b6443d4a0da1ca06547e949a79e4e3b1202ece5700b916de74c93071cd513ce7848fbf0326410a02ed10f23d20172049c66f13e1017602e8093223e21640c59173247e452c1da876b17ee3e5c6388c3d190e5f245d687031ee619bc1638925124614c450688d519121894aa582e929c62d42049c5e30126269c279805d0fa626bcaa685b7098a3a5c69b8b0515ca2ad456b86dd0f320ef4a5349a79a16178a279c09300ba178c4d792cb14861d443b389c513060c9c6888fe5062a317a049c093096a2dac2f1954d0b763e8402e91e916d60234c068169134e03c45828ab5158e0ef43748b051a222a2c92784f31541024e02e8092880310047769040812705648f4925f0bc6339407b832702d2344490e809315ca2ad454589110f322f6c62f82c50629344e9d194b127460e841d18b909a230aa4673c3c507c532ce3e687c90f06562a0e8c35703a2262a630c7a12e6d317e7618b0098bb15b45764bf997f22b7a610c20f2a392fe62b88ad297d744247e8853521f12ebe7f3819b1f552e866e79364971b53c466b405da21e01742f141d987764972036c2bd0de223c41348e3f00d901769d681d900ba11bc2e185c1096612d469b86fd1d825a8c4e246598cc219620ecd5ab03b24eb25bed0d50cbb417c0c28eb686d31ddc1b441d9a3d2076432e90d52ffa2d5e82f81831f1d197602e81d90cba443c25a8ce514cd19763e9910f0b7212cc256836109a6056486a83c5076e0d5c18e832312ce4e8404d94c90cba0e7c55286e10cce445a5a9c74b2e5d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f922abc0670fa6128c26793e31c0e006c002967501b2641c2d885bb052212cc2f08f212b5643547c79109217a344c8388ba8800b133c25198ef025a0364c8380670b6216ec12482910fa60f3412d8bcf2a9a3dd425990ff21c63e3c78d9109214a41f485e8441294a09d417680048947133c03382910492128c2d88eb70b7616c4c0687d30ca6155c2f0991c8ca73e8491780d32bf6641c0db89c3081e4fdc9448ee93182310a2abc3cd0b625782251c0670b620924267922f27c60a44ba88d9b0966128ca9c87d30dfa63fc07e8eb70946155c9f183cd067a58240fc45f98ca63a4a124c0670bf20924267877d01b206dc03093e30fa6297468896710de2008c01080891baa099430b81dc9a231f4c8ec870f09da2f1a52ec3b3049a6324478d1d91221092692082488f570efc52e4249849217e426793e300ce4dec378936b04c64c5c0df81dd0f563444c4288f10bb20a7469b47ab899e4f8c124936b0de24dec2fc922f0522019c6cd931d00c234dc2d687ab07bd2f661dd847f07463f0a3d5d3e304c64c5c0df81dd046e4dac378937b076e14f43d5971f0cc2496c01683f908322f648a842498bf2133c9f18067079a34d470482490fa616bc79693e31a6a1bc491782670d9e3fec6cd80e11d120e2a704ce09049309244884e098de2354c13386cf1ff634dc030931c8bf317e404392248e471cc4399870d0d4517e679f80670b620a4475b84cf0bf2019c2dd85b90b620a441d983cd245e4f8c3e98d352f4657ec378980d0e1e6224488931b31fe103c70487ab233a1c8a704c78d2b021c8a267ce0900ce133c2d88291311d38260338291099e3824703801b0b6211bc2f087d309f20e6c12d824d076609845e78f75304e12cc2ca93ad0ad138267a5870f08de1f4c7ba8e089e9716c400083fb260653cc18896d300e65ecc9034e099c0e006c2d885e109f3165402e44cf85223b5403385e1052213e426784b301ba0f9c12d8bcf2429133e27c806708de178414887d307ce0e6c12d824d076609849f4919f27be39ec5e788a9019e3dd4aa69827097e0c3c2ca85d90ad234f423b84971c123d2c81c880920b63d4c82784cf20a513e603387d30e1e3cfc27684f9178e3a743b18ea09e7f1c3cbe04f2d8de21c4472495a49d430374c6491d91d412c7658e8f3f02f2060c7964f4b9f1a3d2a58ed0291ec205d47f64291ac66593458e924105222c742ec94c6852358cc0338b1d22e2593408b930f07ca008403a806f1a6a3f5c2ab829127dd3f5e05c93ee9e5f18643e9846f293d2c7611995b322e20f94507c3c5137f5a049f746a180e201d4b1e423381e2381a033c16d04661a841ed83d51d1e178c11980db0d42087c1e783d507b605b41548259057a58547f289bf0652019c2a485592432174c8bd8f2f24be1a74259849708b526fe0b696811aa11a862f189bf04661a841ec8a0f01be641c5198eb72066174a507c6a10466037cc838a3307b226fc0b685e304b22c743f8946d1e5e12fc4da46a1937e05b476a86a107c2095411949bf84661a8415482b722e23f5a350c16d04660f4c507906523920aa44df968102da1a842f149bf82da419412c8247056e036c1e583d31fca178c2e987d122f651b4797925f232a1d444df84bf0966125c34e920d08b6049c03d4a0f84660f2c1e9816d141e3a3a819d28d0df6497a507c23307960f4c15482592d0245c42f18a0f206652b447687d10fe2497c906918ea3930af4119506587a60f2c47c4fd78bc640cc7eb94ad093139bea23846523320ad2119c16d046648f483291c920ca08cc0b688f927c63d9c7375065ac2a48f2747ce8f20c94a3637c87ed22f61d2c3a88565095a49de4d69882a4bf17443f8525b84c663ec134523d846648f4920c3b31ece4f8c1f3523da47a08cc0b685d3293948f691e806f261d48f61199239076621a40b685d3298d48e6b2683e69e0f0364c5d4423a2e24fba119c42301b228ccc8395b30bc605b478387d129de51b4a1f95ab0e961d443a985d10aca48340808491084e08ca783c42301b228cc0b68f07079a174ca894f07884656cc737c16d16391a862a493ee8847108c0b683b30d42108c737961507c939be1d99171247a283e2e9925e88eb008408b44238bc63c1c8bd94ef0fa20f8c1db83e7069205b4a36943f2b561dac4df8e6f0ba25e1405484970922145c23a8a0f14821a7411984230e72116c37f895b0ad61ed2783c16d1e0e0f8c91c923d878a5a0291cc3e726b6008400d85e3206645c40b693bf0baa52b424496710152483426584231481489697992a70155488eb4782631c9202e4a408e88a43b04ac01380f92b6d485613092cb1eea1194bf65213ad8a641a73ad36b26f6132a5fbce7517ed483e3b39734893310b47494233814e119424c84cb0466013c016520d897e5ce25ecd4bd139e0e841ce8bd8a3f75ba404491fa8e371c6c86747b58f22566c3da51d5a87e1becbac96bc8e371c6c84a51c987ae3b527b3d17b044d243648681f88e371c6c86c4f419e823d9a8e1c79f0f0201a400987c89edf58cc8904e8f9d1e64947f44e8f82f2061474743319ede0cc412a90ac86630cc481b4f6fa06e060c7b7519fa51e40da883d75b1cfd2f3e65694e5179d43a6a1c817d1fd139fe3368e7f1d36061c7a94ec3a9223b0c74d4eb1a19e3ac40bf9010a0ab) (q (ReplayFast.packedGroup 6 0x4f3a688c8f908b21d5c36486c10e9e5984b69941d0e6252d4a7980ab00425aac6954993ac5e23e440e800107f61b2436986170d8218647ed94230e62264c9e58d9d17ee55fa4c9c6c913263fe42ec485790ae2e8267bd9b11b750c5e18b825b062932d6a1f98c89743579c6f84a0bada60e2240ec81d1cb904d66dc81351ae123e63ab874f2509220e795966d1b1605f46a64857840a07fc6e4481d8eae1d3c72b85f3250916be68b8f551a1e05fc6c545518eae1d3cb4f97fd0f9105360a688f1000a02bc2a887d51b9e260c5054551829a23c42d785cf0aa223c40a68005015e373c4c193c48b9f03dc70345af8b5e373c47c45afa6122e82188c01b00c2044a0a6c31111e205342a8c7d10fa6174c1c7414d8aa205344788005015e465c2ec85d30b5e632438784971f8234822a8c2bd029a207447883111fca001438785512e9e092c69045519d322f1c37893b900ce01cc038806f01ba5b146b981130e5e1264014980b0d45122606e8491178d0e3e6cf8dbc862305341c78005015e12249108ce3091203c42e789570faa5534478870f1d320c44688805c89131f54aa68005059e02bc42b975b0b62178c2e885510912659242bc8f116ad20764788e9909f113f60d18b2a871f053404388f1000a4c240b6816900362f5427c42fda34a262c19e87a5315d053615e88f1000a220c478838f1d2e001405791970bb21bbc2e98469029a127c67b88570fa6348427e82fc8a07068c73944fd8fa60f1493a8e47103a32d20a6c00511e20e3c057919719ee3a5c2ec850309fa0f9c0a683672f1934861ab898a871f23c4002838f1105291e222881e948b21645228665148d34467a89964871f0e3c4788b7c99ef23c447c9365000a02bc8cb96f6871f0e3c9844c5f8ba61784193443f8d921b0421f4bf784aa155a5ecc06500c646025d4cdc51ad2060412a8d289687371465681a92c8129763d38a490aa64692507d005208a05dc75749bf897a1c3c25a97490e6125e686e85e721bd24ae099813d1f59194e9658652887f152421f48f1875e001242bc5ad0ba5214e3e9918c8efb1b248e382bd2c5e292a38dcec5255d124e62f819703223b8a188c7d5062208d424946a79e52064c7634653a46e178a21fc43f25fd193638786db09521cc2320d6571a1e36cc0c38d4c8bf33ea41a045cf812a16ec0b545579a4236ea1c7c38f0aad00168f48004871f1f541c7974e8aaf16c478685ce89070cf4b0581f88143366caf040678046006401082371ba900160339171000a0aa415d8869014226fc0338483000a0aec43480a11d1d120e002806707960f6405082a9057645c408b802101723542050d63300cf00142ab80670fa6028406f8a33090651741e9838a8aaf001405080df14660f6c1e9855716a651b22abc00501420f64b4782a90bf20f6c24180df14660f4c9f1922f00ce1f4c2ab898101721bdc26080230d4e3854be645f9857a0012241c005055202841ec93092b560f4c87184cf21a90286050848309473c9487490491ea5120e03380a10b622d5a228c8f90b624d92050c00500ce09540e68ed4800b00142418f072c2a02821b7d7c30e661c3418340a18142128c002835f08a2120c03387d307c60e6c12683b304c24fa41b781750bf21ce43f48641065251746a84641af72553414945f98cc25dec65698270bf105d68228f8102ea40122fcd68127d20dbc73d85692072317a1b7c5ad1d41028603380050906114425185f91e7e0d7c1ae80dd2ce21244011801901120214b64897924ca10c4224844f1f325f74748871907c614f41cd825b07661bfca6593df0142215c1b7966318bd0dbe42c8b4306de214a2fccfe5049a23c2251c451000a0c94507848288a3019c2d88b57000a120c0338e070036128c1d9826107920e6c70380f7003616c42dd87d30bf202a424d8a4107f6114400093ad2a4615a22fcd6d314cd128e06e831109d22902241c0050906128c9f198bb07a20f5c06996151ece155e8a885092e82133e5ec89d689470014b0a8ed509070014033918b0b62120c1eb8eb6890700148c581cd00cd11360a2921c85231ccca978730849310cc21e8e30839b16c4c474005899e019c1488249000a0734226922f22a65d4490993e3034e45ec35384832dd247ec37d802314d9120e5fb84a3222d11360e680050492133c91793e3034e0a4403387d307be411c1db85af0906155c06c8a33320e517432996d10d4a4564328844d0c9a1a9c2fc86f71e420224b7783430ea61902329c77d1f1241bc0be871a8bf31a9435391590c9a49422abd047245e4f8c8a8826327ca0c04353862d2a0a3f842ec4483a08e134ca9391511a2624ac9f241cd87660a442678005079a019c3e981cd01b228cca2e838a839b019c14884cf049200141e68483242648bc9f187d3220245dc27785091a6a033c105855708ee11a437e849f1d6611040a084a30d4a1a9ca82995f0c3e33dc13386cf30e20c3c9ae880d101609d440c88511cda07347794557800a0a442ec949c89470c044ad87af1d76407c0bd8f92890748bc9f18d9b096a120a002c249099e4f8c14880670fa616ec2d885b9094603640438e071466641c00d80052cea55342ab93932b5648bc9f190d521fe3e3c88490bd0ca6344c22094a505d61a94a828fb30bf22ea23bec95b27ca6362329d0d51dd2) (ReplayFast.packedGroup 6 0x139c080824902a64e5406c96ac8c37185c30c869d087d092612480550bf301a436486c10e5a2d0c21f44e78492015403488f1087f01a436486c10e5a594a124c069020211648c0821700aa186430b869d087e0c1ca7441018d821b2408080550d8201a436486170c321a743989417095a32d49f1824882031cb4080424999ee01a430c86170d3a0c5c36486c10e62505c0fd982b0e32000401b82491bca4aec6ff405580aa17d472e427180d22ea4b2940559a1e0152080c06900020fecb138cad00d2185c30c8c090bf10156a1f8054814f0ea4984405580aa373c0804055814e015408087570eca139c3e2410180aa029c080827089cf0f4c1ed834084e31d949ca968f07b60c5202ac0a70eca09c402a84e722e24b8c3be44e784e2029c36480690eca139cbe192e307b609445e744e78da61b04b2c84e680ab09c405387570bee1d8c36987650ac6015466496110b8e2ed4034800107f61d941e8831509ce556c41a4055814e17dc13880550efa0aa4b40951684e3029c080c3d707b2139a02ac7630eca040402a9516826b37140c28d28814f186c0538dcf014e09c43be88ed04e2029cb0880690d921b0409a872b2ca618766e28e1d02f236a209ac271014e1df4b0a82df0c2e1874128813500a21b4c40e80690c321a7448f8a3a8efb1b4c360965f09cd029e13880a70eca319c441889b04a20c643be8a2980d224de36486c133211df630b80690c321df434e489b80d2000436486170d821864398869d2c3252a47258d650a462b72053c271014e183c2abc5b10aad17e603486170c3230522abc6d319ae05b2053c2711106327c03486c90d82029c476999100d2186430b869d0eae1d94360861d079e238c2fc40a7814e155a138c2710c351f1636986c109ce5974133461b9cd6127a2abc0690d92185c36086190e621a742ab427184e25e0c6e788ed09cf01a436486170d821864398869d326109c6307849f04e20bfe8f4930884e3095423b8317103a1794034800107f61b2430b86c10c321cc434e94a912b658dc17f8271065228a4273804514aa378c6f544e780d2186430b86c90d821cc434e94a917ee000401b805b1136139c72142718ec61d940808270893f183c2ee85d680d3186c93f861b00c2006c24f806907ae0dacb218937022a344230dc61b093e1f1447cc60532211f1630d849f0eae1d3c3e2926d0f91186e47c849f0eae1d3c5d08d2311f2346c30d8ba11a32127a68dc8f9093e1d5c3a78ba11a36348e4d887c69a3723e424f8601174234660a987570d921b043a787c70e6252d40db4ba1893e0f6c5d04d17841638a230dc49f0bf6394a24fc36124fe186c3ab874f06c21f1c47c84592892127c68b8765062a0c4c0a7926e9a2f186c1b09449093e537c8e341ad80020fec30b86192ede06b2688ce1d1ad20bbc6ed4ba180d21f0cb2794a92d1a00041fd861713275dbc58446d1a4c22b722abd4a90aad186ea73849f1bf223e224fc49f1cad155e000861715ba2c242018acc893f23e400987570e9e127c0a797831a22155a009c5890025155e2cb84590f8d127e3ab874f06c2127c2ab87570e9e0d843e3984f11f2127c88f85ff0da61b04c648266893f0d843ab874f0f8e23e41b084590c3600041fd86d10d82095424f8993223e00041fd86d10d82095495a4993a89223e403480010c2e164c5d08d328c3723e436486170d82186439894230c36004c7ed461b91f20d8436486c10e6250d45fb8d171326186a68bc6c90c2e1b0430c955b043a1cc4a114d1191f2343e2f98e5c8c3701a430c861b0bca16242f9938b1bca000401b8dbf1c16358c09c8e2e9a1b1b4c360826691c32384c318de4863f2a8c5528c6515550bfe00083fb0eae1d8c3ae86170e9e086c17f831e9a132124000803707f6346c124880922fa208c68c8d092a62343267bc8491b62031c6874bf7909236dc0678db0974325644a484031285092612480009477376c51d8dec85330c8c14c49939742579c1028dcc826b66bc09a48e1808e010469d481d800210ec21e8e3a8aa31d5c3ae804d30c60ca46974317ad0a5a2a034c81d11f201a40a9931d11f201a40a9881d28861b24360873100d223e440e86170c321d3c9f19423255101a647c855111c20c5c470855100d223e440e8cb52d3e33da470c8f90aa2053c0348455103a215e00985968aa301a42a8864111065d6c70b8dbb030635822abcd270f8d154647c881d00d2115400985512252155c12d8bf71bf6000430c861b271638cc2198597029235ec028812d000200dca45871929a2215c95d45518aa2348c2a88d4b11f220744704551903a32d40344317ad3e16ba034c069062e35fc4c940699cba23e440e86c10aa2004c44180692dee2d5a2a8c81d0aa2155cb858d4a8aa31d5c3a783170f8e23e440e800107f61b442a880871a2245bc9c94d11903a5c2a2a8c88307aa4e7436486d30eba5a04a2e8329064a0a5218bce5d062e23e43e1881d00020fec36886c11a22127c68b91c3002617642a8939e9a2f23e418b814f08b220742cb4d1191f2053c22c87c3103a1d5c36487650c2e1b0430c874f13260c442cb941d00261cc4189821d2845264ea5688f8862f23e440e83170c82155c6a588e180265c2a18bc8f90f861d9418b88f92c4a1f0c40e87630d82264c2a491c3002623844418d112dee))) (q (ReplayFast.packedGroup 6 0x186457747ed8e161c0c54a9929162d186655f980f0c311b268f481e10d921fb428793c1318e2af23f6cadf155e1e443b6816327f91b268f481e1093e183c36485df0fcf143c93098c715610ad62ef82b48d932abc3f38add24f237ccc948ad9150a1b941dd86c9280a0ad23f3c1630a9d1bd658c850f162e3dcc4918921115a482ca1285df15de15bc4f1905a856b000437786f508ca5d3c38792a7056a568c8c789ad00751bd600086ef1cde1c3c8c792a68c57294c3bb86af0d6a46f228bc15d280511fe37795e88817102c28b41e1a57e078208ec2bd075e04720f0c49f08fe078230ec8ff113107862e3862b0c3a32146558cdf03c25e1466e41e18ade1e642868f7303c2248c7268cd51146230c9e186f5199602bc5e2461d8c561f9c0ae861d18f6331c66294250f2264a445f98f916c118760ae92572f0a22fc493895b23d2187461b47e78e0605744d98c7b198e1e44c6e462b8b8e18ac47787e70fda5e1465347ed8b8e5e144ad91e9190205b460b856f32ed1f9e8e2890f22363dcccd08ca88c571f14350978512b511fe000849f08fe1bbc93c92a70e1e57a48c78e6e88ff127c2e3862b23d2520c23f8cab19ba2f1460d870300a111fea4187a106c21f243a6847f0fce1c2c3818707170e592468047e782ba28e463d8c0f177a0b1c1ce87e688ff0004a91847e8c57127c2e391e90fda520c3158bc1194e305c02883bd0d6a1aa451f462b9f921b843d083610f9a1f24330876b0fb6245c469870314de18ac38f47ed8f8a520c9f287a106c21f243b587830fda31dc6058bb9077a20e23f6c15d267645fc37288b918511f160ae854e8a831f642a093f08efb1b843748acc8ec7000438786c70db21d8a3b2c775185511ce012802b08e6244a3b1c9bf09951d76091833c8eb7213cb50475788de60823a7c3a1237a1cdc39d91448e5b0d843d08cb28e570574c078c1a8da7473c99746c99536493c54246c195620e7c54e46a18f221db489697b08c830ef41df8b388c570a7c93d461d8f22517c5c383bd2436552c68045a3b0ee168a30dc0f1293518661de8a388c2f269c7a745f9822e58cc28e922c8b5f0234aa4459d9fb207e22abc46f30b1154625182551da915068e287770eda2b7a291c79126210afe237922d099a4ea428d86cf057d139e2738c231fce067477744e79846410a249c357278910fe00096d701ee1e3431598fe883719843fb921b0f322ba434183f795862b4c57783f715cd0c6600096d6862f00046714039a38a00e43bb8a9a86131d4c3ad42bf9e5e417a15cc0010f7e260a14cc0011ee909c61db849284db13ac7b842498aea661a034c75900d1025e15f809683a30ebc0e84215a3ba44dc91d42098082106a0d6c215053105be21a8960826b1e84940412d80ea25ba080c033252d029e3818e3c80fb40ec4f740698a3a369202ac6e7112501461de9074806f081c71640019cae0004030803700be01a430081b6806f50fc000803700a20152034c00131a601a45ec804f009a012c30c8e4f1b0e5e4497c8e3880ab01a45ec804f00961d5c3b186170c32336c2ce8d831456287c51186651cb5014602a800100320144b38807c80ab000403486170c3225cc4b5895912ba01543b693bd0f2619942b595d880fb00dc000806911e216bc2d892c680ab634c0348bd9009e012c30b8619129e25ac4ac895d0cca2f5a028c03700d200045ec8065145223c402a967b00a217e202ac06917b2013c02586170c32634cb0f8a1d148a2f5a01bc06900022f64027804d00961d5c3b18619006e336c02a85ff1b0665e202ac001006e1d8c3ab8cdb00c2019403490e6806f01a40008bd9009e013403285f30bea1ffc01b94a900aa06b47318e1d04a204d4b0c40558bea01a40008bd90be601943ff80372952013c026824f035900dec69806917b2013c02586170c32289c52b8a63303e2f5a000ce5d0202000406f8a3112d1000601b86c10e9e1fb4080807d00aa000462f88ec8003029c124810100fa5974034800107f6185c2a082bd1325029e080806900aa00dc3b28005014e0c4c12885570b5d029e03e965d006e5a24b08861c80fb00dc360874f0fda029c01b8765025a01f418a968e80fb040401b805500a2029c09684ad049201f418b85d92dee11dc2a88ded1b8a34241018e6280fb038c03e412d80aa32d2053c055020200dc0288249145101460348765000a19041288318806f04041ec810100aa01a44788249006e0f5418498ab049e01a400083fb0c2e58dcbb78b0a806f00dc053805080fb11540b7405184920c24256810104aa015403488f10eae1d7413883d5058253440288a69029212d4697405180d2000430c963716222b7c6b48523298500de02a96f704920404127805500d223c413882ab33560c2412a9575057212b413688e1000200dc21f8a69025a05240aa8051193e082403e8808887f0c5c2ec84771b8a2124684917d04110c2602a806911e224dc124c6190c2e040403482bd0d39040608082490296015498e83090202092402a8069087e48bcb3d443f8d821b2439680692952256cb1b965d2b663432184c1010492015403486190c2e1a740a586c90d824c7439842498492040436986c12cbe0f9a124c0550202092403488f10d921b0421f87310612505c36986c1075e099c24886a0849301a4478861a8203) (q (ReplayFast.packedGroup 6 0xf9493c8ba1258a0f044248267059a191c26ac2110685099e2c98ddd0d3617fc55c8ffb0be649e437882670152135404b42678f761f0c3eb85d7092217d441c83430b660c6c50582668beb372ca8580a504cd0c2e682830b005916be37584bb0d024b3c3498d948b4f3c9c4f784ab24cd168e3c898188ac70e5c5dc44c38e264edcae5842d26c21464682403f82c61ddc163839f0fb600fc48786bb285512be330866709850d06be38b9680db00e41a085cd2f8e1bb488f946d057a0ecc3c383e729c201b4b0d8a6d004659c487e836e894f0b1c083964a87ef0eb4aa186fb046a5254abf8a6d00e208649b94341807217342e483410bea47a40b684a707ee2ab44298ac4894f05b41d98e8f094659c4be3847488f3441c25143418b9a17241a091e907ee2ab456098a515890fde88f83f715f22bdc5598ad5077a632c8e68af287ef0fdc253947315750fde230870307ee1e447b9920112422abc905924887ef1c0c88f8abd15be0ef40b193510e6e1e5c8e58b112a962a3a1a0c60f0b9a17248f4930906820aa41d98ce68683183c1a0879107ee11e438584af0fd2310c62c98a10fed12be3c88f731242482c2578be51ef22e72257c5a30a22143c2ef8c3a88f32ca459e8b4102b6628a1fbc79107ee1c2c23c87e90fee248490584a7182e3de4cb644a788c2460cbd385a688f33dcc490920b070a3dcc49088751246228c49288d50dc61e442538771304a12bc0ad887d168a369c808839b21d211e4ca744afa39a304a253cbf51ef241b21fbc79107ee1fa45aa98cd16cd0fde7b98925124223549058875070a2d3c5979825077a4f745b28b63163d0d0688f895b07ee2d245f78c5b0682230445f891d124e4ec4a1d43f7a23e0fdc381911f094e306425785df195112be02897c71785129e371846102ba169c45f892728be1cf4bce85df20550fde59c8b69077a118425397c716490e16230815d0b4d0d06622942718b50ad6c5888e6807300e41a081e10bea0fdc57d85c709ea2c5c27b84f115c20e1458c932915de326c3d382b51626573c55f86670832246a1c2c4f709e22b4457087d309a62dcc18487cd05361984916815929061e845558b790efe2c348f4840325162afcc2088cf077a0b1c35d916907090fde0f085af0bea171c1fb449fa6ce2682248d80d08e5112615e95d08073078427a8038887f082c9488352844b36448f8403983c213ac01c408b96e61f3201cc1e10bea00e404585d7087e14543d38563024e573c224877d0a82243c88d891711a61f4c26984f708de572c91684b1095e43441128a4113ea0f9c3c78b7f053e486c3908b0e887f00e42eb94d903c217d4045812714ae37f4224879f0a2a1df427b95cb245a43445b9815906121f34a9b914725ea0cfc1db879f16e61f243b582b507ce026c1cd87db121e45a41bf8741058e62b4553408b807207842fa85d70a2a10fc7b7808b2eb63dbc432443f94ae175a112c127056a29046ae83e5179e0cd421f822481173b542e280dd011500e60f084eb00710fde24888651b9e127ca6e40398b5e1df40f085f500721504487911b169a2bac56e932912b500e62d781e10bea175c3e994830f420d8439685f906121f3414d8b790cc20fdc01c938515b9127ebad875d1b9e03dc24f8e7e8ebb26840468c9f02d516be0f084f709e217d42d794dd1b9e39f22d7c5d72eb616bc6e788648b5f11bc4d084b126ce16bc3ae4c9f81e221923aec5f910c916be52083c522d60f9414185af0eba35ba458d58f07cd027e04f88b086830784275834090a7058c80e40018002214a4dfc001137d29760008a5c80cf000403344898002122264ec0012a6931ee0008c9c98d3000473746538002194a633c00130e10536000814c8c9b00043264c5f80023a1a619c00122b5290e0008a42984700046c04c1580024e62488c001122121ee000887a949300045244c09800263fa5fbc0012db12f6600097ec949f00045274bd7800231a25eac0011e412f3e000931a978f00049584bbd80024a825dac0011f8d2ea6000920287e700041f94b8180022e024d4c0011351260e000898284bb000412e4981800226025d0c0012b312636000898c946b000451a4b438002649a4c7c001131d298e00091a6946f000451b4a5780022f521c0c001070129560008bc6948b0004ba44a3f8002376251dc001186528ae000959e9453000490b4a2780024702511c001314d287e0009752943b0004a914a098002609a4f7c0012f4527a6000976093b70004bbc49a780025d3a4c9c00113b525be0008a0892d30004a8a427f800209fa4b0c0012d8510460008410926f0004a88491f80025b1a144c00105110c76000831c91db0004aa748e18002583244dc0012b81224e000954c91070004aaa484f80025542424c0012aad20e600094be906b0004744481d800246aa3ffc001235d1fb600089e88db7000436d476980021da237ac6e1303918666e794dc893f05ac9ec808d132d0d062d085d6856b0b541e08a410f4e0f9419f8341024e408a0f0c49f0b8e078430c8afb23d2183c2e38ab3077a0ad457c879114321aa4372878915e656ec54f42b58b8e177c571836129061e843e480390e9a0ad457b4039933200e2364c229266d18660f0849f0b8e47a43648abf0fda18643078b190f222b8437a9929152a519433e4619a4fa) (ReplayFast.packedGroup 6 0x21643b98667308a5fecc1f981d0f6207fc067834d1eed289e3cb8a2716a23de456b4a27944e31f451cc7d31415289e3cb8707058e058c9ab839f17b6323c5a887d114170f142d348e5924221d49ee8ad6919f058c28794628d6f5224c7b8922876b282c1da823b119e571462a43b59586289c629879117c6233c62a88e5076a17246248c3b0d6e5f1c5cd43b597c623941de8a2718a61e444678c5526f231341da8b9b27ba21dc6ad850b264a31242878c3a876b233c1da8c54944f233c88f8c5494172cfc5058c51144e2e6c4678c55223e314c3c88a3917c64cac61d8c4d05c6517a51cc7911ef22b0a513c8cf2f8e3152505d95711c927d60368610932b1db43c898ac92ff1e440498a5a92eb4bec47184ab144d18260368608925f178c887491b900a489a467c8cf1585239656188b118aa233e47e91e917c522c688f8c531586312c4588c510e063d6461d48b1a23e312c56182f9000a06a483089751a16442a455c3bd10bf0e7cac887f3121e24848a4485382064f123f3c50f22091f7e8f5955c8f831e44a4485f1a9724b72258c2b311c60f1434f81f709620a4a2d1c70d076645ec3e04467a68247b42e698ed0f0e0954233403d85f2447c2f885a30e1a00f43d2984c807b1bb401e45a395962b6c4e78aa5162261fc28783bd02c61dcc16385a28be306cc2f886ed223e026c55e8aaf155a59443c988e330ca1cb22f8c2f9223e1f440b185f115361e5c16383b314562f6c39645f18c2a143c0f78acf15321c1c3cb877126d907be1de85f0807b06d40d9870d03de00f47ef47c185f21bb43e883b32b560af4be0897f0912089a396ca810da22a2c3968a8902c61e3c76d8a848ebb2a0439688cb15111cde2b899868e5b1cdc548872d07361b445458a810eba29fc1cf8a95223e2a4c5428249185e2a0c546878731791d7639b8a912b0e1d74549911f152a3aac52b8a868ebb1cdc54886d115161e4450395bb14ae071c5468a870ae23d0a39bc72d15021cdc54a839f14fe561c3c795bb14ae2a3454386e51f0917d60e884931b9e17d239ec58d0026163c875472d8e5a5644540472d8da223fc48795e3152a447c5498791150a068c3968a830b961cf454895c926f22a3239ec90f2bc62a5439bc72d10be2a0a396d11f15262a1423b872d1d3a2a42396c6d104922a2a368c6d1150e2a041de95af2b0e655c54899a114de24941cf88d514fe02bc50395bb038e2a34bdb86610cde4aa454946d195021b4454485ab15021b4454495af073e29fca028a930f2257b2368d5af1502561c52b8a7f073e1e3c3688a6f15211b463c795af1502295c53f839f058e56c454186e92b0e24bc368835f0fb647e4798890f12422a4c8b4879123211b4628a91308d273abc0bf90048beb0d5c17e45a9846e26521afc24106be01b41d5c5870b1634ca1afc06d0fae022c120835f0bfe161c2f992a70bae16a4890435faba60acc1ae835f1b42238c1d587332a3e01b22d4c70f19360de4148807126cd15ee3b695da893f17cc036441b8f8240721d5c2b311c60f140fb903a87331574264871327150c3694397752679090603685ff0be6022c120830d044a5ad42da85b3134208941e08f9b26ce0e649768a412f9e0a0c458430d811601b412085ff0be6124418696b513420e667cd808d26ce372c1e28cd127161d5a186c08b00da09042f994dd029204ac133c51d32a509067cd85ff0be61f5c2eb826704825ad48ff89a108ca4d9c50a85f484830f048f891bf09ce090405c42678fae175c7cd85f302da53740a486370256166c9438465240a1c5c86140db893e5372045c06d0b22164c2f985890bfe1f5c04583610f421f541e08c6111ca0f945fb947d0256408c3c1839923e200a406d96770076175a045c08b0dc201b42c8859306c21cb43d085890bfe17cc2f2830d02da0eac83091031cbe03341c082671cfa3e441db8aaf150a493c00543ab8eee4714487911b33420eac3f38ae287571ddc8e2890f2236668438186e107561f14601430d81161c0c370806d0b22164c1b0872d0b1215ac2e38267076e0c3420d890f22361fdc39b879917e646f4569441b8dc21f7c1cd8d5d07cd0c3638186e10fae1ddc8e28915121e228c88d88970fee1cfc3cc8525061a0eac20d8a87005e35fc54e43ab8eee309c1d5430d97c6273c201830d180d0eae8de8b2c84cf0d847e5408b811601b42c8859306c21cb43d085890bfe1f5c13385a10bae0eac3ea83c118c223941f28bf728fa04ac811878323e200a406d967700750eae3f4857b07561b422bdcaeb0a2e302a1d5c15d147229ec35486b30b522cda133d1e9011601b42c8859306c21cb42c4857b04ce2b745fe8c7707562d522bdcc17194e2bdc5b383ab87421e6444a913f28bd099e045806d0b22164c1b0872d0f4216242f9856b0fae1f4c2e383810af61e6428683ab02362fdc057878312ce22ac133457b95d6302c6288b5d0dd215ea1d5c3610e5a1fa41d58abb0efa2a449279035154d0eae3cc83610e5a0eac5f68b470742148434943ab8a1a1f4c1b0872d0dd20eac39e85b318462e542bd8b228e7b0e24b69883a8e5b35bca1043ab8eee62dc1d54693a06a2e8a2fad38b1bad099e52887db0dd21b94631408b80da164c13386870116164439a408b8bfe141c282808a84cf01b42ff85910b2634cc39a87c30f76)))) (q (q (ReplayFast.packedGroup 6 0x3d940748f9528f642540a384b5213e097417d90a13312147c16f82ef20d253e4015972485f705542f987c32ef50a3e2d8861a84bb051c0d3805726963edc85384b5213e2a1c09880e92a1e208c42181b10bca179c85081550f8619e4c4b909d1056426a101c203064642120a3c057034e4d2c0fe81472126069c02b9083269607f47db90a7096a427c09b808d150e01240218f950262179c54190a11d3e4294b4f85b128f63d9429690951c42209c40d8345248641a438d820f037a42a4b92966f213507f6700803103d3224c74f414780ae3edc85381a72696420c0468a87026206c44208889212612d484f813700864a7c834884500923e547009295252607ec38d90a9037a0a3c31881f91eda0cdc321909d126e10741f4802c826f10d4260909c80af429c0d3813700ae373c85293df12ae0cba02bc2fb00ae42840a38559213a10dc023813103d23fc46e78f6503fa179c852909f096a3bfc0cb9099064a51ec849909505d60a2c01993050aea46c20fec0572142051c2978559213a373c7b2803305f610dc023804b0262069c0fe880f0b0609740d142fb819a02fc84f84b51dfd07f60a38553026e38040fe90930e36083c45490a90c62049c470425d80da42920fec1a71c020c941949099210a065c0fe8eff20d209741f141e980ae051c2ac909d0ab6154c700819121320c9414581e91eca29248b841e9831e3bfc85081e90bce2a120f4d0a1026207a4542428b866a1c6a0f4c0cd006610dcb89414783d2427c25a8057214207a484f828b064e04dc095814721263d940198131061e3bfc05f818f032e3fc484c83350e365aa485282eb28f64252145c437095a42720f4c327026e04ac0a38057214204c42f3844113ea00940f4830f1dfe063c0cb8ff121320cd438d8a7f05f507a685084410bce03340a39093064e3d94019806f00ea01dc0988e01097a02e438b84c1213a1a7c02381e905160cec4c684e5041e22a485486310c5a0fdc35144e5819a3d9401997e5252a11dcb69832e83d34274023869f04de42842208e01210a1c6c40584e510aa1c640f4909724d253ea4fac137025601bc02589f5213206440cb8ff11dfe0234bb9936727f200b24fac057214211042f381370256051c1938131066a421438d804515020bee0668f6500660cbc94a413780ae428402581a701ee3fc40c781911dfe426425a909f0bce0c9419c89f501de00a470088ed069a062ccc487832de61f3202bc131034e04dc17d90a72132424cb5d96ab1fe203bc19a818f1eca4f7c842871b1dfe011454380331c02131425a84c1097a427c84e843500ae3b2441390952d622f3c8344a87819a2a1625a909e85f704dc1929098826f06447f896bb214d04c6700813f027a04c409b90a121263edc7b280ef064e0cb419082fb0a861da2540ce011502224c77f4a839c02224a540c1a7015a063c9a58ff1214e03dc53fc957214929eeb3895270de2019a528d0a70bee4292513c0e9068a0bb4cc14a25836e171c0b5816d01fa4f1a39fc22319291aee8cd8f8a8d67080410190c08baf057c81082e70e7e1d1c45f978b0d761acc9aa41718e2236840b887308a0b06d40d9807a86e7460c45d88a322320bbc512421f8b121e7c2eb92ad0ea2633c3e68a510a0a16242eb87cd043e1e7c9568751319e0dcc0368da1144d14162c485d70f9a0f6c2c485d70f9a1ccc28285070bfa198c5b94a518e6614142838b728baf447c528847f0bae1624530c4f5328d2946a6c8a5109ea49f41bc814501a63772528c5890bbe198a3dfc4650e1e305495344ff80964fba23fd13914a213fc23f86ef2e8649e43df81e10b1231a2528d13914a213fc3df869b015229820f0c1e10c212986ba18d571a8a07823dfcf310f7e63b4528869109fe007c53086012de65fa2530c36114c11efe3d08a510d321a6c3df8d4314f61624b7583d322ad29ee3d095930f7f29443de87bf1e622986025804d1acd294615e991e944f1f341ed8610940701b4305418b83162162500c25918bd062e0c5834c87ef4ba45fb43ad875a47b41fb47fd8bee17cc01c4569815e36bc2b4466380961ff22b4c3a519ad138e2768a61134d0d36bc084e319160d345d683bd192e248443a8a010cc256ec643866f0cc62164644911f2a32323c2b48b5094030ef41a68bad09c6322c64b892511aa30f4add8a07190e071cbdb8625191e1dbc91849ff9afe4d1ca4186992ac515a66fb8ad689c7138c3eb8375187a2b5c1d089ff10b215a43b687db122a243c461911b069a2eb416688590f220f14bdf83bd231127fe1a68bad13fe32243438d7e93ff138c56b83a10e0e1e5c4ff8c71077a4d5c8aa8c7d124228e443a8df716a127fe4ff834d175a02bc501879f0f8e1f2434d92f31ed127fe1a6835b17591ec6009948289c7323c1a682f917590d3616383bd069a31c43cc84e319161c0c3d891db0f1232244918c8f223e21643b9925489c70d346388799077a0b1c16f89ff09c6323a4ffc9ff0b4632224ffc34d18e21c1c0288ad6869b0d3464487b1191627fc2d18c8e93ff27fc1de82c705be138e271839f16ed27fe1a68c890f62322c386879110b22396343853c8f6330f43d8879110b2447c64798e12a962d423d8c3bd11ca476a1a6c52f077a30f44ff8a010e0e1e5c5138c8b23b61e244928923191e237c46988c3223e) (q (ReplayFast.packedGroup 6 0x892120c019048101b600c806c851b00641464473803211ca4a1c01924d913e600c84f88d1b0064346493f80323f3a499c0191c4d0db600c836c80bb006402e491380322902168c01905a123ae00c90d091c3006479848d1803224ca454c019248921e600c8a6890af0064b7d4855803226c2035c01900d5213e00c8dde908300646ee482b803228fa414c019183d1cd600c873490370064b96481580323742401c0191b951f7e00c89d28f3700646e14763803236b2034c01900d113ee00c84fa8d3f00646d045b78032366227fc0192d6511e600c8d92870f00646c843118032363a186c0191b090b7600c8d78856300646ba429d803235ca0c0c0191ad905ae00c8d5c80f700646ab406580323512030c0191a71017e00c82dc809f0064699404d80323362025c019122500b600c802c8093006403d401f80322dca00ecef711d5006e23c8b56803301343ea801f0032598411a86fd00ca018402f8019009e06dc00f801b0092012c14e895727dd006600e804f00be007c03081b700364b1c2d88018809b018402f804f036e0132032c4b318f50076030805f009e06dc27f40198226007400d80191ce201940b4404f809e012402593ef009e16da032c01d0092012c7389365070e1002027c01f003600642fb8311009e05ac00e804900960e2c1e69046809f177400fc05f009e00643b182b103020c3434f89a30c06013c0258561003e0194188840f1aee27f20c0c2b100c2017c024804b036e0e24188879b2eb6060234fc7630d3d1e6e025804909a11d8e02580491342018402f804f009206dc30284c88ebb17ec351c601221d185e1c083148b6f4b1c35189a28303007400d801902d2012402585b70c2e0b6c0c083872bf91a8e35184fe8e2b66843ef42a7854e17a234fc04f0096442c5e590fa8be3459c3fa44898f222dda031cf730f2217c200ec69f12e60ecc031869f12e6122488f896b003a0edc00f8049009601948bd91ed1292256420989430806632c7678965258e17248b940638d3e25cc244801d00be006403183cd07a60f448f6831101564f147b3448980c2017c0db801d07820132156d2190bc5013600d80190092012c0b493ee803b0ab4032806323d21a7c4b9911f22ae0d5c1a4896b127e1f44026804907b60f5c149917b0e5a256400e83bb13762594ad58f672eb212241b7469f8d3e25943818715076e1fec49092352a5a252238ac01b0032012402591e902d20e2a34fc7150d3e018402f801b0032012402581b7071205a497d875d077e0f042794715809e012496b869f8d3e1c54030805f0ec625443cd894f0bb606da3cdc715034e1e6c4a993b512911e6e3b1895100920de23b1c797274e252238ac04900964fbc96386a38b620124935469f8d3e257227fc04909fd1a7e027804d0e1a532207ec0fd28ee05a2331c7912b7e296a28cd4672432085c3d18713309a528462b828b0a32162c74a44c3a8ce486410b8663024e434426146798dfa213a323c66130790d9e1d78a1127a6506c1b391328c5b068c62e45f38efe1e6a033c6f10fa6019c521431d863a1f222cfc9ad0ec501568f48b971552056c5d985f31786621c2f98bc31006167c5ef80550fe20e6c8f488b9172d17ce401859f17be01543f587510be64c9442c45f3a3d20154b98859f17be2ecc55485f317a617940029861174a10545bd4055a3d22e5c554815b0be62f4c2cf8bdf137201542e485cb176621640028ba50352124420184150c5a0e6c1de9007209a436c9f18cc907a63d9a316c5f30b3e2f7c02a85cb23d226e455485c9000a124420a8bd317662e94201885903522e5c1de904d21920f3486d4055a3d22e5c554815b0be62f4c2cf8bdf178618b442c85cd17662e94bf780551182247445c462da3d205b45cb8aa902b6179430dc005203917ce2cf91cd17bd167e8f48b9711fa2aa22c2c46f06f21c3c52292ce8b0717dc24f452d90f2249453e451f86722f1c19344ef827a032c78943ab8756162c2c38735325e17fc95b44e5a0060f347f344bd8416083c38f448d82b61d22215c97920891076822940920090e66047898c86ef034c434434b9fce3ff40c181851e723a346e7889307110d163cf8815166a4bdc2c789a4865f49e4271432d8c8e4ffc93c83808643447c0c5428ba456384a0f9c7a7249607dc34f871503e608f42158dd31b9604a4a3f425d8882050440541e9ad8a004c8b740578642015c816825d1f6e07a4145934f1fe2066c84c83d12126429c0698e01079a21a444984b5212a3d9474f94411c42209c40d967c8643015c816825d05164d3c06981e91c0221a444984ee85f7215c2cf428f8026167a12ec14503d206dc12e83cd21320a2c7f880d3033a3bfa12ec28b1fe24acc7b281a7212a0a3c4689093131220a4438825c851f0a2c7f8909521320ddc1ef92b31eca05f49048321065a0514700809b11da298c853428ba14a0bfc853425d82720e6c1a482eb07be0a2c1a7420384c64dac9bd8e4883fb21141a5858483d3294402b902c828f05b4c068398826f00941fa9392826312346644057834e380402b90832696429c0988893065e0a3c8524131a14a069c02b934b1c0207a402b8fb7034e420c9a590a71f2a16c40a381fd096a427c09b8a87008604c412e90a904064a542f28e410ba1097602b8fb7034e420c9a590a7051e) (ReplayFast.packedGroup 6 0x58459e801103c61a0c61f87751d5648ac1da41e38a3205860088161188e1b840f18b9931c215820f1c01102c2311c3708bc917c2146c31f416182c20044381911f188a1e443378c3f03c64cac23d8be083c70584008911f188a19bc5b18c3e82c305841d78161059a078c5f082290776004438c82cf188e447c622879114b6248cadd8c3f2f3e3bda167c0110e061b8428d91ba83c72f240b0cb99002247a45f080ed188a447c0178c4681db00448f48be10e061e4423d4011988612c43768011077e0ef459e897517c10046258911f18860b3c0768c3f0022284c59e40ed8962310c3c399928023310c25882f9173247a45f082c7059e3104383911f188a1e4c3b9861513ba278433282bd0ad2105c47d94bd26da2f6c0f180ed07de05840b180108ad3310c258993b069912c68f48be1188e23f456042cf98860b3c5cc84b10ad22cf2258c4b10dda311c4558a1517c115a65cc85a328ae248491a8c4727e62b021d2c595000a4c7a167cc43059e0be462342cf874a0b3c5f08a5704f216ac28dc3a115810b3e1d28527188a1e8c05782cf147609e44b7850b27810e963d28c3b0a4e31142b487d30f2a1db4057870d139a30fc372927506ae0e9428e851b17c20ef43fc8921246a1f6c1cd8a07057a16a4c4d876317a915a613c8c3b0a4e4e5c6224561a3d22f82160c8e10e66184416182c100c9149e38688e488f711ec5604519aa322cf2261d8c70e8e0ef49fa447bb22a2e6213cd1e917ea09e41d5911f19050eae3c891e906de0e6c5fa847b175614841d58b4e88f70ec41b7c36f23d209e45fa436fab5647a45fa836f223e320c1de948923d22fd41de836f08f6320417c84c3175511ee23d8bab23d22fd41de8c970987248443a93dd15a911ee1b7911f190656ec63f845d8dbe19bc3c882cd13e23dca1b7c5d323d22fd41b7911f15aa47a45fa858308ba0be45d5839d02da056c7fe445d99061e4456a91e917ea3204381991520d9105e50b94b923d50e961d283c10ad20d5c24983272c150dbe1b783ab878a2b541ba83bd02b605b4802436f990a2d3c1dd870b06de0eac5d5847b123a24a480491551906087c63743ab990a0d5c5a7836f0e161124add88e118fe2b5447786e523790dbe114870b077632043708a2d23750c1e21685df02e2130c2b042798a4e3212027d1e9009d07be8c18af2809f013c0b8c5df0a31013e2c585870b120dbc02781710e2207bc34f829083df0f1438881ed06ba40ec1f286050e6105c61b7858b0b0e05c427a873482e31b440b8836f0b16161c027827907560e6c183845d07ca06d42829147043a105c1b7858b0b0e013c1f285892e020efc0f787a7200252b47be8a9e88bb0eac0f7836f079a162c2c3804f0bbe13d4953894f2bdd105e3c8870b30ca4d5c9538aac860f0dbc2c3858911a20c1a1d5c58706de162c02786d107560f9c3028505043a4b4a1d5c66104f205c43b8856b06921e44a2f94b90f6d07be1b788d106de1454ad885db0756162c2c3804f0b1258d4038821d03de17fc7fd88730b8a53ccc8441ef8a2a56c42ed858b0b0e013c8d685bd29e6354a0b8c36f0b122c440f78df503de0eac3308589082e2b3c2c58587009e09e458c817108ba4adc3008a5911a20e6cb158b0a82e3162420b8acf16321ba40f783ab0cc2185455e82790b16161c52b93a10fc658ac48b8b0b329e1bac34a81710e5907be2c48417159e2af413c81ef15f1105e2c58587009e4a9a1b7c2790b120dbc58884172b622be42878ccd0b122c644ad86e10c2a2af43cb8f970e02015220bc58906de2af44ad8b11159e105c13c85890ad61df455482c716221e5c447998f15f1223e2878cef239a2c2a3becee716c62be45858f231921105e20b87018b122c6413c8a5728d22be220bc58915521e5c58c895b0e021e2455e436f84f21dc41b78b0f15761e4c20b8b17111e1df41de921e911f56c49d38af6882f33341b7827915762c3c2c38589159a223c9bc84170d3a2c24332840321dd223e13c85c903de2bda1b7c2790ad60dbc3ea888f16261e444798acb195e473458348f38f2209e42c4856b2b621734ac28af526f22a942878b071e46184c479488f86de1f5433382790ee215ac1de86628fab026ca368abe86df15ac1b7924d139d0dbe13c836f0f221f549d38af48fab1c0c3c88a570f122a921b7c56b249909e62c48adf06de2b8413c858b0b0e15ac0b587d532aa2b723eac76d07fa198c4ca8ad90cc2284454d839f23d22aba1b7c2790b122b7c2c585870ad651b41d9816b2b561e1c2ff860115b20f9c1fe836f15b909e62c585870b1215ac1db888f077e0ef456e872d155e013c4ba871104f246fc3ea87a70dda1bac65b81f10f1a0a744c7488f95be1e441df83bd0e5a2abc8d49141142a0e6c1d48adb15c2199c876888e929f013cc9d4519885a1462447c88f2369035e36786c701ae20d23dfc14910f1099ebec96b504cd167e385944e81fb185c9ff403b934e13b43df859f0075006600c80fc80cf006403345838032160a1d5c019075507ce00c81f2868b00641a2449f8032127a4a4c0191405078600c81e08a0b00642824569803215a2304c0190c1105c600c81708ffb00643fe435f80320d7a39ec0190e7916a600c85a88617006418545af803216ba248c019092100e600c80388117006404542258032))) (q (ReplayFast.packedGroup 6 0x137ec708a111539007600e84df15ca2a7455884e90e5a0eec2af8aef0ad20e6c88f91ed15da45ec1da8ad331962b9a2b4c521223e148a2afc01d09d21cb455886e10d8218fa274c01d153a13a45768ab1223e2bbcb94890f22362ac41de954b24362ba2274c7030f2247a455884e9003a2a743b983c5077a1e244e38aef06920eccb9f45198dda65141d9978509fb3a7492f44e98cc2199ca8c8ae8803b13f45768523075e0b34add8ae70dbe13a4337801c89fb0ebc057836b09be0b340e8849306b21e845728dcf13da0d0c1e281f9271e141449f44e9af8e2bbc37082df0e06252c4a68aed0a4619bc50386f50e3e071c0678f431392110468b44df89d20ed426f911f15da092456944e983a6137e5778ad30dc21c0c3bb952d197a245c487879711a6446c5748c9728ae0edc1de872d249608ec55844678c0601b220cc2ab046264221d2d4ad2c9a07821afc6fb076614620b8c5df02e2572a160c8bd124a47d42d242a7a432519c2169391169613a44ef40ed92b62b7457b896312be1e442ba87710a1e0a9c3f34063a95a5934036401f8e5a090400f97c71675007e16080ed1662007c0318b2d0ae217ac07681a916610b060768b31003e1db41208063165a232446388c3246a285c9de866114222cca120c0ed1662018c596801f0f520e94396421f8f52165498f40ed843e1774076421f8e5a087c597816d02ba66943fe901c843f087c057801f00c62cb43ca82f916c64d0459b8b2b1666423c5944221afc64d7c8c1421f963603b42ee8063165a007c597821f1176248c7b98b370e1e2cac9cb91831676119c594421f9146018c596801f16561af439640ed81da2cec0318b2d003e443c120860126522caa076cdf50e5a2e4c597406381da2cec10f8063003e1ea411084fd003e1ea40768b3b00c6087c1108b31227a2cbc3768719003e1e444bd897726f21fac599876b1656143c3f39369054f069430e82a684431bb4c9d92b904424de453081712c69087e0768b3b05822cc42e68b2900c61bb495c8661331e2cbc59591830f1622fc5998927043d0b0629782c10e0e273cc1e8661003e0d7c1db87c116550d7e396801f0bca1ea41af800505150d7e64d8b2f085a007c2f280ed16761f441458a5d1a2a0d2453242c18e5a06a400f95671655018e0318b371656007c0768b3b331e2cbc381879131ba1cb2031c01f166e2cc4160866700c50b06598801f166e14bcc1e866100c7018c59540ed8a5e007c0768b370dc20b045988b2b2abe297c48a88c30f22191c96e42c1965603b459b8703003e1e443b693a7165e56c42ed851516524df448b891511be230c3d3878520a103b616080ed166210641bc913132a657ec1af44198a2a0b06597801f0f220b02076c01f0f2203b459782c1a74e2caa10fd78923ed03b600f879101da248c49088c3246a2cac00f87d728ea4b74a258b330cc2284426f40ed993647da00fcb39223e2cec00f8b2b08322cdc10f847f11c22cb41208b290a1a13d470280ed0582477c5994419a23e2cec9a98917121e237c88d99a1165a1e841b085df0b121f3414d855f18ae198420c88f6803f007c59544df93ae1cb200fcb391662447c59d8777003e2cdc65e8797139e1c0c370955f121e446c3fd8eab165a2464402891711a623544bd89771936519c59786610d06153c8f3981d1666064426e84df0ef617ac102857726b9007e59c911f16762cc400f977d16661dd43728b2b2abe243ca0c8c6522361e644e780a7814e1fea00fd11f16760edc1b0977d16661b94595801f03521cb200fd11f16764ed4aaf8b2d121e007c88d973d23ed007e39e80130b1a163c3e1801f2c021cd2246c1670b6d11ae163848c881705b475a43fd9e12167a156c1070a1e05744f98f39076e373cb268bae853b062c3168bf883a70ecc8f4911f199a1f4450e86fb03160ab414e87a713da102c2f0800502da1e3c23581d328da15a41fe900488d70e64235440b87660ab414e87a713da333488f818b23d261a4145816d0766447ca36917b0ad10a76666911f0766062c15687d1143a1654c8d85e322161eac87241d38fa21e1c91f81d305390ab61d9991b199a0ab214ec29d081620aa2c5c6fb29de3992156d1e902da447c0c583b707661c64be3946d22f615a41fe901d0bc60ab4a33842d066a4fdcbbd89b487fb325c49388050b16026c0b1827915f22bcc0d183fc8b1700140d4815b02ba0a2c2f589d9183115a638c869d0ad2162c002815b02ba444c4e786671831162e04d8f2302c609e40318af88ad31c6434e901d203e001479145619fba05f47a2451b83461ed228cc717078a0aa4be945118df616841d9925e89630ef464b41c98ede19bc36f8791124a248c46a88d31186356cabb8625303a3524ae489fb0a2210f40e487ca84d74674108826a86cf14f422b97c286b30d640eb898a83ef1e9c52441e393762b62076c2410c2100460b08b3d03c6311407691a917c20f1400883bd14b6249446f8367188e0ec4249847b03be07dcc228c4088f70d5c800833d0f4e0c9a1b3c1e3188a00440b08b3d01da46a45f083bd14b6248c46183c5059a1e4438c86e10eda2654bdf839b06ce024c61f40ed83c603b462242cf8f2e1e220f1d11f188e078c620879708f61de43ba8b99059e30fa23dcc47197a0042167c1611c462cf20f1d11f188e) (q (ReplayFast.packedGroup 6 0x28c2071c0e31e0a027c19290c70652422413b872d07b60a4a071c09f01a628c486a40cda1966274443409f81c643542f2809f2e1640fc07180cd26023ffc0c78566819b038c2f2903f019a157c70f81492d763ffc07c989f09823decb5596a3219a009c0108047090e42b40c88037218e41cc19a8319143627e438d90d908723b7c3d48c2c81f340fcb5d8fff031e3c12071d03f013e07f407c90cd098203e486681e521a6149c81f809f019a157c187832701c5079607c90cd2d763ffc81f818f09823c1207cc55f207e387c02383eb02925aec7ff83f31ef600cc24a90ad031e0644b5596a31e0a431c013802101f20ce43b48a1b00ae13bc0f2843925b627e486c449587d6121eb5d858c87e7027c19343eb813e0c9c8698437207e011c04f80cd0abe038c0fecce51ffe06442db40e39ef6434c071989d03fa09fe856820704fd07f68698f7b00665ccc81f40e3a07e00cc09f9295215a40fc09f81b103fa002a04fd03f019a157c29785490ab2156c86990cd027e011c21b85531ef600cc2cf90ad0b4a3aa407184ef212a435404f85770c2a627213fc3f320e5027e7bd90d3086e387c23b809f313a122c24a8487219e19ac782827f1301027e09f809f0afd038e8698437008e40fc09f85e52602435425584b501c63c1423b848b2e3a432cc4e8819110a0faa255d301096a12aa071d0ad1ef600cc869872901c64364c6c820f1016521c44e989d31024a0c30f87190cfd16962cf85530a921564866903f0ab6157c2d29301096a4354782975b031e3ffa2d2cf7b21a610dc29790d50b4a627424b8615996601b40c545a5a536039c07589571ffd167e2a4859f0b4a4c022c6c58d0b6f0c9486345a5a07e0c9425a90c7032e3c122cfc55f0a92387c4c180af0b1f4354167c06d059d163681f81911ffd15de459880e819b033405f8569a19e159e25a8f048aa7154c70f856183ee45c2077c14301de387c100820f040e422486c90730c6226a22afcdcf09462d5c73f80f712ad153e3d482df0009149e22084ad219d12ae78290ad00ae4494255885d211112ae81f8197066a431a065ce1f019a032c05f90cf212a3c14b6986fd048e25a21f9d0ad1c3e0804105820f2112425486c96ff07e51026023830f0627130486642d38bf647ca168c2d306250a0621b843d219a0fc486540a38502028c1ed90ac850318c410c8e1f01de03c407a958105060a041c540a390aa434c0a08349087a008401481bd050a0fec10c8e1f05a262740ee82511686187c75480a3219e102423b87290c064352204c409110a2064c4c84ab1e09028e75481bd03ba187c7bd86311c3e11f405184051d6e3ffc2da80ff02da4504ac044059dca53d21f5c3eb08661012147c5270c0a054c147452788aa18148f945198f3a1e8c2cd44f3a32601b2274c4552a11138e300990680c3084c030444d935e178a0c1c4f311263ab20bcc56102f2060c799437b962a39a4752819d1d16061c79b434d86f60d345808703089a1b84271880715e1138e16782cd06f6138c396834d23d22ad42268b010dc2295c2748ae515fa66843cc83bd22760e6c24983c501260c9cab5885886f70b3c28c8a5706f61e645724519a3d230421bdc34d16020b3c8f48ab5089a1f4c52b8ae53342248491a84e915fa4b841cd837b0a3113a6add82ce89c70d34580870323d22ad422686e10c7e0eec1cd84e315ca45543cc84e906f630443e9851992460b3c226834d16021b84add82cd15fa184c3ba809311ea21642858c2289d30d34580870323d22ad41dd84e315ca455449288d50f321134370863f07360b3c1fe82c51a4256ec1ab81c715fa024cbdb88590cc21e84474861716d64b2c6d144e3889a0d3458082cf09c6295c2a78af089c747a41678a5718210b3e8f48ab5089a0d3458086e11f7a344c167863f0e590b3e27186b5089a2a848f48ab52a960b3c57f44e3889a47a47de8d13156a0d3458086e10e061f721a6cbbf275e0dd42718ae5156a0ef41a68527089a2bfc90d892110ea28e4396945514ae2a821a6cab5077a3044578834d284a22fc493925924362bfa271c7990a5e2ad41de9279089a0d343bb850d2efa2bf430984e915fe1c1c9b68aa109c635fc4ff8ac70cc20e6cb1544e9956a3ef434392d51afe1cb45508d132019138616f87d10e96276c15e83b32471137ead4975709c112a6a8c8aa4889b3ef458244198966280217dc1530bf60bea155ce831cda064c74d407b86c20aec15b8065055601b414d9131057a0d843d082bb056e01943e4878301060aac03d831129f601b4305865f23d20d8415d82b700ca1e8404182bd055601ec188816d00da182c25a87c90f0653ec3a681f5050a12a452783e1066a2712155c2bb056e019404183610f421f2414d82a903660f4c3468c9516a629ac226407b80ca01b403d41ed8f8e1f2410e85930a0a05ac1f3401d803a2bac28c801d15d65e14577801d15d60ed4274872d05561bc438884df078a650c93397d303da07c4b6983af03ba1062274c4df15ce1dd400e8aeb15620eec37882bd09d22bb4966856715d113a655883bb09be2b9c3ba86d32011137e00e8aeb09be1c2c383872d30d62ba226fc6e9003a2bac55884df0cc21a44340852315d213a439698e12afa2a72274c6e9078a388cca18a9d03be55a4aea864889bf1bac26f92ab0e59) (ReplayFast.packedGroup 6 0x28c1df801b216240147c0821106364e844b382eb01d61a1433d954081230f4c1ed81b3055208640c8930f03860f640f291e90486094c12885050372086406f80b90122008c01081fb0b0639644c041fb91d607fc15881fb125a161c90e41ff8d961d842638425067d07ee14482b1042224b419f91a1243906e61bd858303710796a36917b0ea656520e1c191055206cc1ec80df07b60f4c3a587a70f4a084419e93872bba4824902913504a206e42c1837b01471cb41df801b216242348028eaf1f02080417580a2837306e439683bf21c906e628484cf1d4d064615483d907b60f4c69089eb092611ec3d2821082f705740ad8c1882df42fc8db907f00a904260848e59112504de1f8813682130424a634131896e2ed406b8968825f053cbb541098212527406983c5021b625405c410b82ba056c60b4109a93a373ca8940b5816a1412080c79f00261f22066c759123d032e0e18f6c8193000c0e740a381d605ecaa0409f840206e41748d3f11b5011e87a85d28037006c70f80471e0a030c05e80c1219e3aa484a90d708324352023ce1f1126006c75480c90322433a00dc01b013e04249808047215a032c0518f04808f040404f80cd313a006c869856d0212433c22080471f763dec0748033069209fc6af40cd808e3eec04f90d30212042c29a90cd0a5e006c86b80cd2601042e0238fbb02023dec41080471f7604047bd812f01d2027c869801b0bca0424867844121ae042c08682df000a1ea410685808213032c782801b0bca027c86980471f7604047bd812f03ca05bc8668535224a066486b80e11ffe07ecc4e844f021204c486a8ea907e608220fdc0cb008e027c8698fbb02de433429a81011ef6079489280e121ae006c2f280e9025e010c0fd8109219628844458889104622bc085810d0a9e16020fdc033290e1ea41f541e5813e434c21b90cd02df12b486b40cb8196435a084c44f03c9032e04f90d30196110413b40cb8036027c26090cd096a433c98090d501960234afd85b1261247fc00c93588197034c04f90d3008e3eec29a81011ef604bc0198e1f1ffe517475480cb0212114c86c907903fe09fa084c0cb0036027c86981011ef6011c7dd81e501d204bc019804302f60204b41810907d205ba0f2c1fb04fe054402441098066207cb8340cb813e011c7dd81011ef604bc865989d08fa101200dc09f21a6011c7dd801b21ae14d486681090982032a084c09f21a6011c7dd8535219a149c86b40cb8212006c297809f008e435c0f28f0521a63eec29a90cd019604047bd812f1c3e028c8568a2720e606647ff970d1d6e332437e824b232a240a0f2c0472249028e0238fbb033e079200dc01b0212011c05184092249028e0808f7b21aa435c2fb8f0707e6028a00dc1090036011c7dd81011ef603a401990ad1abe027c86980471f7604047bd812f04fe62742bf820d905a22ba00dc09f21a6011c7dd81011ef603a40978059088210f42228281219e432c86c801b128642b40908833105e21c4411820d25b6551c2bc8350841b5adc98a848b1d6d07961e890c68213027c86981011ef643540238fbb01d2079408482df041a0d342fb90d6841b027c2c741e5820207947bd804710423eea0f2c0471f76027c8698535219a435c29781e5019a40fa0ffc20d07b64252066c0471f76130478281991ffe5c3486a40cb813e434c0238fbb0a6a43342978101313a15bc06580cd10b107960d3809f21a6011c7dd8535219a435c26091248197435c2c190d4813f079404f903f019617940238fbb02023dec0978033008644940c6819508123ffc8638d1d00ae07fc94a809f008e0c6486790d7224a10d4189409f813e07920ffc1ff0416422419190ac8813040470f88930cd90fae01996832486001441396fc83cb011c7dd8409207e435c0c68fff224a0fac70f889321aa5bdc2d881e522f617448ff87e52cee620a204c0471f76641c90980d3223e3c1486b819921aa5bdc7ff43f383ca5bdc057878100090faec888319808e44940c8c4b521ad040608080471f7606447ff831901a606647824319a1aa040468390d685eb180c98e4191af2a040608090d7008e064424f8611096a44920c8c1912c6602bc86b90d503cb5bdc2d890f483233ffc81f8047031a3eea080d03f008e3eecb4f818d1ffd038e2258519271503368cc911d29da195c7df40cb818a032c7544047808e435a051d4591ffd027e30090d4808f027c07190ad03ca3ffc06685fb0a92627cb558f7b02725c2486680472d72433c05181011d52036451940a3a15a0804105820f040e09fc844909521b241cc05190ca8203040497390ca819b03340c88ea9017a03242b44277896a433a066c0cd1d52064604f80f921a9033607190ad21a605040f281911ffe027c0a280cd219a156429388b5064e039c7bd84ad219e09dc202847d2196102413f968284ef00c485690d30282627420484c104fe5b9c782880908ee5d72066c1e51ffe00c407190ad21a606440668a4d103259f2077c561064d03360f28fff0102064407190ad013e0514105820f01de09fc84a90d9019a0c4486741e583ca43520fec0d905ea63ba0f2c0f70b622e3498440e3813e387c4c18753064a038c6e78191323a03dc0f28eb70b624c24a78839083cb036417a8f068323027c6e78f7b1ffe411ca2c80f981b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2ee02a802b00aa447c5538a9b15561b84aaf899b121e2a7488d8c9b23d62a92054c7770e061b843cc83bf077a57343969803152d025e254872c811f100c1ff94c080e301cc03880e101be1c8a01cc99f1246241445681990a7100ae05482bd06c200ac396808f11c200e41f3408fa3d202a4015801f01ba02ecbbe911f16da025c5ba8b210dca200201cc0a900561cb4378836101fa1f3434d829b2e7a037493c977d057a47a43d0911f11c211fc0f080390c160afc28387252e622954047990900020c6c73891711acd03f606e82b7015202ec01582bd0de24b348f4801f0e5a004c9678b2116de2d6c383805081bb02a405795c301b902ee01591e9003e179415e911f0de24b3406e8097076e04a405d839b0e5a03f45ac815b0352129a07ed1e901fa007a094d11f164e03f647e872c8177179404b83b7057a1bc496680bb23d2007c1cf801a812f0af437892cd01ba0d8404b83e481bb49e41b087a129060b3430b87b1053902ee93c83610f42447c05d8b2729060b341d786168177447c8f4801f1706486c490887527ba1cb204bc6f1057a0d840ff826b012d02a693c8a0a814b1c3c41a402b826a0d8407e82bd04de1bc4966826b005623841e68097960605143d0921d036e040406c859d037100ae15e86f1259e00aa047c6d9012e0b72015c0fd026a09ac15e826f057e0d841f286f1259a47a4bbe911f061a0a6c01584911ec654e40ee81f91ace212c07b85a9321100ae1b0830d053603f409a82bd04de0afc8f4911f011e00ac36c832f0bb25cc404bc5c301ee16a2015c361061a04d407e826f057a09ac04791711a7a0f9419a87cd0d320a6c1849999076e1bc496691e92efa1e8488f87a90ca6049c2ac8129108200ac0ee990901ba02a4052887319660fe4016402b81761dac1cd871900560714a9c8413038e096c04b85d91ce2026c18f82c7225e21dc43382f3087e015a047c7cd0d321bc46b3808f02ae05ba186c0fd026a09ac15e82bf0de24b348f483610f42447c1b880130b2e0524186832f0ca61764b9882dc861b04d400980fd04d60af413782bf06e2165c0a481e90de24b348f483612efa1e8493c849105ba0c341a181f91fb21b1443d430daa160834964990885bb467411b880306850afe15e836107ca09ac37891e9223e0afc967816d0de24b3493c85d305ba0c24497910f25e61934420919d06c90b7600988490bc64f5a15fc2bd24f25004c97887a84d747a41b087a124f20af438c807900e201d434d830d12c21cccc978ed300260a3c2cb84e90bca0b742de840b20ba3d3485d84df214504d615b80fd04de0d843e6973d057a0f9c47093e3245e04d439380e11b36359c486826a826b0d8415e83e711c21e8493c8c3327c65df47fd82bf028a04d496942bfa7c648bc27f9316856f0d8415e83e711c24f8c917815310ae4c746da40fda4f20dac15b87a101f90ade05792a90f6209bc343829d86d602bc93c87a1059a0a741fb84d481fb0b3407e429d8f420cb2074c0e91a3d0a363a98eea8513235ca4742818fa6161213fc3bd119d09de67a82be82f305e43474259af8e3d9a125cb6b1811032626280c8819b1d4406640e38a96038a026c04d0919091e70285ae81af1b5c06b42418fa21c22106c767051908262ff846683ff0f7c03d83e083f74dec91141e78f2639da0f2c0c71c6d070e060936e835b0cac0d641c18e3223320c8c3a7038106262878fb082df1c3c4374139873a0622064c0d517ad028e5b5898e811f1e8493c930f022e0e044fb80271bc2359a03dc3d9003601ec06f83db07a60a7c051816f03ce2d4c977833d320e21a4ccc93c501920e2c141969d01721cb43898471011e0efc5a19251057a064409c40c987b60f6406f807b10d24f1405183d316a6641cccc816f03ce03240e182a90122438a0e1c16d0b664c24a7b829d2215064685882e920ed05be05183d907b60f4c5a9913500f6037cc8383db01460f4c5a9999907b221a49e2800527c6032400d82a9099e4392064d6072282120a051c14500f6510a048c3bd077e090203dc07b03220aa40d983d907b60f4c14f930f0122028c39683bf019245ec8f6816f1536015454c81390f2261948b985c9153d05be7a48f6a82732a9c02a956d15450326051813905521cb41df809103660644987807b07b20f6c1e9829f057a006c8588f8120ee4e844b3906b2d42081cab680c910d5028e15e83d307b60f640d982a9032204e403d809101460adc282816f01be0964123930f0036070c3a68b530b9e411c0f286030c022e04267917b23da02acbcd802513d207e420a865508b5070e89a81c3099e38ac0f287ff1c0d0796802817d1f01070eb4087550eb20cecac08e07071505be12c930f067a173c0dc90470b06070c30087a50c761a740b741c38c06160c0dc833d2d020cfc3b09995175106e63a5833282730f641e9914c8147064415483d907a6028cad583d307b20aa40c880a303664c3c2c185c902da2182051c1b3261e03aa048c1b303224c3c15483d907b60f4c10c85050862070c15e825100f647a40f280912ec6028c075c01b099e3abc0c38f8081471cb41df801b21623abc7c08f0b061e4e844b3803105d604e405e8a5b0e0a2aacb5489250dc2234c25e409187a60f6c0d982a90432064498781c307b207948f4807b04a20af428280910e5a) (q (ReplayFast.packedGroup 6 0x2c2c42c86e708063a744ad84d7215e070400e8c9b162104a68e68128835b041c79c41298252447c0f181ad037e2b7a0f1cb0b037f0e740df41ada23e06b40dfd7c700a906b688f839d06e62b3a0a8c3b3323503468f48abc814b01b495b408986ae1f440a8808901a21bb48b983cf05660b0c052899705fe08d2068c089053e025c3b9917b0f520d240f181ad0e161c1c38180d10e5906b60fd91ed22f61e443d481bf15ba2b343738403035a1984135820315ee11849c1946715d5080e56e87910fde17242ed914b0fe21fd4575874b0d7e61ea0fdd1ed22f61e443d48b0915b22b2438186e32b4e1984135946715ce08841498af283c7022414f809722f61e441a4834d03c62c2456c87031dfa29944838af311a6646ccb08ac883c71dcc3c881e30e0606fa0f1c01b069a1e4456e81a31dfa2994483890115ee2354450991b159a100ca4782ef05c906fe3378622811306fc04b877322f605443d4834923fa44d437d826304ca026c3f88089046259c439692d30e160eec0f1851b0bca07ea0f1c1e315b907ee1a682cf23da02ac0278f9a837f45ec10d82591c6a06fc3e8815107c6335c19295390387224c9f7415180fa0d740a8807b06ae0f5c7838f6682a30d740a8807b06920f5c1e8835723d2006c04b877303f6259c101891309fe038413480910385080e03e922e83f7054417984ff0e1e0d9a0e1c6cd0cc2271a068d7c5161d01f603e835707a206d41eb807b1c5603446e7935b330a0e2c0108893040602e2068c35707ae0f4404b91e900360d8403d81b506ba03449d08e2b00ae244c21883491f020bc4177907704be080c1798eaf26d61cb44b381fb20621c2c1508f0b06521ed46a781c284bf06d4489835d06ae0f4403d81511126097c138816d2a7233243628e350b8e13ec206849a81a30d748f6858b04b253cc138407d87a20f5c03d815123d2006c1ab809706c20d241df872d13ca01f44b393a104d2552c11883bd0ee6034466789ce80fb006c1ab809706c247b48bd930f2f8a1a741358f9305de420418d807c852717743f7427187160ca414990310e5908d69f78325043f09c420e40fdb182129407e41fd81ee64740a281fc838b143c0d288ff113e1dc40d18a6525ba19a4294820f058e0b2caa041adaaf24dda02fc15100bd064648a89232255045644f88a32236245489540eb85d64f1404b40878d7e0a5a02fc36100f60f5c04280eb19920d7427f83d131de03640438a25038a017c20686fd032254e40ee9759043e05b42dc91ed022a2dac3c681ad046a0b7202fc6fd0cea5cec29d816d00be0e4210fc6fd23d24bac30341c5810a03acc778cc906ba13ea0c3cf89281a061c00d40eb86ba0214cc283d707a201ec134825923d203aa08ac08516d60f5c1e8807b112609a4afd408585ce0364783835d062604544a188a90e7e087c44980852da611940e287fd2725087e1e8821f06520e2a10fc31307ae0f448b0807b00360a4c186411586260b9c10f835d07ae3c1c03d811507ae0f448b0830281a30a4c068829486270d741eb917b06250c0e00d961512ce088e7c4817d20dd045606c82f509f602ac0108115208d087e1738f0707ae01ec10f8733323e1a7c10d94e0843f0b9c783807b01b20f5c1118943126622a439f8873043e17dc181431385ce3c1c06c83d723da0c4c9cd80aa843f03649c9821f00460774a70431387ae01ec3e882e723da4754055423596d601ec66496cd112647b411a8231061b40c44eb42e787ae0b9c00d42f387ae4dac52589432f850b9e1e883d724120b9c1ae807b04b2133c34942e780f609a216ec3d700350afe0b6808d226203fc0b44269846209a43618202856f46dca80895a81171804045429d9f223f4c85f8de7212109ae791963112b5087ebf4881a83f3373c9f741e18b0605320e2c6d50d9623ac263417181aa45049b3416f81e208cc53941578b0656aa094c3b3003503f6944801081bb605c207844f0c0d02ee10485bc81532644490887505ce22fc2614097a3d2025c54f8a9b0a1e631c54b409781ba02a41a680bb01fa1db43c88931126a04a454e8571275617a42f5815723d61fd4354857b0e16198404b41578eda248c0ab892082530374054834d017603f43b68791126224d464d8aa50e0e04a48f585f12756248c49085eb02af230c91a93eb113104d64898ed0825302a41a680bb0aea2a6a06ec0bb21f203f2054c0dd153602ec07e876d126224d42e38a9926fa245c48a890f11be230c88d8129154e296c0548a9d0a2a05c4552924d307e4a8c9a6857909b638a2094c0bb01fa2a6c2e38a9926fa245c46a8129153a14540b888d1154a2e7c55141298b8e2a6454d80bb01fa15bc627845f0cc212ec55140dd8bba02ec3d4846f227a0374553870f09ea181c30690c302a6166a06ec0dd01fb02ec3c88aab01fa4c94cc785c90bba1d4454e8a9b31aa15bc553986126f22a646578aa281fb02ec07e85cb15320d3454d812919362a946798aa30f0e1bcc3838cf502b24cac54b87a714760b142ba8791049217c41fe8aa709a6238c3964129869a02ec07e8a9b0aea172c54c87a90fa62a742ca8249154e1bb410f85b1137e405478b819d031e4f2207ec0bb069a44f454e85710f5230d206ed13d153a6684490923508de1f4c2ee8a9b26fa2a64275826d133a111cb9088930939) (ReplayFast.packedGroup 6 0x74c8e695ab03c65f1c0318583075a05b41d9801500764f3403d822704c6087400d830103f500ee00a816d007601ec2a8403ba9de00541d9946d007605b437d97c70fa207bc0558bd900465d644fc8a6d1c6a01e41f3970131b2088c0fdcbc1073a305a0f7c0d907ce0f8c192838883c71bec0e991cd28da5f0c1d982bd29c24dac39989f9043a008c87e872283ab1c0c15a871c83a70824ad5406980d211bc2de41c18f3214340e04027804e008449b804a83931e8418e41c18efe4db20dfc1631479051e27595b10b8e60e42ee82bf028e181a0d7c357038106b61ab82cd0f4a0f14c1141358bba0f1489e8cf50f4e4e24104980d0aae4b7c04680b70269069650690608313115c070804882f716cc61141618dca2c220afc327092504a62a181f6800f001ca3540d180e2174a044c05f03fd01c68f483b3011200542d08071223e05b40684089811204a41b78de91d3904a6044807100760c843c8911f002a00140af9869002204a40b08bb11ef20e741de8b55078a43120b0c4d70f2248ec48d8926825304a45fe415f811209e2094c7030fea448cca640ed803e39544e7408980e200ec190801503461e440d48f590bd61c1c46488c51186446c96e94890cc20ef4240809080e30be41d8803b223e062c6908493038e040c038988d14ae02240d180ed11620a2412495bb197103b63c8981b113e229c88d888d12121fd438a916d25ba1bfc3d293a48113295cc4683b10076447c0c582f9002a1f44008808918ee03b438a8927100a1212076ca57290a165424980af0f4a49d444184f9035216b482c408988ba1cdcadd8c7280e301c41d884931b9e0d5c01d911f03160be400a80890756057c2eb83b713da0cf4ad687a503be03b438189b3058261e463a40ed98ee3e9caae408980e20ec42498dcf02060d5c166911f03160be4057801500761f440d1803d011203b43d386171106042c0b681a91fc503b63c88ca73036227c88d867d29121c545b383b714e9022601d83b1223e062c0d1803d0ee2124c08183570fa211748f280892b763292044c7712b5a07dc1db850b2826296a038c3b10926373c00a915d223e062c17c803b311a295c28180710022661c5fe407194ae62341ab803b05f20b7c3c8808917da27444ea8c0b00e21fd4a4487150e160edc53a801e811300ec3b88a57311a0ec4249810305f2479401d88b10492302a038c1a31246249c461880525ba3bf42f485eb0886083c26c81ae807b1dc43c886690a1e299416281a506920c5444f9830802b00ec01e8015012e62340579341076247a488f81c9069a05ec04480ed08ba01c4396870b0f2234841ab849303aa373c17e83b70fee248c49081ad241621d45579115075501c61a68791156e2bcc0e28ad8802b47a40e4872d00761e44094839b0a4200f400a81c90e5a1c2c01d81bf15662abc0d18070825300f400a91ed069a02240bd911f01da074c01e4015807a0724396803b0f220054c8d4089807a0724396803b0f220be404b91e9011237a400ac015265902268f482f9012e0724396803b0f220224c6a9173002b005404d4089807600f42e6834d23d207243968089155e0eac1dd80a8811300ec01e85cd05f2025c3b991e90df20724396870b0f22447c0d1807115660eec29087b507360bac8cb917b057a13840948f8a80e31dcc3c8850f332e062487b403da3d2058488f83b322f61bb415e803b01120f9c03894e10392168c108946d0ea61d2cad5817b068605140db85c9007a2b120b0c17b00762b340b0866f239a2b220b0c03b02f62b340e4872d0f220ecc8f48aad0776236449197c722f6230c00d8097159205844fd82e130ad0726a75835e83830f140ff41bfa3d2026c9a04181809e182a0bdc17b32ae05ec3768477076613f20bdd46d0f0e00ec0bd81bf03020d320dfcdf528da1e1c0bd8b090dce184c56e803b015e025c3b5879123d22bdc04d84610a1e0ecc37d82c710265fc4ca782310e5905eea36803b0f2247a404d817b077a476a0bdc03b28da02bc04b87510f0e05ec1a69325124206fc90582e303dd06fe8f4809b007602bc04b878715b20eac4a38945039106b6379803b0f22068c3dc8cb10692214a0c4c7430e8a1ac20c0c79116122b74679971503465574330871328ce2bac3d288a482f705ec56c866f2b1a26ac473417b89ae1c0c3718791215e480499989e715ce2bcc64d8b0682ab11bc64e4129a7da20dc909884f02aa0f9a068c15d0c3500ee88f80d12b0a47a409483b323da216401d800502da05ec02a8ffd073a2ffc1568c18807703441d993210ea2447c8bd812923d2561402a87d115be2af457c81810f2e148c588824118ae48ac01d82a683030b1c0c4867d24761cb45db895a82a304248b8964d138904a60a880d1a23e04a406891e9030204a488f81ad05be0d020d6d11f17fe56ac2e4817b02da160c02a806303590606288911f025206fc1d997c728da45ec02a8751030200148f48bff17de12446158107082a100c91696331f0d0606ad58129037e447c55e81810b6252520c0d11f159e2b7c0948abd075245ec585840310b206044ad84d7220662048794181875220548bd846f0dda25d4387872d030263141df90da837f447c8f48c18825304a488f83b32f8e006c1ce8054825304a41ba911f159e2b7c57c83b328da56ac8bd876b0b92))) (q (ReplayFast.packedGroup 6 0xbe202dc66705ce0c743c8870301620ef48f191db297a271c0ea86630416248c21b80cf028238a402d82c71122511429883ef2dbd02c633383750f221c0c35786df06ba0994add8097058e0ef48ed8923124214c443a801d266e56c4190409f8f221c64370876d013e02c406e83bd315903763d4839b073e025cadd82cd04d63bdc58340b18dc21db448a89232e521f6c46c8097073606bc396409f8dc21db4ab986670dc21c0c3c8876d10fe23744619845305e192c820983f040210dc0a0834901620ef44ca81d507360e7c04f80cf012e5edc71482cd28362552058c6670dc21e441de91e2815702ac05891e90dc21b7c182831502b656ec02a80e31ef102c605591e90c82037400d80b107460e8402a95bb0f8a30ac60c877514ae40aca0c40b18e3202ac8f4864101ba006c15182a1053e0c140ad839d00aa56ec1ab8a0707ce069c05882cf065a1a7447d901f04e657ec78f40b1838e0c54114831f0e0a1c643d280e3292e2494490892711aa46e49388875107e1c4c92e865b0e760b240ef86250c5209f4330867107da02c4a33808f023e0682071c74107f903768f4839b075e015406e917906090376517822f121d02ae8f482cb0dc2038c00f408f95da023c06e8b5e811f03cc055808f181902ae18680ab27e60152055c0ab061903ce487911b28ad037606e83c701ba08ec38b830d14524eec1da805517761ba41d1937f121e48cc1c28ca91222256c381823881bb037460640e38e061d3a06ec8fd061902ae9de83971975023e186988b18f101ae60b82c7178101963c182028023023c00883b520a21c1c035826900ca2fb40158bef0f22475ca49401180d609a40328bed00562fbc3b687910022198406e89cf0e0e573436e806517da0af438792b90e5e134c05540dd802219840328bed0056038c5f7401180ca2fb4015801117dd01ae0328bed00562fbc03583b501ba004608289cf01e61a045f4861300221e943c8850d230a4cc435b88ff058a0edc1df888d0a7e007a082d1eb1246230c8c2801081e701940718bec81bb01ac1da806517da00ac5f7866101ba273c071c7a52a32007c1df86b7002103760328bed0cc201ac1da826900562fbc3b68791137a27048f5866512462fa446186eb25722f9c2b880ab03ce4eca055cbe723d6249c4029227155901ae134808f14ae01ac5c5408f97ca023c5f782690d422ab2047c06500562fb2032c01104d201944cd83b480cb09a43bb91c5121e446c48b88d30e061b8464b9457076e47ac032801e80d70e8c556406583e6273a030c08b333100a6014807322de0b4c3514029829621a40828591005204648c9976506da0ebc168402990d20414032814b23463e9443481050c02464c01485fb0c0a1644032814b234603cc09680dd146e023c055885500c201ac3ce80e3055e4a2456540ab81563ba472c8838825b28dc2529339025a20e4b8d410590d2180430285fb011e04bc03d8327020a12949448057128201f485f90f322063ae47e9843b0266386a082c869025e180430285fb026e041209dd01d1fa6066478e4137889604dc217826d191a3bb49d4871317b1041664684c881574a24566408f89c65e541938222804b52749f480d901560094b69830f208e096c12a805720323e3c78d907d0066030410282ed051e023c884813b2b42202cc608851082a187c0e7408fa7d23e3c823949d04b641f4176825500ae0814b698f1b018200cc06c80ab004a0c3c130981721e20bec22a837108b243fc76e91110c7a18846498c63020a023a17dd3e9208e0bec887428f8862103c878843d08760a3a176c2df05da017c85e428fa1fe0a3c884434b9b460d2a02cc05f00f9002e02c82eb264615f4005428b860e0a2a1b9c14f10f10dbe6e7840086d74ef48e28cb8802b005434b4367802a133a1b2c01507490d7e00a872a86bb00548334351802a275a1a0c01531910cee00a904a866700544b3432f802a4e82196c01517f50cae00a8d1280a700540294329802a2a52191c015224d0c8600a980e863f005453c431d802a25b218cc01516310c5600a8cfc86270054636430d802a331a182c01518710c0e00a8cf08603005460742ff802a2bea17ec01515dd0be600a8ae085e7005458942f1802a2b42177c015162d0b9e00a897085cb005460d42e3802a2f72170c01517990b7600a8c24859f005468142cb802a2e22161c01519890b0600a8cfa856b00545c342ad802a30da153c01519b90a5e00a8d00852b00545e24293802a1762144c01518d509c600a8ba684d300545f84265802a2c3212fc0151941096600a8c0083af00542ea4189802a1e32063c0c7253104761d78493023a1b3c1d783050892052cad99443313504761d781d7092604740a597c3031214f2124c325064e4f12120c4e71c0e0b6a11ec703047a1b848f4874f003d08f600a870316c22c9c02891e9003d08e63ed890f2236668448b88d314de515c8f583b716be42ac660423582122712113c87527b9088e08489ca844313d4304421b88de17740f7407191da5f6200ac01500e1080e7ad921083f70fd4016404b804e1b6c125823d0472012a0f7c5c10b7a147412541e38f7a10420e9c7a10fa602bc52b83f72ad5055e16383bd06fd00ee88d93e11021005601d85a123d200540b6815d02ae4072031d1e9172500ee88f8ccd1bea) (q (ReplayFast.packedGroup 6 0x48c0a481a48247062c1ea830905361f3409183d506121f3403d83cb2bae01bc03b91e906c66664af2874d0f0603dca7d864f2d9e293a091c07b07960f54aeb8baf19da1e8419f812316f253ec12b824503ea0ac20cdc07b0796106c04583cb00f6028c675899681470f2c03d81a481170f541e58cf50f4e145403d8997011a022c0dc80a2833305843ae8013242506560cd8fd282c31d74a5540e1843a08fa06fc0e101bd04de02180310266079206fc0df01a63fca08fc51506f20a0467a87a7011a1bac0c480a28237234c0f9411581a2443a071cf170bce3c52067c0290039022e06a828304260a2cb4e404780520074a02804680cb1244b78875680731e841b080af075e281ca41859103d900a603e83bd005201f401c885f012e1e643fc8921246a00acadd808b019e1f6201cc02906c200ac3cc807d05de1c0c0718097058e0ef48aa8923124221d408a81df05f214342f981c11ab60bcc35c82652a9607d499b86f700ca1cb42b58038822b01f40718029022a1cb41548231078a5f6a08ac02b05de1c0c1de9155124622b404b81bf05fe0b1c3d083610f3214845ed839b02b204541a1876705b20b5c10687df0b86160c1a682f90a1a15b44f193c8822b22b4163811b05f214342f98d5b0a720bcc132856b1eb5038e014807d140e071cadd8265015e00ac1778703077a455449288d51c061b7c3bd82f881630b343d083612a36024e12483428053045405883af0bea02c41d7811f0f3201f408a872d07761c2c3fb8925237214bc1248029053e01ec15d94bb01b602b49f785dd02d900a608a811f016214bc1d79955140e071c249835906ae56ec0e8807d07ce06cc282802929fe006c297824909260d5c16687990e5a0eec38587f7124a235449180e30f4a04641a181370632099417786df012504de49288d50116024c4ad8b0b2f6e1c4c21286588127024c0b190151f3e14d4212900a81272bdc0498af281c71e64071826b0d3a5edc7ea90c1221a407c7308b0b0f5a14cc7d140b1823e1e6403e81150e5a0eec38587f7124221d404b852128aa0cbc058995705dd04be03e80970a420ccc058832e823f0d3408f812f12b60c644cd8ade825f1e6403e81150e5a0eec38587f7124248d449188c3025e025c455852101620bba097d5bb025e0bbc584947515b904be42d826513362b6208fc79900fa045439683bb0e161fdc490811f0fe6025c08ec11d140d047e1a6879900fa045439683bb0e161fdc49088751246230c45683190ae2047c17c850d22da644c8c280390c8a0bca08fc229168a4cdc1cd8097023a348208ac07d055208c40798115078a552c07182f33286077c47d86611222101c17f890b05e1045603e80f3078a0aa442f9263012d03ce1de807c81c70bbc02dc05b0631033e3ba877715b1026e3b78665082d011e3cf80af29060d6c1668a570026185c0238e5881171b840b0407d81e6007407180cf069a03743ea811501162abc03e860d0bba144a03ec0cf069a0374079801d01c61f5408a8aaf0eee16443cc809b005217ec470807b00fa141455d9501042e1b8438187bb00ae573472f80710539045606e809b333103ce07180cf069a037404d85890f3e177c304807d0f91038e067834d0faa13d410484eb15762ab4071801d227a085455940e3819e0d3427a8abb0faa13ac5568aaf13324df206ec0e3157a1e4408a801d01e6037455940f38faa2aec3c8876d019e0d34ad8813501e61e3cc5640dd81ba1f5208ac0e315762af43ea876d1d55038e3ea8abd0eda033c1a680e3155a1ba408a8ab32632477450c801d23d6453c3c74115819e0d343788280819f045408f8aaf019e007408a87d50eee06444568599276a1ba40ca9418819f2abc3ea8115274e2acc2f280cf025b0a4c89e40cf822a033a08fc0cf0021045655787d50f321e5c00e89cf022a2aec3818c9b24562acc3c79604822b1e5c4e78791157a026cae140cf8faa2abc3bb80cf157a4e9c559811f003a3aac286856d022a2aec2928a2307f61cb431c870b156e08ac8f7411f955e1f549d38ab3023e288c0678abd0dfa1f5415e92cd068a1e3c4e78c65156d047e55787d50eee32f455d40cf8faa047c0678aba823f1f540968ab70dca0af408f412d8f221f5455793a71566288c39686fd013604b4491878f292d04b63e988c330e64b7400e86610bc2264c203411f8bca2abc0d187910faa15ec330840681c711fc55e87910faa038c2e386ef0e1e086a08cc7a5015e1f4c48f40f386ba02c404b839b01e61f541668d210f22016c0d6872d11b2024c0ed826481e703cc3d4835d0e321504487911b19c103ce1ae80b1012e0e6c1668aad155e4df448b891511a6228c461810501e60072082d81b1c4a5f8a079c7910e06230c49e89390eda12bc2bd91e7303a1aac3d940b181620e7c06740e3956603769d38aae819f1e442f78aae816302c417980cf076e1f541638a5b2a961e9449189210e5a21d4a1d82ff05f2326c38998eb05f9033e3ea82c701620bccaa5872d11b2248443a81d9019e326c19040cf8faa02c417982c72a961cb446c892307761e4417e88c30ee60b7c17c850d2fc6307447a82eb295a3562058c64300b6033c3b9839b01620d240ff40cf8ee60edc44b40b18cce30c202dc2f30162016c8f487d481631dc417c405b8cce016c1a683bd0f82) (ReplayFast.packedGroup 6 0x293420f82010c86084481340bd897e03c412987ec806f371c9b884bf09722d0a01ac45901e9008e021820f2526291c82b837320b5003603d8fad0006094474180c50062362412982bb0552011449580fb0796006c06d80c9061e3b5c03f809d1032205c4368843036200340de8fb5040200d2006c3cb0036011407d807b0006094c6c482bb0552036c06493ef04a23a0c7d680c51dae01fc04e8819104a00dc011800d005a11b45a1403781ce03c45e88f28801b01ec022892b1f5a03ec00182511d0603141298d8905760aa406d80c91dae01fc04e8817108606c440c886d061e00c41e5800d0035008e03d804512563eb407d800304a23a0c06282531b120aec15480db01923b5c03f809d102e210c0d8881910da4fbc18780310796006c0118a1f001b003401ac80d086205ac1a7835305d615f4794814f1f99003610782011faa0a147da4003878203ec02283cb003601ec01b8d1d020200347d69025026600d41748207069e21ac4118003039e52dc30f9027017a388407140bd9a3a01ec778830f021a02f41198e9a821b0af402283cf00f65aa4218816b029e416c0d084370a56414a006c037001a03c45038116801b040401b8d1d01f601141e5801b00f604f408682e9040e0d3c435800303960034aa080e2821b3ebc0c98ef2820300dc68e830f01f601141e5801b079e01ec503833522e2399c086813d02023bcc7ae80bf00660bac08796a90a6e10c42b9816b029241ea080c2e9069e21ac41180030201043681290271ea633e43ad94b6806f043415e82bb055203ec02283cb003601ec09593ef0172008408b801b006e5334396807d019e025c199802f058e178419083fc825745c419a8037027a19cc733834f10d6208c00181011eba26247f54101839652dc0068bd11ebd00de7a98fe9006e409207dc3cb00f603ec2518e8f020207e2086c3cb1a4103ee07d83cb00f604342c18b7d16ae0f04119410d878201ec1e580fb129205b4b4f8e7f16ae171c65140fb9a3a0f2c03d80fb1cfe2d5c1f9810d0782173a086c07b134103ee1e08dcf01e234741e5801b00f6381c0b6865d0b622682022c3cf00f601141988dcf021901161e780451d4601ec81b81011e02063c07d8ff682030a1cb4040fb879e01ec85f810d008a3a8c07b8957217901161e7807b206e00c406280fb021a42fc095807b079e40dc0868101066a0114843412b8a920f0406741278a92033a022c0450bca40dc85b90b9217a42fc25a84ad1e0242d40c784371fee16c42f1852f024e0c4486086b30c8a1082086cfb9206e21340c68d1d1fed03ee1e7807b206e031408081b11086205c07d41019c2204fca51943d0a3e42e207dd67d013a3fdc03f8d1d1e0103d60a7816a81c71a9c7a9405583fe01541f2405381c63bc2025d91d2bc1009e00983d7245e4f8c6618100802b03d400a8145036e034c025802721c23c640ce901680970054192922f27c6051427f8dcf01ea01ec4be401581ea48bc03d80fb221e014c068801505261d7c239851d0096043453d8170821b0f440b0807b04ee048a025d10f00a60344149846901f601ec06986fd021a012a089d64d208d03ee07a80271c1d03d61e683d701ea06dc0a2910f241e014a07ac12b00de03ec03783cd02ee044c07a80532a2505de06981770eb2014c2a2417781b20f5c1e683a7019e5274a9f80528257005488740fb825603ec029910e804f034402987510ebe1d641498469004e11cc03d817701b205c20bbc01501a2014c3a8875f0eb22ea41498469317607020b8c5a928a10436367875f11260f34a28404b8eb21d7c3a886db106a0e1c02540858c3202141bb8603075e0d92042c01b11260e6c0428e8f010a0e6c0868171011a03c40b483dd1792462a0b8c08d01e20e6c0b88168821b02340788a76810b224c75c80d306ee1d74bca807b02ee010c018817f0212180c0428ff72022510402b90150282082c220935d04de0432042c14b06ae02120bbcdcf112605dcbca8e8302fe3e7a0bbcdcf11263a040c28faa825f37046d181771a49048e39987cd056d037606983950171028e3a681012595015605183cb00f601541d3807d01ba0aa412b8255012238ac8e98a0f01924c241b740dd879603740cd80a281bb0e9c02a80a311e2037206acc972912256a02ac0a300aa1ea4478879106ea035438c812e81ab0e6c14f83cb00f60ef482281232912248491a8e2b01aa1cec0e8913b0fb6056436e80c9043d074617782b30651048e1de852d237208a48af818f04f50356a44892110ea1e441cd977f06fa1ad4b9382bd05dd0156051805502460ef41ea83cb216201ec822813d00aa028caeb81d103520bbc06a82c7059255c4127907681ab0e6c1de852d11a60a7c25887030e9224840ac8875281e087c1be80d50d5e1c8438f84d30cc210ac14696ab29b60a0c90241d180f60f2c1ea95d700aa0ef41818c97075e24841a6822705c101561de885f03a20ebc02a41d187360ef489d815b10be0dd40238096825f0aa41d7812f0e59066e3d881d30bc5048e478831881470f2c051807b083635044cb40a38336028c09183cb00f6397c0e896b528fa443c71f806f1d82265c232848f2ee629120e8c3cb00f6106a0e0c5c5041a5cd20dfcdcf1f15068681b905b14e2418a091c12303360f2c03d81a528fa106a091c3cb00f6)))) (q (q (ReplayFast.packedGroup 6 0x14fc4e7401d8042003c3bb83bd003a033c1d0815b0a0224848aa86b50d521f8464c401d80420074010803f16ba0ef400787770742056c280954b124232fa01fc03f04520dd41df8021001e294c067403f804200fc6059457124248d4575800f0eee0dac9f98562807f00b42ee802d27020efc4cf8921246a00fc9148bec807f4df400740359146230c1d78104804300b400780210a1e4f044ad803523d2501455d8037012d00d6010850f0b421e9c01685df02ba5184460891d006a0b7c08381250cee3ce201ac00f0042143c9e0895b005a47a4a02833311722e52010c03f0f4e00b401091e90b120d8419980352b62176c0218cb3024a422a01ac02d23d22f0457b8c17020e00d2021c58933321e0c1b083090106176c6fe89490a56666a010d1e9001e256c01f852f005a0ccc0218c17045a1ba4010990b01d9010e4ad8791001e1ddc1de8b77058e18ac553403f801e295c57b8bc9182e309ca6b8b66806f058c01f839f058e1abc356838322ca5f52005c00b07cd00d600785890bbe25240d3813902b24484085402d869a61240ad800f0eee00b45b882290772261a016c34d02b6003c1d0954b19d20ef43cb87070a0262ca011d5eb001d008600795bd26f9003e1778035001e0c0c01082a7077a175a007c00f00420a9c17785df00c5008600785e1001e145467a8c5702b20a5c01082ad077a486c490887514ae0b8c19981568043008415a823b001e33d40b281670e2e44f40119389041220a40f8830a804745041e38cf502ca059c2378a350e2e44f428a808b207607c4016830b084e123caac4021801e33d40ac851518ae0a5c3cb945f124221d401082ad05de0efc3d38a5707820b8c09280231efd00861df800f0d92295c171400f80860bbc00782b50e160b0c3cc83bf0fee248490580370606008402282e3059a0d5c5e482ad02b621f41d793c51a4208443d2805128c20a9a028c0af0fa660e430b881d09e5011602182ef001e0ad438582c30f320efc3fb8921241600dc1818f79055a01142ee8224808b0bbc8b182a6808700d4177800f056a1c2c1618799077e1fdc4908875006e0c0c01081df06ea3de4482889502da0b8c056839b06ae4f140af85dd2d3e5e5403684d0806f0bbc00782b505861e6401b82ad1ef20b8c1ab867d124221d449188a3075e056c9e281d902061ceca2d825e806f0b0c3cc800f056a2f24171945f1246228c2f6825e80430b0c3cc800f056a0bbc01082e31ef200d68f482ac8047041c12f402185de0084321800f056a0b0c3cc8bc928be008c156892502b62f6c46a873b075e281cadd80b1038e0b0419d869d12b61894ca4809b0c4e406c36e828906060fec2c19246804705641ab80210c860b0c3cc800f056a517c5e48925055a23545ed83af0e764f1469080b12b7603c4119847b038e0b0419d80030c4a1b745394021852e1e9401082cd06ae40041d7809280430a5c3d28021055a003c15a82c30f320b8c7bc82ee8043003c15a83bf07820b54698833f068e0e4c1eb832702ea0bba007c2c329ae47a4156800f2a960a5a007c2e30e0e0144177400da07a3c0c0cb90c48017000c0ff400981ee03fc977833d16a65602003c5890149000e0048007143634740018335043203ec02283cb003601ec006800f1b8e37bc6d58e5f1ca2080400584b51ad6391419385e70bbe0d32007c07b0006086400380091a3a286c00680fb04a60e64098860f1c7e0d32006c02102925aacbec8ecd19ea161c08a400980120f040038149000608643df80fb05762e1409384c88013011403d8009000e0f2c00d80fb079e373c0758f5280170bacc7140098796006c02280fb079e002408180ea8013001c0058009037d002e0228007066a08046e78f5e801300240c780bf00f60c3c005800d1e763e441e0800701ee011409e8003043203ec1e583cf278a003c0d886bb1f1e16c473c817303ba08dc04a84b324a1003e422884710da5a6c1a997711f0e1ea47c982bd2a0900366e780068017371c0c78b6b1b550026022807b1de204f418780070006086407d83cb00360aec1288ec31cda0cd477c820100123c4494e8f17001a3b1c17586330016540c2bc91d0801b351c193855501dd00260228003000e0cd477c820104a239b403d8ec3057a3bc409e80fb0796006c0048ec705d6540c435830f0c660d5421c84330f523c7ca828f0e8013000c1288e6d006201ec76180451de204f46a3830f000e03ec28f8143066a3c5c77c84370402002494a8f1f0622014a003c003043203ec02283cb003601ec49582a9057609441298243001a010c06d800f0326008c06480071d864fbc155930d0062083c01a81bd042203a407180f1006e3c4421c91b32d521ebc16f97e11e2d00de32a809503f500d61078031008624acab780e901c6002478880351e2e1114ace4035829e2e12004c03118425a9c40c80088047351c68e80b2800f0034007819300f60aec15480db0006090c1298251008a24ac07d83cb0036032476193ef0556008cab7820101d2038c01a80bd1e2e3c441008031008610dc29a9055101a001a011c1bd066e18c414283c11779003e03d82bb0552036c006800304a60944022892b043203ec1e5801b1b8e3a6c06480311d864fbc778807f013a20644408825106238847a9802320c600d482d80370242003c05e9053086e) (q (ReplayFast.packedGroup 6 0x34c51984c1143a40bc149844c80d70f3403d943080cf0224016405d803600be016802f00ba03ac061405d80ba00bc028802d019a0e6c075805300ce041c80b8da301ea075c0458c6700d5030e015800480bb00b41cd805d012e041c1a5405d805a0e6c017802b01da0392017c02d00ba00bc08681070f8a030c1db8c971242482ca1280ef0656175c12c40ef805a0174017810707360d2c2c180e59d2e3f941c780e481870e6c016805d005e041c086834b01860cac2c18e971fca0e3c44991711aa1030e0d488b71b1a3f740818a1d06cd0176016805d065648bc06180150e060014b2687d327c601ec02f81a7073607fc82383b7052616b4a5986fd09a633d450e81610f9a0c243d08b79327e06ec79780d901f2277c0538d6681870174016810701a2406202ec02d036a01ec1cd80c30202042c3e98491020a1d443ac851d0a2a2ea42d480ef0d8a224c2e0805d0c0650ba077c1050eb259343e9937b04c64dac2e092510c060c6c0c380ef007d041608292528217042c016410d821a3f1414a410d87460e741724101818600b43ae807b00be0e6c14d810101ea494c085d01d020f056c0ae835f07462e3a080c02d0736044a061c02d0736160c0a8904680bb00b41cd964d00ba160c823405d89a601ec02b82772a4100be1cd802d1d1e1f4c4498097005a1774002832b035200ac0178ed902fa040475e402f812e00b41cd85dd08de33d402e801d012e1774020802d073611bc67a805d065606a400287a90fa6040479a80c309ae13741b08f410206125c50e8f4706ce05e464b8003124e2c74402802f2615040e00883a1073a09c2080c7d301cb224c211405d8b863f9451b805c8167007c16e4097805a17e473e402f828217aa00fc02d065600bc4558779003e1b846be8ef50e0629bc3cb8799122e0edc04889cf0236301200fc18b1eae515c00f402f91fa2e42016c07d012e0b1c016802b005e02cc3bc839f0202039457c410180fa025c059839f0b5502ce017816d005a00ac03e8097058e0c8418c83bd0f222f6c39683c51b2e0402017c097005a00bc06780b30bb6013c08140b3820e01f416380cf01661cb41fe81590645041e2f080ce805f00b4015807d012e033c01785e10a2a01ec18c82c7077a5224490887501661cb493983fd073605642e281058b7e03d65c0937a81cb0ef4244402f812e01f401680e501661cb2016c07d012e03d40168105005e1cb408387d31439041e09680ce820b00b407a8097019e01f401781350e5900b606780f50a2a01f404b82c7005a0ef41839953026a0bcc0ac872d130a497207ac09700fa0b1c1de885f192e0bfc490827f05f100b601687d300fa025c16380cf19ea44f40ac83fd00461cb2016c34d00fa025c07a801b073e00b417f40f580fa025c1cd82c711560c843a440c9838a0be2052ca57019d01fe11880c901ea029200fd1eb003e01fc4e740b3846202ca007c11f001d009e38c802681bf037c00741038442003a080ca0b001d03ee08e800e81eb055400740ef8e32196a076c1e1001d03aecab800e805700ac00740e9b2aa003a033c067001d039e140800e81c7169c00740d5848e003a066c2bd001d0326793800e818b0a4400740bf829a003a05ec64d001d02ee7f9800e8167244400740b188c6003a056c407001d005e00b800e81531c6449d40a78e3214aa052d967001d0276bc2800e813728ac00740958e325f42049c379001d022e4f7800e81071c64a82407fa5aa003a035d2e5001d018e38c86a480c31a2c00740558d12003a029c70f001d0146378800e808b1bac007404389da003a01fc7190d3900f627a800e80771ccc00740398f76078a01bc575007900d628e80ba805b0ef405440298ebe033200ec2090681003e00e800f005a47a428b97b1117e24649f993bd172a56ec01b401d805200e400e8035003a295c5d888ab001d00e600e8278806f003c47e8c28805300740078029176222ac01ad1e917f900a600e8c77179200745fe800f11fa00a2016c01d15b900861ab83af27890076010800f003a23f446583bd06ea1794016890f22365644a2b91eb01aa5574023800f2a9650a2016c00f2abe512c9de86a907361fec49188a3286e003c00e877706ae4f14081945b2b7632e452b8cd2804728741494021a3d2007400780210ada302c01687e9003e1c2ca29960500462482016c01d001e552c41e91eb0f2e24849d38023a46a305ca258a570665008600e800f0eee00841db87e90552552c41e91eb0f2e24849d592350bd6512c0d3839b07c500864ea89d100421ea400e85e5001e1ddc01194192abe487c3cc890f2aba446caa580a68047003c35486e50ff630a449095bb246a0ccca254021801e00742f2877712b6068c3c88369334606440d381ab1186410477e84430692083c02a80032c7e015a00ec023003a003c010802d17822bdc1d191e9182e01ac1de9174805b003c930802280430b340118799003a003c5e4802112b64e9c60b83bd0ff200d44914021979202bc00e8021005a003c3d0948300c2033c0b6875d0b2639645fb82348047008400e802d001e329c28793c112b647a4605803700722ee200ed1e9007e007400f800f0eee00ec19981ad2b76273c61486e5004500ee00e800f007e007ca25802118161e64286800f0eee245448788ad22360f1401d91eb058a) (ReplayFast.packedGroup 6 0x373c013802d000100ce0188e5f1b9e00cc01c889310c100e6045901c80674394013901d01e600cc0454031a03a06548728027079a006c09d802707a242fc013807b00ae00e40a08a05203a082c0208031010205fc0638441086e4d8c88140419cbe224c75c4039804e00543ae910a806746fc06e402d879a124a013ce5f002a252401384e7071200b4017c3c1000100b60a480af02520ce45fb40278c32224c00a802d041239c4013801504120602016c027112600543048ed5009d009e0118027112639c45e480ce804f537400a806d015e01c419c841a802b005408a402583ae396200ac01529ba11bc2e28515044a0004001815e804747a4000401fa3d2520c0004013ad0205249b3947d01ee533cafd97630a9a007c993814928fa153477d81290a864e1c8a1917103d2450c009889b0516062406a804f01524b4200fc6cf0db2035c263401db1fa39d437e9276801b17744a482671f36036a001c3af00050026ab583c5059a13546904005808e0002001c3a70003000c0288009005a0004006802b000a0074afd807b02da11bc05d804300a60a4c0f7400d800600740b68b6b00fd000e0008009001a641c069922f27c6215c47c8003079a01ec00e998502da00b475b936b0b621572006c003000200241e6807b076e00b402f81a7003a54e45b5800d05361f3400f81c9003627e419582630e0652cc0fe80d92d9a134c6b380cb13bd007e0008003079a006c0018001001200b402f800d0f9a19841db801d16d60cac64b892511a6563450e8102801b000c1e280090002000c1e6801b065601ec02b802d000a48bc9f183b7003a017c0d3816d2bf60d440558705236e52cc269801e8013000c00083cd00f6007400495fb02da00342d885b50b8e0824664936b099900360018001079a00b400e99851d6e000400e816d028e3322004c00100060074a9c816d16d6002415f807b079a06cc0da8231013600346648e070d8a5b3437e80ff0b7a17f433a97251dd10036a1982632f4a021a004c00100f60074000816d0b8e332410480030b6a00b4cc2953916d60f340d982310136008c0c34003803a0004016805f02da2dac03d8003033200342d885b50012082401280e304625f6c01389c3014e048a013c1b51bad009604890e4801300740008b6b001a0a4c50e86fd27c600b402f80250e26002412540258002000c0068293005a00745b58a1d27c648bc0b69539301a017c2d895fb004a366cbe64025813a48bc9f1819900f613242ae86cf0e2619e401380630245007e05d855d0e26018a006c001003a54e40b6800d057e00942ef804a801b0004001801d2a7205b4016800d11e2007c012d5e1323a03dc28a879a803f05b4993846f01fe16f2006c00100060664016805f003a54e40b6829b061200343cd80f72e550036000922f27c6003425a80a0801b00740008b6b001a07f444995e0801b000c00e816d0b7600040cc922f330a60347d0840f01f9000e03380018002000c1f1802d003a0004001801f001a0aa4bb183672c662dac12082db01ee02640c1401f800200740b6802d0b6242cc005400d96d60034993889301e20b6a001c001003a05b40168003003e58cc228401f803a08cc0b680030b6200045ab802c800700745b580030b9e224c4d0400380060004016801f1cfd008e9b5826324a258b200fc001003a54e4088807531d205ba000c023003e0004432802c8047007c0168001003a07340b6401fac660072000c25500ae00745b5816d0b9e224c1268261003e0f2401189a100024b24a9c802d004a282479784b30bba461c47887a12bea0d0a012c01d16d6173c449824d04aa098405e89a0804700745b588930b9e26840118193003a173c0b685b11fa1008e00e8b6b1126173c0b689a10b623c6a00fc01d16d6224c2e78a66803b008c012801d012e034400f4023804a007c00e806d295a39f4016401f804a0074011802d1cbe224c1c4917127d1007600e85831cb2008c449802d003a160c012842327d10076011805d004a00b400e9171038623c43aa875f2596004c2b284c11a59007600f8023004a00b400e93e8803f017401688f10056017401688f10f52008c12a825b004a00bc39c93e901a21f4c4498ecb27de0ae401c8d3d00ae467c1878e7b003e082c26e81a91ea63cf481282f71015007e01680b3003e11ac1704023805a009476a9171004a4fbc012802d00461f4c72c812f0b060342011c025005a008c70c80851075008e012802d298e00940168ed50b0611d4987806f004602e2012c08900d60094016805f034e00bc0518ff51ffa3b84020807b033213947f79013033e09d410580c11f3a0a948b8814510c63ce417a803304ba403a051c02f0036022401283cd011743940ce8f1c811300940448e5f11250226012802d2c9a2182035d10f004b00b403585df00ba0f34044807b0bfa022c1c5858322e23ba4a1881b3036a0094a838d55206208f2045c02d00d6160c084408980f603a2035c05d005a0014015802d00be066400283090536028c035922f27c601ec044879f004e17845bc8713243210b424c80d1063605146cd810909fe354c265408983321f3414d80a3245e4f8c2f1844d08de0224cce993e8113066418483cd245e4f8c3898f5b05320a4c37e8c672bca366c93b84ca80d700b4002805f00ba0664051829b00d6))) (q (q (ReplayFast.packedGroup 5 0x60008a5711e2004400a800121f2006c04783a12b761d9475540118002295c0c58011002e0c04047818b00020ef4a448927100a653407d40178316000452b801111e206a47c18015817e014c91793e300f6124c0a58119263a0312008c01106260ed41de848522465222009c07b09a647a40008013079a00b41bb95b30039004e8f4800100260054bca8020802747a40008357000a1f4c2d68c2311e207fa007d0bf1d723f4c881910b088204da006c75d036a160c2ef8ee919fe020c252928917d60ed2002c00501d647a4000800d000a00ac01c800305fe0c641a6803705f10036006800f23d2232c03e400fa3d2001401580cd000201f452b83bd15f25224492892111aa48d49f58ac5140e56ec05681c732d22bca002c005001b47a40674005800a47a400986e1001a000403e801715f2027c16681ad0e5a1e3c31f839b001d005e00080af00fa00340b685ab02c61e9c1ab839b1b56002c44193c4802700148f483190f22004c1a6800d05fe032403e401380260c1c02d40138b12007a002d1e90009003eadd897f15e5003652b8022800f005c009800700660034bca802d001e082400c87592261003e0078013002e001c00681b50066647403d95fb0bba4e04237855d2752375c389802f012a00fca80402f815e01645a940198026005c003800d036617742378209006a23ac898876730b9005e38b8013001e00cc23785dd002e01cc03b807909e2430c6eb8c950c1201eca8040178e2e00cc2ee8017226201a428e800102d206b43e74017806617741048557016e0f144898017323a02d200bc06d2d6a0692009c007006611bc2ee8a57227a4e24000820902ce059418b818900261c5c51a830b0c6a5ef2009c0010782082400995fb00b214142a381eb0371004e03681a50026265a007c093002e00f401980070bba039c00786c7008a006430495fb01be010403d803b136e00bcbed83c300c901062ee803d003206cc3044019800e003c00b803d0bba006431781530c1900e605280008033024c0198007001e3e6c9b387d3007a005c04685b301ce0114742818900320a1c2ee86010c6e069200cc03b0162194421480190ed100ce2ee8026800f17740138023015e4aa402085910b2617740218001000e082401c91e10099001e2378033000e01043de87bb0fa6164c021800117ee177430685b310720e340d240438bba0104b4f80330fa6010c0bd860c80870104104847922621d9c75f4041806601b42ee860a807313dc475914701c100ce8f4800114ae1774013991d0bba009cbca956b079a4d1a018c16d004d00be0308055009100b6016802e804f00cc1e080330062) (ReplayFast.packedGroup 2 0x1ec1ab80010246015c054800e8003001c0118bc90006124c005814b0232295c98e83772b66000470685b100263ac2003c00700462f240088003035e177c0af858302da0034b4089ca801b008c5e4800b0eba004400f80030bbe057c03d84930296348407485fd00f60032005c00306ae002a008c0070061)) (q (ReplayFast.packedGroup 1 0x7dc36186d5004a034425040018046002c001849302960d5c08c8dcf00021e840044001800e008c0058a5702c2000c2498dcf0296046498e88692b66) (ReplayFast.packedGroup 0 0x280230016000c249814b1792001cad9931d000205b401385e30052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40504 : (runProg 6 (evenMask 217) (s40504,get4 s40504 0) p40504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h63 h64 h78 h79 h86 h91 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s40504 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,(R Z7366 u46 46),(R u1 Z4 1)⟩,⟨(R u4 Z978 4),(R Z4563 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1726,(R Z5549 u106 106),Z1726,Z1726⟩,⟨Z2493,(R (R Z6492 u64 64) u128 128),Z2493,Z2493⟩⟩,⟨⟨(R u1 Z180 1),Z3620,(R (R Z7566 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1160,(R Z4770 u78 78),Z1160,Z1160⟩,⟨(R Z1949 u46 46),(R Z5764 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2693,(R Z6761 u47 47),Z2693,Z2693⟩⟩,⟨⟨Z436,Z3859,(R Z7840 u47 47),Z436⟩,⟨Z1326,(R Z4885 u78 78),Z1326,Z1326⟩,⟨Z2071,Z5864,Z2071,Z2071⟩,⟨(R u53 Z2807 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z663,Z4218,Z663,Z663⟩,⟨(R Z1471 u61 61),Z5304,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2266,(R Z6218 u46 46),Z2266,Z2266⟩,⟨(R u121 Z2973 121),(R (R Z7144 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,Z7400,(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),Z4602,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1790 u39 39),Z5568,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2576,Z6578,Z2576,Z2576⟩⟩,⟨⟨(R Z251 u22 22),Z3708,(R (R Z7681 u64 64) u128 128),(R Z251 u22 22)⟩,⟨Z1189,(R Z4792 u78 78),Z1189,Z1189⟩,⟨Z1974,(R Z5784 u106 106),Z1974,Z1974⟩,⟨Z2715,Z6829,Z2715,Z2715⟩⟩,⟨⟨(R Z517 u27 27),Z3882,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1370 91),Z5201,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2145,(R Z6014 u46 46),Z2145,Z2145⟩,⟨(R Z2883 u64 64),Z7038,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4258,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1510,Z5357,Z1510,Z1510⟩,⟨Z2295,(R Z6282 u47 47),Z2295,Z2295⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7191,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3469,(R Z7457 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),Z4644,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1836 4),(R Z5667 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2611,Z6666,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z340 4),Z3741,(R (R Z7732 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u96 Z1226 96),(R (R Z4839 u78 78) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u103 Z2021 103),Z5808,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2738 117),Z6893,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4003 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1390 91),Z5250,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2216,(R Z6086 u46 46),Z2216,Z2216⟩,⟨(R u57 Z2922 57),Z7071,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4375,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5393,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2345,(R Z6340 u47 47),Z2345,Z2345⟩,⟨Z3094,(R (R Z7264 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3548,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u86 Z1122 86),Z4694,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u53 Z1879 53),Z5691,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2666,(R (R Z6709 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z378 68),Z3799,(R (R Z7791 u46 46) u47 47),(R u68 Z378 68)⟩,⟨Z1289,(R (R Z4866 u78 78) u106 106),Z1289,Z1289⟩,⟨(R Z2052 u39 39),Z5838,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2755 53),(R Z6929 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4034 u78 78),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5283,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2237,(R Z6154 u46 46),Z2237,Z2237⟩,⟨(R u121 Z2941 121),Z7108,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z924,(R Z4475 u106 106),Z924,Z924⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5522 u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u103 Z2438 103),Z6414,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R (R Z3183 u46 46) u61 61),Z7301,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3351,(R (R Z7376 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R Z4572 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1738,Z5554,Z1738,Z1738⟩,⟨Z2502,Z6514,Z2502,Z2502⟩⟩,⟨⟨(R u65 Z207 65),Z3642,(R (R Z7596 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1165,(R Z4776 u78 78),Z1165,Z1165⟩,⟨Z1959,(R Z5769 u106 106),Z1959,Z1959⟩,⟨Z2698,Z6769,Z2698,Z2698⟩⟩,⟨⟨Z461,Z3863,(R (R (R Z7845 u46 46) u64 64) u128 128),Z461⟩,⟨Z1331,(R Z4890 u78 78),Z1331,Z1331⟩,⟨Z2082,Z5958,Z2082,Z2082⟩,⟨(R u53 Z2819 53),(R Z7006 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z675 u46 46),Z4230,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1479,Z5310,Z1479,Z1479⟩,⟨Z2274,(R (R Z6232 u64 64) u128 128),Z2274,Z2274⟩,⟨(R u121 Z2979 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,Z7424,(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),Z4609,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z1803 103),Z5573,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2585,Z6594,Z2585,Z2585⟩⟩,⟨⟨(R u86 Z270 86),Z3716,(R (R Z7687 u64 64) u128 128),(R u86 Z270 86)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z4796 u78 78),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R u103 Z2005 103),Z5793,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2721 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3886,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1375 91),Z5223,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2159 u46 46),(R (R Z6026 u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2904,(R (R Z7052 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u15 Z762 15),Z4288,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u96 Z1530 96),(R Z5373 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6290 u64 64) u128 128),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3052,(R Z7198 u46 46),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3488,Z7463,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1107 86),Z4660,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u68 Z1851 68),Z5672,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2635,(R Z6678 u47 47),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z347 4),Z3760,(R Z7745 u47 47),(R u4 Z347 4)⟩,⟨(R u57 Z1253 57),(R Z4843 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u103 Z2025 103),Z5817,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2742 117),Z6901,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4012 u78 78) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1394,Z5255,Z1394,Z1394⟩,⟨Z2222,Z6102,Z2222,Z2222⟩,⟨(R (R u57 Z2929 57) u61 61),Z7076,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z879,Z4396,Z879,Z879⟩,⟨(R u96 Z1633 96),Z5399,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2377,Z6350,Z2377,Z2377⟩,⟨(R Z3101 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3570,(R (R Z7511 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u86 Z1126 86),Z4702,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u117 Z1905 117),Z5702,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2672,(R Z6727 u46 46),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z389 1),Z3827,Z7798,(R u1 Z389 1)⟩,⟨Z1299,(R Z4871 u78 78),Z1299,Z1299⟩,⟨(R u103 Z2057 103),Z5843,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2761 53),Z6938,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4039 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1432 96),Z5289,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2241,(R (R Z6166 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u121 Z2945 121),Z7119,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z942 u27 27),Z4482,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1659,Z5526,Z1659,Z1659⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6430,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3204,(R (R Z7306 u64 64) u128 128),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R (R Z7387 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R Z4579 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1761,Z5559,Z1761,Z1761⟩,⟨(R Z2506 u128 128),(R (R Z6532 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3651,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1175,(R Z4780 u78 78),Z1175,Z1175⟩,⟨Z1965,(R Z5774 u106 106),Z1965,Z1965⟩,⟨Z2703,Z6781,Z2703,Z2703⟩⟩,⟨⟨(R Z487 u78 78),Z3874,(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1335,(R Z4895 u78 78),Z1335,Z1335⟩,⟨(R u57 Z2095 57),Z5974,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2836 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z708 15),Z4237,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1495,Z5333,Z1495,Z1495⟩,⟨Z2285,Z6242,Z2285,Z2285⟩,⟨(R u63 (R u57 Z3000 57) 63),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3425,Z7439,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4616,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1818,Z5578,Z1818,Z1818⟩,⟨Z2601,Z6634,Z2601,Z2601⟩⟩,⟨⟨(R u15 Z295 15),Z3726,(R (R Z7704 u64 64) u128 128),(R u15 Z295 15)⟩,⟨(R u96 Z1216 96),(R Z4817 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2010 103),Z5798,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2726 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3985 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1379 91),Z5228,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2191,Z6040,Z2191,Z2191⟩,⟨(R Z2909 u128 128),Z7058,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z784 u32 32),Z4298,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1539 96),(R Z5378 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2325,Z6302,Z2325,Z2325⟩,⟨(R Z3073 u64 64),Z7216,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3495,(R Z7470 u46 46),(R u4 Z152 4)⟩,⟨(R u86 Z1114 86),Z4676,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u68 Z1859 68),Z5676,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2647,(R (R Z6688 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R u68 Z361 68),Z3776,(R Z7760 u47 47),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),(R Z4847 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u103 Z2029 103),Z5823,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2747 117),Z6910,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4020 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1418 u27 27),(R Z5270 u106 106),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2226,Z6118,Z2226,Z2226⟩,⟨(R u121 Z2933 121),Z7080,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u86 Z895 86),Z4405,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u96 Z1638 96),Z5404,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6366,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3586,(R Z7527 u46 46),(R u68 Z169 68)⟩,⟨Z1134,Z4713,Z1134,Z1134⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5754 u106 106),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2678,Z6733,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z418 65),Z3833,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1307,(R Z4876 u78 78),Z1307,Z1307⟩,⟨(R u103 Z2061 103),Z5848,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z6945 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4043 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1438 96),Z5294,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2248,Z6174,Z2248,Z2248⟩,⟨(R u57 Z2949 57),Z7128,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z954 91),Z4496,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1689 65),Z5530,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6450,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3208 u128 128),(R (R Z7342 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),(R Z4584 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1765,Z5563,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6556 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z228,Z3691,(R (R Z7659 u64 64) u128 128),Z228⟩,⟨Z1179,(R Z4787 u78 78),Z1179,Z1179⟩,⟨Z1970,(R Z5779 u106 106),Z1970,Z1970⟩,⟨Z2709,(R Z6790 u47 47),Z2709,Z2709⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3878,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1339,(R Z4901 u78 78),Z1339,Z1339⟩,⟨(R u121 Z2125 121),Z5998,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2859,(R (R Z7031 u46 46) u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z716 15),Z4242,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1499,(R Z5353 u106 106),Z1499,Z1499⟩,⟨(R Z2291 u106 106),Z6270,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 (R u57 Z3011 57) 63),Z7180,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3456,Z7444,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),Z4632,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1828 4),Z5584,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2607,(R (R Z6650 u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨(R Z328 u79 79),Z3735,(R (R Z7726 u64 64) u128 128),(R Z328 u79 79)⟩,⟨(R u86 Z1221 86),(R Z4821 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u103 Z2014 103),Z5803,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2732 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3993 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1386 91),Z5232,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2212 u47 47),Z6054,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2917 57),(R Z7065 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4304,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u15 Z1567 15),Z5386,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2334,Z6330,Z2334,Z2334⟩,⟨(R Z3078 u64 64),(R (R Z7247 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3540,(R Z7480 u47 47),(R u4 Z157 4)⟩,⟨(R u86 Z1118 86),Z4682,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u68 Z1864 68),Z5683,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2660,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z371 68),Z3783,(R (R Z7768 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4862 u78 78) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2045,Z5829,Z2045,Z2045⟩,⟨(R u117 Z2751 117),Z6917,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z599,(R Z4028 u78 78),Z599,Z599⟩,⟨(R u91 Z1422 91),(R Z5275 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2233,Z6133,Z2233,Z2233⟩,⟨(R u121 Z2937 121),(R Z7091 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u86 Z903 86),Z4410,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u96 Z1646 96),Z5410,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6394,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z7296,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3594,Z7544,(R u68 Z173 68)⟩,⟨Z1151,Z4721,Z1151,Z1151⟩,⟨Z1925,(R Z5758 u106 106),Z1925,Z1925⟩,⟨Z2683,Z6740,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z427 65),Z3840,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1316,(R Z4880 u78 78),Z1316,Z1316⟩,⟨(R u103 Z2066 103),Z5855,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2787 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z655,Z4198,Z655,Z655⟩,⟨Z1452,Z5299,Z1452,Z1452⟩,⟨Z2256,Z6186,Z2256,Z2256⟩,⟨(R u57 Z2953 57),Z7135,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z966,Z4506,Z966,Z966⟩,⟨Z1706,(R Z5545 u106 106),Z1706,Z1706⟩,⟨Z2485,Z6474,Z2485,Z2485⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7353,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3331,(R Z7367 u47 47),(R u1 Z8 1)⟩,⟨(R u4 Z980 4),(R Z4564 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1729,Z5551,Z1729,Z1729⟩,⟨Z2495,Z6494,Z2495,Z2495⟩⟩,⟨⟨(R u1 Z181 1),Z3633,(R Z7574 u46 46),(R u1 Z181 1)⟩,⟨Z1161,(R Z4772 u78 78),Z1161,Z1161⟩,⟨Z1952,(R Z5765 u106 106),Z1952,Z1952⟩,⟨Z2694,(R (R Z6763 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨Z440,Z3860,(R (R (R Z7841 u47 47) u64 64) u128 128),Z440⟩,⟨Z1327,(R Z4886 u78 78),Z1327,Z1327⟩,⟨Z2072,Z5866,Z2072,Z2072⟩,⟨(R u63 (R u53 Z2808 53) 63),(R Z6998 u47 47),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨Z664,Z4222,Z664,Z664⟩,⟨(R Z1472 u61 61),Z5305,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2267,(R Z6222 u47 47),Z2267,Z2267⟩,⟨(R u121 Z2974 121),(R Z7148 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,Z7401,(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),Z4604,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z1796 103),Z5569,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2581,Z6581,Z2581,Z2581⟩⟩,⟨⟨(R Z254 u22 22),Z3710,(R (R Z7682 u46 46) u47 47),(R Z254 u22 22)⟩,⟨Z1192,(R Z4793 u78 78),Z1192,Z1192⟩,⟨Z1975,(R Z5786 u106 106),Z1975,Z1975⟩,⟨Z2716,(R (R Z6838 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u91 Z522 91),Z3883,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1372 91),Z5204,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2151,(R Z6018 u47 47),Z2151,Z2151⟩,⟨(R Z2884 u64 64),Z7042,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4266,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1519,Z5359,Z1519,Z1519⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6284 u47 47),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R u121 Z3039 121),Z7193,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3470,(R Z7458 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1103 86),Z4650,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u4 Z1837 4),(R Z5668 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2613,(R (R Z6670 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨(R u4 Z341 4),Z3756,(R Z7737 u46 46),(R u4 Z341 4)⟩,⟨(R u96 Z1228 96),(R Z4840 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u103 Z2022 103),Z5811,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2739 117),(R Z6897 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4004 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1391 91),Z5251,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2219,(R Z6092 u47 47),Z2219,Z2219⟩,⟨(R u57 Z2926 57),Z7072,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4382 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1581 96),Z5394,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2346,Z6342,Z2346,Z2346⟩,⟨Z3098,(R Z7268 u46 46),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3550,(R (R Z7488 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u86 Z1123 86),Z4696,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u53 Z1881 53),Z5694,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2667,(R (R Z6710 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z379 68),Z3806,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1290,(R Z4868 u78 78),Z1290,Z1290⟩,⟨(R Z2053 u39 39),Z5839,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2756 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4035 u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u91 Z1429 91),Z5285,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2238,(R Z6158 u47 47),Z2238,Z2238⟩,⟨(R u121 Z2942 121),Z7116,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z930,(R Z4476 u106 106),Z930,Z930⟩,⟨(R (R u96 Z1656 96) u128 128),Z5523,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6418,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7302,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3352,(R (R Z7382 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R Z4574 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1744,Z5555,Z1744,Z1744⟩,⟨(R Z2503 u128 128),(R Z6522 u47 47),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3644,(R Z7601 u46 46),(R u65 Z208 65)⟩,⟨Z1167,(R Z4777 u78 78),Z1167,Z1167⟩,⟨Z1961,(R Z5770 u106 106),Z1961,Z1961⟩,⟨Z2699,(R Z6775 u46 46),Z2699,Z2699⟩⟩,⟨⟨Z462,Z3866,(R (R (R Z7847 u47 47) u64 64) u128 128),Z462⟩,⟨Z1332,(R Z4891 u78 78),Z1332,Z1332⟩,⟨Z2083,Z5962,Z2083,Z2083⟩,⟨(R u63 (R u53 Z2821 53) 63),(R (R Z7008 u64 64) u128 128),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R Z677 u46 46),Z4231,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1481,Z5328,Z1481,Z1481⟩,⟨Z2275,Z6234,Z2275,Z2275⟩,⟨(R u121 Z2981 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3420,Z7428,(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),Z4612,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1805,Z5574,Z1805,Z1805⟩,⟨Z2597,(R (R Z6600 u64 64) u128 128),Z2597,Z2597⟩⟩,⟨⟨(R Z276 u78 78),Z3718,Z7688,(R Z276 u78 78)⟩,⟨(R u86 Z1212 86),(R Z4797 u78 78),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u103 Z2007 103),Z5794,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2722 53),(R Z6852 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3967,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1376 91),(R Z5225 u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2161 u46 46),Z6034,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2906 u128 128),Z7053,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u15 Z765 15),Z4290,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u86 Z1531 86),(R Z5374 u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R Z6292 u64 64) u128 128),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3062,(R Z7199 u47 47),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3489,(R Z7464 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1108 86),Z4666,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u68 Z1853 68),Z5673,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2639,Z6682,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z351 4),Z3762,(R (R Z7747 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u57 Z1254 57),(R Z4844 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u103 Z2026 103),Z5819,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2743 117),Z6902,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4013 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1409,Z5256,Z1409,Z1409⟩,⟨Z2223,Z6106,Z2223,Z2223⟩,⟨(R u121 Z2930 121),Z7077,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z885 u22 22),Z4398,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u96 Z1634 96),Z5400,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2382,Z6354,Z2382,Z2382⟩,⟨Z3102,(R Z7283 u46 46),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3582,Z7513,(R u68 Z166 68)⟩,⟨(R u86 Z1127 86),Z4703,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u117 Z1907 117),Z5703,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2674,(R Z6728 u47 47),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z392 1),Z3828,(R (R Z7802 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1300,(R Z4872 u78 78),Z1300,Z1300⟩,⟨(R u103 Z2058 103),Z5844,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2780 117),Z6940,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4040 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1433 96),Z5290,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2242,(R (R Z6168 u64 64) u128 128),Z2242,Z2242⟩,⟨Z2946,Z7123,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z945 91),Z4486,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u1 Z1663 1),Z5527,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6442,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R Z3205 u128 128),(R (R Z7319 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R Z7389 u47 47),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R Z4581 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1762 u106 106),Z5560,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6546,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3675,(R (R Z7642 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1176,(R Z4781 u78 78),Z1176,Z1176⟩,⟨Z1966,(R Z5775 u106 106),Z1966,Z1966⟩,⟨Z2704,Z6783,Z2704,Z2704⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3875,(R (R (R Z7852 u47 47) u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1336,(R Z4896 u78 78),Z1336,Z1336⟩,⟨Z2105,Z5978,Z2105,Z2105⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7023 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u15 Z710 15),Z4238,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1496,Z5335,Z1496,Z1496⟩,⟨Z2287,Z6250,Z2287,Z2287⟩,⟨(R u57 Z3001 57),(R (R Z7172 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3428,(R Z7440 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4622,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u4 Z1822 4),Z5579,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2602,(R Z6638 u46 46),Z2602,Z2602⟩⟩,⟨⟨(R Z304 u39 39),Z3727,(R (R Z7711 u64 64) u128 128),(R Z304 u39 39)⟩,⟨(R u96 Z1217 96),(R Z4818 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2011 103),Z5799,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2728 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z3986 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1381 91),Z5229,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2193,Z6042,Z2193,Z2193⟩,⟨(R Z2910 u128 128),Z7059,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),Z4299,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5379 u106 106),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2328,Z6310,Z2328,Z2328⟩,⟨(R Z3074 u64 64),Z7220,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3498,(R (R Z7473 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u86 Z1115 86),Z4678,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u68 Z1860 68),Z5677,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2649,(R (R Z6690 u46 46) u47 47),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z365 68),Z3778,(R (R Z7762 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),(R (R Z4859 u78 78) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,Z5824,Z2030,Z2030⟩,⟨(R u117 Z2748 117),(R Z6913 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4024 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5271 u106 106),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2228,Z6122,Z2228,Z2228⟩,⟨(R u121 Z2934 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u86 Z897 86),Z4406,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u96 Z1640 96),Z5405,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6378,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3589,(R (R Z7530 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1135,Z4714,Z1135,Z1135⟩,⟨(R u117 Z1914 117),(R Z5755 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2679,Z6734,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z421 65),Z3835,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1310,(R Z4877 u78 78),Z1310,Z1310⟩,⟨(R u103 Z2062 103),Z5850,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2784 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4044 u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1439 96),Z5295,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2253,Z6176,Z2253,Z2253⟩,⟨(R u57 Z2950 57),Z7132,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z956,Z4498,Z956,Z956⟩,⟨(R u65 Z1692 65),(R Z5542 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2481,Z6462,Z2481,Z2481⟩,⟨Z3209,Z7343,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R Z7395 u47 47),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),Z4590,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1787 u39 39),Z5564,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6562,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z243,Z3696,(R (R Z7666 u64 64) u128 128),Z243⟩,⟨Z1180,(R (R Z4789 u78 78) u106 106),Z1180,Z1180⟩,⟨Z1971,(R Z5780 u106 106),Z1971,Z1971⟩,⟨Z2710,(R (R Z6792 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨Z493,Z3879,Z493,Z493⟩,⟨Z1340,Z5194,Z1340,Z1340⟩,⟨(R u121 Z2126 121),Z6002,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2878,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z717 15),Z4243,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1500,Z5354,Z1500,Z1500⟩,⟨(R Z2292 u106 106),Z6274,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3013 57),(R Z7184 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3458,(R Z7449 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),Z4634,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1831 4),(R Z5663 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2608,Z6654,Z2608,Z2608⟩⟩,⟨⟨Z334,Z3737,(R (R Z7727 u46 46) u47 47),Z334⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z4822 u78 78),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨(R u103 Z2016 103),Z5804,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2735 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3994 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1387 91),Z5233,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2213,Z6074,Z2213,Z2213⟩,⟨(R u57 Z2918 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4306,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u63 Z1568 63),Z5387,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2336,(R Z6334 u46 46),Z2336,Z2336⟩,⟨Z3086,(R (R Z7256 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3545,(R (R Z7482 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u86 Z1119 86),Z4683,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1865,Z5684,Z1865,Z1865⟩,⟨Z2661,(R Z6702 u47 47),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z372 68),Z3784,(R Z7773 u47 47),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R (R Z4863 u78 78) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2046,Z5832,Z2046,Z2046⟩,⟨(R u117 Z2752 117),Z6923,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4030 u78 78),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u91 Z1424 91),Z5278,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2234,Z6142,Z2234,Z2234⟩,⟨(R u121 Z2938 121),Z7093,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u86 Z908 86),Z4414,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u96 Z1649 96),Z5412,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2428,(R (R Z6398 u64 64) u128 128),Z2428,Z2428⟩,⟨(R (R Z3180 u61 61) u64 64),Z7297,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3595,(R (R Z7560 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1153,Z4722,Z1153,Z1153⟩,⟨Z1931,(R Z5759 u106 106),Z1931,Z1931⟩,⟨Z2684,(R Z6744 u46 46),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z428 65),Z3841,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1317,(R Z4881 u78 78),Z1317,Z1317⟩,⟨Z2067,Z5858,Z2067,Z2067⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6976,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z657,Z4199,Z657,Z657⟩,⟨Z1453,Z5300,Z1453,Z1453⟩,⟨Z2258,Z6206,Z2258,Z2258⟩,⟨(R u57 Z2954 57),(R (R Z7136 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z970,Z4508,Z970,Z970⟩,⟨Z1712,(R Z5546 u106 106),Z1712,Z1712⟩,⟨Z2487,(R Z6478 u46 46),Z2487,Z2487⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7358 u46 46),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3337,(R (R Z7369 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),(R Z4566 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1734,Z5552,Z1734,Z1734⟩,⟨Z2498,Z6506,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z202 65),Z3635,(R (R Z7577 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1162,(R (R Z4774 u78 78) u106 106),Z1162,Z1162⟩,⟨Z1954,(R Z5766 u106 106),Z1954,Z1954⟩,⟨Z2695,Z6764,Z2695,Z2695⟩⟩,⟨⟨Z453,Z3861,(R (R Z7842 u64 64) u128 128),Z453⟩,⟨Z1328,(R Z4887 u78 78),Z1328,Z1328⟩,⟨Z2073,Z5869,Z2073,Z2073⟩,⟨(R u53 Z2810 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z666,Z4226,Z666,Z666⟩,⟨(R Z1473 u61 61),Z5307,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2268,Z6226,Z2268,Z2268⟩,⟨(R u121 Z2976 121),Z7150,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3415,(R (R Z7410 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1018,Z4606,Z1018,Z1018⟩,⟨(R u103 Z1797 103),Z5570,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2582,(R Z6590 u47 47),Z2582,Z2582⟩⟩,⟨⟨(R u86 Z257 86),Z3712,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u86 Z257 86)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z4794 u78 78),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z1976,Z5790,Z1976,Z1976⟩,⟨Z2717,(R Z6844 u46 46),Z2717,Z2717⟩⟩,⟨⟨Z523,Z3884,Z523,Z523⟩,⟨(R u91 Z1373 91),Z5205,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2157 u46 46),(R Z6020 u47 47),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2891,Z7044,Z2891,Z2891⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4274 u106 106),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u96 Z1527 96),Z5360,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6286,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7194,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3471,(R (R Z7460 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1104 86),Z4652,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u4 Z1838 4),(R Z5669 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2623,(R (R Z6672 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨(R u4 Z345 4),Z3758,(R Z7738 u47 47),(R u4 Z345 4)⟩,⟨Z1235,(R Z4841 u78 78),Z1235,Z1235⟩,⟨(R u103 Z2023 103),Z5812,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2740 117),(R Z6898 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4009 u78 78) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1392 91),Z5252,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2220,(R (R Z6098 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u57 Z2927 57),Z7073,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z859,Z4386,Z859,Z859⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5395,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2347,(R (R Z6346 u64 64) u128 128),Z2347,Z2347⟩,⟨(R Z3099 u128 128),(R (R Z7271 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3563,Z7499,(R u68 Z163 68)⟩,⟨(R u86 Z1124 86),Z4698,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5696,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2668,Z6716,Z2668,Z2668⟩⟩,⟨⟨Z384,Z3823,(R (R (R Z7795 u47 47) u64 64) u128 128),Z384⟩,⟨Z1291,(R Z4869 u78 78),Z1291,Z1291⟩,⟨(R Z2055 u39 39),Z5840,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2758 53),Z6934,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z644,(R Z4036 u78 78),Z644,Z644⟩,⟨(R u91 Z1430 91),Z5286,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2239,Z6162,Z2239,Z2239⟩,⟨(R u121 Z2943 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z938 u27 27),Z4478,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5524,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2454,Z6422,Z2454,Z2454⟩,⟨Z3201,(R Z7303 u46 46),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R Z7384 u46 46),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R Z4576 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1750,Z5556,Z1750,Z1750⟩,⟨(R Z2504 u128 128),Z6526,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3645,(R (R Z7604 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1169,(R Z4778 u78 78),Z1169,Z1169⟩,⟨Z1963,(R Z5771 u106 106),Z1963,Z1963⟩,⟨Z2700,(R Z6776 u47 47),Z2700,Z2700⟩⟩,⟨⟨Z464,Z3868,(R (R Z7848 u64 64) u128 128),Z464⟩,⟨Z1333,(R Z4892 u78 78),Z1333,Z1333⟩,⟨(R u57 Z2086 57),Z5966,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2833 117),(R Z7012 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z706 15),Z4234,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1485,(R Z5330 u106 106),Z1485,Z1485⟩,⟨Z2276,Z6236,Z2276,Z2276⟩,⟨(R Z2998 u106 106),(R (R Z7167 u46 46) u47 47),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3422,(R (R Z7433 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),Z4613,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z1808 103),Z5575,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2599,(R (R Z6626 u64 64) u128 128),Z2599,Z2599⟩⟩,⟨⟨Z281,Z3719,(R (R Z7696 u64 64) u128 128),Z281⟩,⟨(R u96 Z1213 96),(R Z4814 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2008 103),Z5796,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2724 53),(R Z6853 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z546,(R Z3982 u78 78),Z546,Z546⟩,⟨(R u91 Z1377 91),Z5226,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2162 u46 46),Z6036,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z2907 u128 128),Z7056,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z767 15),Z4291,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u86 Z1535 86),(R Z5375 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2322,Z6294,Z2322,Z2322⟩,⟨Z3068,(R (R Z7201 u64 64) u128 128),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3491,(R Z7465 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1110 86),Z4668,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u68 Z1854 68),Z5674,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2645,(R (R Z6685 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z352 4),Z3763,(R (R Z7753 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4845 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u103 Z2027 103),Z5820,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2744 117),Z6908,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4015 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1410,(R Z5268 u106 106),Z1410,Z1410⟩,⟨Z2224,Z6110,Z2224,Z2224⟩,⟨(R u121 Z2931 121),(R Z7078 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z887 u22 22),Z4402,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u96 Z1635 96),Z5401,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2388,Z6358,Z2388,Z2388⟩,⟨(R Z3103 u128 128),(R (R Z7286 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3583,(R (R Z7521 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u86 Z1128 86),Z4704,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5705,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2675,(R (R Z6730 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z405 1),Z3829,(R (R Z7812 u46 46) u47 47),(R u1 Z405 1)⟩,⟨Z1302,(R Z4873 u78 78),Z1302,Z1302⟩,⟨(R u103 Z2059 103),Z5845,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2781 117),(R Z6942 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4041 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1435,Z5292,Z1435,Z1435⟩,⟨Z2243,Z6170,Z2243,Z2243⟩,⟨(R u57 Z2947 57),(R Z7124 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z948 91),Z4488,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u1 Z1666 1),Z5528,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6446 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R Z3206 u128 128),Z7333,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R (R Z7391 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R Z4582 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1763 u106 106),Z5561,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6549,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3677,(R (R Z7651 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1177,(R Z4782 u78 78),Z1177,Z1177⟩,⟨Z1967,(R Z5776 u106 106),Z1967,Z1967⟩,⟨Z2705,Z6787,Z2705,Z2705⟩⟩,⟨⟨(R Z490 u106 106),Z3876,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1337,(R Z4898 u78 78),Z1337,Z1337⟩,⟨(R u121 Z2121 121),Z5986,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2845 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z711 15),Z4239,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1497,Z5336,Z1497,Z1497⟩,⟨(R Z2289 u106 106),Z6254,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3002 57),Z7173,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3430,Z7442,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4624,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u4 Z1825 4),Z5581,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2604,(R Z6642 u47 47),Z2604,Z2604⟩⟩,⟨⟨(R u103 Z311 103),Z3729,(R (R Z7717 u64 64) u128 128),(R u103 Z311 103)⟩,⟨Z1218,(R Z4819 u78 78),Z1218,Z1218⟩,⟨(R u103 Z2012 103),Z5800,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2729 53),(R (R Z6878 u46 46) u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3987 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1384 91),Z5230,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2198,Z6044,Z2198,Z2198⟩,⟨(R Z2911 u128 128),Z7062,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),Z4302,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u86 Z1544 86),(R Z5380 u106 106),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2330,Z6322,Z2330,Z2330⟩,⟨(R Z3075 u64 64),(R (R Z7226 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3505,Z7474,(R u4 Z154 4)⟩,⟨(R u86 Z1116 86),Z4679,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u68 Z1862 68),Z5678,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2658,(R Z6694 u46 46),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z366 68),Z3780,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4860 u78 78) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2041,Z5826,Z2041,Z2041⟩,⟨(R u117 Z2749 117),(R Z6914 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4025 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1420 u32 32),(R Z5273 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2230,Z6126,Z2230,Z2230⟩,⟨(R u121 Z2935 121),Z7086,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z899,Z4407,Z899,Z899⟩,⟨(R u96 Z1643 96),Z5408,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2398 u78 78),Z6382,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7292 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3591,(R Z7535 u46 46),(R u68 Z171 68)⟩,⟨Z1137,Z4715,Z1137,Z1137⟩,⟨(R u117 Z1917 117),(R Z5756 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2680,Z6737,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z422 65),Z3837,(R (R Z7817 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1311,(R Z4878 u78 78),Z1311,Z1311⟩,⟨(R u103 Z2064 103),Z5853,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2785 117),Z6964,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z653,Z4190,Z653,Z653⟩,⟨Z1447,Z5296,Z1447,Z1447⟩,⟨Z2254,Z6178,Z2254,Z2254⟩,⟨(R u57 Z2951 57),(R Z7133 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z958 91),Z4500,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1698 65),(R Z5543 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,Z6466,Z2482,Z2482⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7350 u47 47),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),Z4596,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1788 u39 39),Z5566,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6566 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z249 u22 22),Z3706,(R (R Z7672 u64 64) u128 128),(R Z249 u22 22)⟩,⟨Z1181,(R Z4790 u78 78),Z1181,Z1181⟩,⟨Z1972,(R Z5781 u106 106),Z1972,Z1972⟩,⟨Z2713,Z6823,Z2713,Z2713⟩⟩,⟨⟨(R u15 Z500 15),Z3880,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1368 91),(R Z5198 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 Z2128 121),Z6006,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2880 u64 64),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4246,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1506,Z5355,Z1506,Z1506⟩,⟨Z2293,(R Z6278 u46 46),Z2293,Z2293⟩,⟨(R u121 Z3027 121),(R Z7185 u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3462,(R Z7450 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),Z4636,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1833 4),(R Z5665 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2609,(R Z6658 u46 46),Z2609,Z2609⟩⟩,⟨⟨(R u4 Z335 4),Z3738,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R Z4823 u78 78),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u103 Z2018 103),Z5805,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6886,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3995 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1388 91),(R Z5248 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2214 u47 47),Z6078,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2920 57),Z7068,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4373,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5388,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2342,(R Z6336 u46 46),Z2342,Z2342⟩,⟨Z3092,(R Z7261 u46 46),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3546,(R (R Z7483 u46 46) u47 47),(R u68 Z159 68)⟩,⟨(R u86 Z1120 86),Z4686,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1871,Z5689,Z1871,Z1871⟩,⟨Z2662,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z373 68),Z3787,(R (R Z7786 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),(R (R Z4864 u78 78) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2047,Z5833,Z2047,Z2047⟩,⟨Z2753,Z6924,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z603 15),(R Z4032 u78 78),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5281,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2235,Z6146,Z2235,Z2235⟩,⟨(R u121 Z2939 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z914,(R Z4473 u106 106),Z914,Z914⟩,⟨(R u96 Z1653 96),Z5413,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u103 Z2429 103),Z6402,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z7298,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z175,Z3596,(R (R (R Z7563 u46 46) u64 64) u128 128),Z175⟩,⟨Z1155,Z4723,Z1155,Z1155⟩,⟨Z1937,(R Z5761 u106 106),Z1937,Z1937⟩,⟨Z2691,(R Z6745 u47 47),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z430 65),Z3854,(R (R Z7832 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1322,(R Z4883 u78 78),Z1322,Z1322⟩,⟨Z2068,Z5860,Z2068,Z2068⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6978 u46 46),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z658,Z4206,Z658,Z658⟩,⟨(R Z1469 u61 61),Z5301,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2259,Z6210,Z2259,Z2259⟩,⟨(R u57 Z2955 57),(R Z7141 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4556 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1720,(R Z5547 u106 106),Z1720,Z1720⟩,⟨Z2489,Z6486,Z2489,Z2489⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7359 u47 47),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3341,(R Z7374 u47 47),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R Z4570 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1735,Z5553,Z1735,Z1735⟩,⟨(R Z2501 u128 128),Z6510,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3641,(R (R Z7587 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1163,(R Z4775 u78 78),Z1163,Z1163⟩,⟨Z1955,(R Z5768 u106 106),Z1955,Z1955⟩,⟨Z2697,Z6768,Z2697,Z2697⟩⟩,⟨⟨Z459,Z3862,(R (R Z7843 u46 46) u47 47),Z459⟩,⟨Z1330,(R Z4889 u78 78),Z1330,Z1330⟩,⟨Z2076,Z5954,Z2076,Z2076⟩,⟨(R u63 (R u53 Z2817 53) 63),(R Z7005 u46 46),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨Z669,Z4228,Z669,Z669⟩,⟨Z1476,Z5308,Z1476,Z1476⟩,⟨Z2273,(R (R Z6230 u64 64) u128 128),Z2273,Z2273⟩,⟨(R u121 Z2977 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R (R Z7422 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1023,Z4608,Z1023,Z1023⟩,⟨(R u103 Z1802 103),Z5572,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2584,(R Z6592 u47 47),Z2584,Z2584⟩⟩,⟨⟨(R u86 Z264 86),Z3713,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u86 Z264 86)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4795 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u103 Z2004 103),Z5792,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2718,(R Z6845 u47 47),Z2718,Z2718⟩⟩,⟨⟨(R u91 Z529 91),Z3885,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1374 91),Z5206,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2158 u46 46),Z6022,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2897,(R Z7050 u47 47),Z2897,Z2897⟩⟩,⟨⟨Z758,(R Z4275 u106 106),Z758,Z758⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5361,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z6289 u64 64) u128 128),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7195,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3472,Z7462,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1105 86),Z4656,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u68 Z1848 68),(R Z5670 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,(R Z6674 u46 46),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z346 4),Z3759,(R (R Z7740 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R Z4842 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2024 103),Z5814,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2741 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4011 u78 78) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1393 91),Z5254,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2221,(R (R Z6100 u64 64) u128 128),Z2221,Z2221⟩,⟨(R u57 Z2928 57),Z7074,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z864,Z4394,Z864,Z864⟩,⟨(R u91 Z1590 91),Z5397,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2376,(R (R Z6348 u64 64) u128 128),Z2376,Z2376⟩,⟨(R Z3100 u128 128),(R Z7279 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3566,(R (R Z7500 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u86 Z1125 86),Z4701,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u117 Z1903 117),Z5700,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2671,Z6719,Z2671,Z2671⟩⟩,⟨⟨Z387,Z3826,(R (R Z7796 u64 64) u128 128),Z387⟩,⟨Z1296,(R Z4870 u78 78),Z1296,Z1296⟩,⟨Z2056,Z5841,Z2056,Z2056⟩,⟨(R u53 Z2759 53),Z6937,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z645,(R Z4038 u78 78),Z645,Z645⟩,⟨(R u96 Z1431 96),Z5288,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2240,(R (R Z6165 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u121 Z2944 121),Z7118,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z941 u27 27),Z4480,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5525,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2472,Z6426,Z2472,Z2472⟩,⟨Z3203,(R Z7304 u47 47),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3355,(R Z7385 u47 47),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),(R Z4578 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1760 u106 106),Z5557,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2505 u128 128),(R (R Z6530 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3649,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1172,(R Z4779 u78 78),Z1172,Z1172⟩,⟨Z1964,(R Z5772 u106 106),Z1964,Z1964⟩,⟨Z2701,(R (R Z6778 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z466,Z3873,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z466⟩,⟨Z1334,(R Z4894 u78 78),Z1334,Z1334⟩,⟨(R u57 Z2089 57),Z5970,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z7015 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u15 Z707 15),Z4236,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1487,Z5332,Z1487,Z1487⟩,⟨Z2278,Z6238,Z2278,Z2278⟩,⟨Z2999,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z35,Z3424,Z7434,Z35⟩,⟨(R Z1044 u22 22),Z4614,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1815,Z5577,Z1815,Z1815⟩,⟨Z2600,Z6630,Z2600,Z2600⟩⟩,⟨⟨(R u15 Z289 15),Z3725,(R Z7701 u46 46),(R u15 Z289 15)⟩,⟨Z1215,(R (R Z4816 u78 78) u106 106),Z1215,Z1215⟩,⟨(R u103 Z2009 103),Z5797,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2725 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3984 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1378 91),Z5227,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨Z2908,Z7057,Z2908,Z2908⟩⟩,⟨⟨Z771,Z4297,Z771,Z771⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5376 u106 106),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2323,Z6298,Z2323,Z2323⟩,⟨Z3072,(R (R Z7214 u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3493,(R (R Z7467 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1113 86),Z4674,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u68 Z1857 68),Z5675,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2646,(R (R Z6686 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z353 4),Z3775,(R (R Z7758 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),(R Z4846 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u103 Z2028 103),Z5821,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2745 117),Z6909,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4016 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5269 u106 106),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2225,Z6114,Z2225,Z2225⟩,⟨(R u121 Z2932 121),(R Z7079 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z890 u22 22),Z4404,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u96 Z1637 96),Z5403,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2395 u106 106),Z6362,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3104 u128 128),(R (R Z7287 u46 46) u47 47),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3585,Z7522,(R u68 Z168 68)⟩,⟨Z1129,Z4712,Z1129,Z1129⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5753 u106 106),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2677,Z6732,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z415 65),Z3830,(R Z7813 u46 46),(R u65 Z415 65)⟩,⟨Z1305,(R Z4874 u78 78),Z1305,Z1305⟩,⟨(R u103 Z2060 103),Z5847,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2782 117),(R Z6943 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4042 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1436,Z5293,Z1436,Z1436⟩,⟨Z2245,Z6172,Z2245,Z2245⟩,⟨(R u57 Z2948 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z952 91),Z4494,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u1 Z1674 1),Z5529,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6448 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R Z3207 u128 128),(R Z7340 u47 47),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R (R Z7392 u46 46) u47 47),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R Z4583 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1764 u106 106),Z5562,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6554 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z225,Z3690,(R Z7656 u46 46),Z225⟩,⟨Z1178,(R Z4785 u78 78),Z1178,Z1178⟩,⟨Z1968,(R Z5777 u106 106),Z1968,Z1968⟩,⟨Z2707,(R Z6789 u46 46),Z2707,Z2707⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3877,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1338,(R Z4899 u78 78),Z1338,Z1338⟩,⟨(R u121 Z2123 121),Z5990,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7030 u64 64) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u15 Z713 15),Z4240,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1498,Z5337,Z1498,Z1498⟩,⟨(R Z2290 u106 106),Z6260,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u63 (R u57 Z3010 57) 63),Z7179,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3451,(R (R Z7443 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4630,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u4 Z1827 4),Z5582,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2606,Z6646,Z2606,Z2606⟩⟩,⟨⟨(R u103 Z317 103),Z3733,(R (R Z7722 u64 64) u128 128),(R u103 Z317 103)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z4820 u78 78),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u103 Z2013 103),Z5802,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2731 53),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3988 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1385 91),Z5231,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2210 u47 47),Z6050,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2914 57),(R Z7064 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4303,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1553,Z5383,Z1553,Z1553⟩,⟨Z2332,Z6326,Z2332,Z2332⟩,⟨Z3076,(R (R Z7237 u64 64) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3517,(R (R Z7478 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u86 Z1117 86),Z4680,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u68 Z1863 68),Z5681,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2659,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z367 68),Z3782,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4861 u78 78) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2044,Z5828,Z2044,Z2044⟩,⟨(R u117 Z2750 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z595,(R Z4026 u78 78),Z595,Z595⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5274 u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2232,Z6130,Z2232,Z2232⟩,⟨(R u121 Z2936 121),Z7087,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u86 Z901 86),Z4408,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u96 Z1644 96),Z5409,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6386 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3158,Z7295,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3593,(R (R Z7538 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1146,Z4716,Z1146,Z1146⟩,⟨Z1924,(R Z5757 u106 106),Z1924,Z1924⟩,⟨Z2681,Z6738,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z424 65),Z3839,(R (R Z7822 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1313,(R Z4879 u78 78),Z1313,Z1313⟩,⟨(R u103 Z2065 103),Z5854,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6967 u46 46),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z654,Z4197,Z654,Z654⟩,⟨Z1450,Z5298,Z1450,Z1450⟩,⟨Z2255,Z6182,Z2255,Z2255⟩,⟨(R u57 Z2952 57),(R Z7134 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z961 91),Z4502,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1700 65),(R Z5544 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,Z6470,Z2484,Z2484⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7352 u64 64) u128 128),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,(R (R Z7397 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),Z4600,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1789,Z5567,Z1789,Z1789⟩,⟨Z2560,(R (R Z6568 u64 64) u128 128),Z2560,Z2560⟩⟩,⟨⟨Z250,Z3707,(R (R Z7677 u64 64) u128 128),Z250⟩,⟨Z1182,(R Z4791 u78 78),Z1182,Z1182⟩,⟨Z1973,(R Z5783 u106 106),Z1973,Z1973⟩,⟨Z2714,(R (R Z6828 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u15 Z506 15),Z3881,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1369 91),Z5200,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2138,Z6010,Z2138,Z2138⟩,⟨(R Z2881 u64 64),(R (R Z7036 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4247,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1507,Z5356,Z1507,Z1507⟩,⟨(R Z2294 u106 106),(R Z6280 u46 46),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3028 121),(R (R Z7187 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3465,(R (R Z7452 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),Z4642,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1834 4),(R Z5666 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2610,(R Z6662 u47 47),Z2610,Z2610⟩⟩,⟨⟨(R u4 Z339 4),Z3739,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u86 Z1224 86),(R Z4824 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u103 Z2020 103),Z5807,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2737 117),Z6887,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z3996 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1389 91),Z5249,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2215 u47 47),Z6082,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2921 57),Z7070,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4374,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5390,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2344,(R Z6338 u47 47),Z2344,Z2344⟩,⟨Z3093,(R Z7262 u47 47),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3547,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u86 Z1121 86),Z4688,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u53 Z1877 53),Z5690,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2665,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z377 68),Z3789,(R (R Z7790 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1288,(R (R Z4865 u78 78) u106 106),Z1288,Z1288⟩,⟨Z2050,Z5835,Z2050,Z2050⟩,⟨(R u53 Z2754 53),(R Z6928 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z609,(R Z4033 u78 78),Z609,Z609⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5282,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2236,Z6150,Z2236,Z2236⟩,⟨(R u121 Z2940 121),(R (R Z7106 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z917,(R Z4474 u106 106),Z917,Z917⟩,⟨(R (R u96 Z1654 96) u128 128),Z5415,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u103 Z2432 103),Z6406,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z7299,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3613,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1158,(R Z4768 u78 78),Z1158,Z1158⟩,⟨(R Z1945 u46 46),(R Z5762 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2692,(R (R Z6747 u64 64) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z431 65),Z3858,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1325,(R Z4884 u78 78),Z1325,Z1325⟩,⟨Z2070,Z5863,Z2070,Z2070⟩,⟨Z2806,(R (R Z6981 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z660,(R Z4214 u106 106),Z660,Z660⟩,⟨(R Z1470 u61 61),Z5303,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2264,Z6214,Z2264,Z2264⟩,⟨(R u57 Z2956 57),(R Z7142 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4561 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1723,(R Z5548 u106 106),Z1723,Z1723⟩,⟨Z2491,(R (R Z6490 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3317,(R (R Z7361 u64 64) u128 128),Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40504 ok40504)
